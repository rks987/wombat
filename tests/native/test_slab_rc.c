/* tests/native/test_slab_rc.c -- Stage B3 Verification Suite
 *
 * Verifies:
 *   1. Compact 64-bit WObjHdr bit-packing (24-bit RC, flags, size class, kind, tid)
 *   2. Thread-local 9-class slab + freelist recycling (constant pages over 100k cycles)
 *   3. Exact RC lifecycle & recursive drop across Str, Tuple, List/ListBuf, HAMT Map,
 *      FinSet, Struct, Variant, Closure, and Large objects (>512 B)
 *   4. Perceus uniqueness (`w_val_is_unique`) & `w_slab_try_reuse` + hotness bit
 *   5. Pinned immortal static singletons ("", "x", empty List/Map/FinSet)
 *   6. Multi-threaded lock-free thread-local slab isolation (4 pthreads x 25k cycles)
 */

#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#else
#define _XOPEN_SOURCE 700
#endif

#include "wombat_rt.h"

#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>

static WRes dummy_fn(WVal *env, WVal arg) {
    (void)env;
    return w_ok(arg);
}

static void test_pinned_singletons(void) {
    WVal s0 = w_str_new("", 0);
    WVal s1 = w_str_new("x", 1);
    WVal l0 = w_list_empty();
    WVal m0 = w_map_empty();
    WVal f0 = w_finset_empty();

    assert(!w_val_is_unique(s0));
    assert(!w_val_is_unique(s1));
    assert(!w_val_is_unique(l0));
    assert(!w_val_is_unique(m0));
    assert(!w_val_is_unique(f0));

    assert((w_obj_flags(s0.as.str) & W_HDR_PINNED) != 0);
    assert((w_obj_flags(s1.as.str) & W_HDR_PINNED) != 0);
    assert((w_obj_flags(l0.as.list) & W_HDR_PINNED) != 0);
    assert((w_obj_flags(m0.as.map) & W_HDR_PINNED) != 0);
    assert((w_obj_flags(f0.as.finset) & W_HDR_PINNED) != 0);

    /* Calling inc/dec repeatedly on immortal singletons must be a safe no-op */
    for (int i = 0; i < 10; i++) {
        w_rc_inc(s0); w_rc_dec(s0);
        w_rc_inc(s1); w_rc_dec(s1);
        w_rc_inc(l0); w_rc_dec(l0);
        w_rc_inc(m0); w_rc_dec(m0);
        w_rc_inc(f0); w_rc_dec(f0);
    }
    assert(w_obj_rc(s0.as.str) == W_RC_IMMORTAL);
}

static void test_uniqueness_and_reuse(void) {
    w_heap_reset_stats();
    WVal v = w_variant_new("Opt", ".some", w_int(42));
    assert(w_val_is_unique(v));
    assert(w_obj_rc(v.as.var) == 1U);
    assert(!w_obj_is_hot(v.as.var));
    assert(w_obj_kind(v.as.var) == W_OBJ_VARIANT);
    assert(w_obj_owner_tid(v.as.var) == w_heap_thread_id());

    void *p1 = w_slab_try_reuse(v, W_OBJ_VARIANT);
    assert(p1 == (void *)v.as.var);
    assert(w_slab_try_reuse(v, W_OBJ_STRUCT) == NULL);

    /* Sharing increments RC to 2, marks HOT, and disables in-place reuse */
    w_rc_inc(v);
    assert(w_obj_rc(v.as.var) == 2U);
    assert(w_obj_is_hot(v.as.var));
    assert(!w_val_is_unique(v));
    assert(w_slab_try_reuse(v, W_OBJ_VARIANT) == NULL);

    /* Dropping back to RC 1 restores uniqueness */
    w_rc_dec(v);
    assert(w_obj_rc(v.as.var) == 1U);
    assert(w_val_is_unique(v));
    assert(w_slab_try_reuse(v, W_OBJ_VARIANT) == p1);

    /* Dropping to 0 recycles onto freelist; next same-class alloc returns exact same address */
    w_rc_dec(v);
    WVal v2 = w_variant_new("Opt", ".none", w_unit());
    assert((void *)v2.as.var == p1);
    w_rc_dec(v2);

    WHeapStats st = w_heap_get_stats();
    assert(st.slab_reuses >= 1);
    assert(st.live_objs == 0);
}

static void test_all_types_and_recycling(void) {
    w_heap_reset_stats();

    /* 1. Large raw + string (>512 B) */
    char big[1024];
    memset(big, 'W', sizeof(big));
    WVal big_s = w_str_new(big, sizeof(big));
    assert(w_obj_size_class(big_s.as.str->data) == W_SLAB_CLASS_LARGE);
    w_rc_dec(big_s);

    /* 2. Composite Tuple + Struct + Closure */
    WVal s_a = w_str_cstr("alpha");
    WVal s_b = w_str_cstr("beta");
    WVal tup = w_pair(s_a, s_b);
    assert(w_obj_rc(s_a.as.str) == 2U);
    const char *fnames[2] = { "x", "y" };
    WVal fvals[2] = { tup, w_int(7) };
    WVal st = w_struct_new("PairBox", 2, fnames, fvals);
    WVal cl = w_closure_new(dummy_fn, 1, &st, "dummy");
    w_rc_dec(s_a);
    w_rc_dec(s_b);
    w_rc_dec(tup);
    w_rc_dec(st);
    assert(w_obj_rc(cl.as.cl) == 1U);
    w_rc_dec(cl);

    /* 3. Persistent List with shared WListBuf (append + slice + uncons) */
    WVal init_items[2] = { w_str_cstr("one"), w_str_cstr("two") };
    WVal l1 = w_list_new(2, init_items);
    w_rc_dec(init_items[0]);
    w_rc_dec(init_items[1]);
    WVal s3 = w_str_cstr("three");
    WRes r_app = w_list_append(l1, s3);
    assert(r_app.ok);
    w_rc_dec(s3);
    WVal l2 = r_app.val;
    assert(w_obj_rc(l1.as.list->buf) == 2U); /* shared frontier WListBuf! */

    WRes r_sl = w_list_slice(l2, w_int(1), w_int(3));
    assert(r_sl.ok);
    assert(w_obj_rc(l1.as.list->buf) == 3U);

    WVal hd, tl;
    WRes r_uc = w_list_uncons(l2, &hd, &tl);
    assert(r_uc.ok);
    assert(w_obj_rc(l1.as.list->buf) == 4U);

    w_rc_dec(l1);
    w_rc_dec(l2);
    w_rc_dec(r_sl.val);
    w_rc_dec(tl);

    /* 4. Persistent 32-way HAMT Map & FinSet sharing + full drop */
    WVal m = w_map_empty();
    WVal snap = w_map_empty();
    for (int i = 0; i < 64; i++) {
        char kbuf[32];
        snprintf(kbuf, sizeof(kbuf), "key_%d", i);
        WVal kv = w_str_cstr(kbuf);
        WVal vv = w_str_cstr("payload_val");
        WRes rp = w_map_put(m, kv, vv);
        assert(rp.ok);
        w_rc_dec(kv);
        w_rc_dec(vv);
        if (i == 32) {
            snap = rp.val;
            w_rc_inc(snap);
        }
        w_rc_dec(m);
        m = rp.val;
    }
    /* Remove half the keys from m while snap stays intact */
    for (int i = 0; i < 32; i++) {
        char kbuf[32];
        snprintf(kbuf, sizeof(kbuf), "key_%d", i);
        WVal kv = w_str_cstr(kbuf);
        WRes rr = w_map_remove(m, kv);
        assert(rr.ok);
        w_rc_dec(kv);
        w_rc_dec(m);
        m = rr.val;
    }
    WVal k10 = w_str_cstr("key_10");
    assert(w_map_has(snap, k10).val.as.b == true);
    assert(w_map_has(m, k10).val.as.b == false);
    w_rc_dec(k10);
    w_rc_dec(snap);
    w_rc_dec(m);

    /* 5. FinSet put/remove/drop */
    WVal fs = w_finset_empty();
    for (int i = 0; i < 32; i++) {
        WRes ra = w_finset_add(fs, w_int(i * 17));
        assert(ra.ok);
        w_rc_dec(fs);
        fs = ra.val;
    }
    w_rc_dec(fs);

    /* 6. 100,000 alloc + drop loop must stay on constant slab pages with 0 live objects */
    WHeapStats before = w_heap_get_stats();
    assert(before.live_objs == 0);
    for (int i = 0; i < 100000; i++) {
        WVal s = w_str_cstr("recycle_me_12345");
        WVal p = w_pair(s, w_int(i));
        w_rc_dec(s);
        w_rc_dec(p);
    }
    WHeapStats after = w_heap_get_stats();
    assert(after.live_objs == 0);
    assert(after.slab_reuses >= 299990); /* 3 slab objs/iter (WStr, data, WTuple+items) */
    assert(after.slab_pages <= before.slab_pages + 4);
}

typedef struct {
    int worker_idx;
    uint16_t observed_tid;
    uint64_t reuses;
    uint64_t live_after;
} WorkerRes;

static void *thread_slab_worker(void *arg) {
    WorkerRes *wr = (WorkerRes *)arg;
    w_heap_reset_stats();
    wr->observed_tid = w_heap_thread_id();

    for (int i = 0; i < 25000; i++) {
        WVal s = w_str_cstr("thread_local_slab_obj");
        assert(w_obj_owner_tid(s.as.str) == wr->observed_tid);
        WVal v = w_variant_new("Msg", ".data", s);
        assert(w_obj_owner_tid(v.as.var) == wr->observed_tid);
        w_rc_dec(s);
        w_rc_dec(v);
    }

    WHeapStats st = w_heap_get_stats();
    wr->reuses = st.slab_reuses;
    wr->live_after = st.live_objs;
    return NULL;
}

static void test_multithread_slab_isolation(void) {
    pthread_t th[4];
    WorkerRes res[4];
    memset(res, 0, sizeof(res));
    for (int i = 0; i < 4; i++) {
        res[i].worker_idx = i;
        int rc = pthread_create(&th[i], NULL, thread_slab_worker, &res[i]);
        assert(rc == 0);
    }
    for (int i = 0; i < 4; i++) {
        int rc = pthread_join(th[i], NULL);
        assert(rc == 0);
        assert(res[i].observed_tid != 0);
        assert(res[i].live_after == 0);
        assert(res[i].reuses >= 74000);
        for (int j = 0; j < i; j++) {
            assert(res[i].observed_tid != res[j].observed_tid);
        }
    }
}

static void test_perceus_inplace_reuse(void) {
    w_heap_reset_stats();

    /* 1. Unique list append & set_at reuse in place (same pointer, 0 new WList!) */
    WVal init_a[2] = { w_int(10), w_int(20) };
    WVal xs = w_list_new(2, init_a);
    WList *orig_ptr = xs.as.list;
    for (int i = 0; i < 100; i++) {
        WRes r = w_list_append_uniq(xs, w_int(i));
        assert(r.ok);
        assert(r.val.as.list == orig_ptr);
        xs = r.val;
    }
    assert(xs.as.list->len == 102);
    for (int i = 0; i < 50; i++) {
        WRes r = w_list_set_at_uniq(xs, w_int(i), w_int(i * 10));
        assert(r.ok);
        assert(r.val.as.list == orig_ptr);
        xs = r.val;
    }
    assert(w_list_get_unchecked(xs.as.list, 5).as.i == 50);

    /* Taking a shared snapshot bumps RC -> next set_at MUST copy-on-write! */
    WVal snap_xs = xs;
    w_rc_inc(snap_xs);
    WRes r_cow = w_list_set_at_uniq(xs, w_int(5), w_int(9999));
    assert(r_cow.ok);
    assert(r_cow.val.as.list != orig_ptr);
    assert(w_list_get_unchecked(snap_xs.as.list, 5).as.i == 50);
    assert(w_list_get_unchecked(r_cow.val.as.list, 5).as.i == 9999);
    w_rc_dec(xs);
    w_rc_dec(snap_xs);
    w_rc_dec(r_cow.val);

    /* 2. Unique HAMT Map put & remove reuse in place + snapshot COW safety */
    WVal m = w_map_empty();
    WRes r0 = w_map_put_uniq(m, w_str_cstr("k0"), w_int(0));
    assert(r0.ok);
    m = r0.val;
    WMap *orig_map = m.as.map;
    for (int i = 1; i < 80; i++) {
        char kbuf[32];
        snprintf(kbuf, sizeof(kbuf), "k%d", i);
        WVal kv = w_str_cstr(kbuf);
        WRes rp = w_map_put_uniq(m, kv, w_int(i * 3));
        assert(rp.ok);
        assert(rp.val.as.map == orig_map);
        w_rc_dec(kv);
        m = rp.val;
    }
    assert(m.as.map->len == 80);
    /* Snapshot m, mutate m via _uniq -> must fall back to persistent COW! */
    WVal snap_m = m;
    w_rc_inc(snap_m);
    WVal k7 = w_str_cstr("k7");
    WRes rm2 = w_map_put_uniq(m, k7, w_int(7777));
    assert(rm2.ok);
    assert(rm2.val.as.map != orig_map);
    assert(w_map_get(snap_m, k7).val.as.i == 21);
    assert(w_map_get(rm2.val, k7).val.as.i == 7777);
    w_rc_dec(m);
    w_rc_dec(snap_m);
    /* Now rm2.val is unique again -> remove in place! */
    WMap *m2_ptr = rm2.val.as.map;
    WRes rrem = w_map_remove_uniq(rm2.val, k7);
    assert(rrem.ok);
    assert(rrem.val.as.map == m2_ptr);
    assert(w_map_has(rrem.val, k7).val.as.b == false);
    w_rc_dec(k7);
    w_rc_dec(rrem.val);

    /* 3. Unique FinSet add/remove reuse in place */
    WVal fs = w_finset_empty();
    fs = w_finset_add_uniq(fs, w_int(1)).val;
    WFinSet *fs_ptr = fs.as.finset;
    for (int i = 2; i <= 40; i++) {
        WRes rf = w_finset_add_uniq(fs, w_int(i));
        assert(rf.ok && rf.val.as.finset == fs_ptr);
        fs = rf.val;
    }
    assert(fs.as.finset->len == 40);
    fs = w_finset_remove_uniq(fs, w_int(20)).val;
    assert(fs.as.finset == fs_ptr && fs.as.finset->len == 39);
    w_rc_dec(fs);

    /* 4. Unique Variant in-place reuse */
    WVal v1 = w_variant_new("Opt", ".some", w_str_cstr("first"));
    WVariant *v1_ptr = v1.as.var;
    WVal v2 = w_variant_new_reuse(v1, "Opt", ".some", w_str_cstr("second"));
    assert(v2.as.var == v1_ptr);
    assert(strcmp(v2.as.var->payload.as.str->data, "second") == 0);
    w_rc_dec(v2);

    WHeapStats st = w_heap_get_stats();
    assert(st.inplace_reuses >= 200);
}

int main(int argc, char **argv) {
    w_rt_init(argc, argv);
    test_pinned_singletons();
    test_uniqueness_and_reuse();
    test_all_types_and_recycling();
    test_perceus_inplace_reuse();
    test_multithread_slab_isolation();
    printf("[slab-rc] ALL CHECKS PASSED (9-class TLS slabs, 24-bit RC, Perceus in-place reuse, HAMT/ListBuf sharing, 4-thread isolation)\n");
    return 0;
}
