/* runtime/wombat_rt.c -- Minimal Zero-UB C99 Runtime for Self-Hosted Wombat4 */

#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#else
#define _XOPEN_SOURCE 700
#endif

#include "wombat_rt.h"

#include <ctype.h>
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <regex.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

static void *w_xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) {
        fprintf(stderr, "wombat_rt: out of memory\n");
        abort();
    }
    return p;
}

static void *w_xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1);
    if (!p) {
        fprintf(stderr, "wombat_rt: out of memory\n");
        abort();
    }
    return p;
}

/* -------------------------------------------------------------------------
 * Stage B3: Thread-Local Size-Class Slab + Freelist Arena & 24-bit RC
 *
 * Every pure runtime object (`WStr`, `WTuple`, `WList`, `WListBuf`, `WMap`,
 * `WFinSet`, `WHamtNode`, `WStruct`, `WVariant`, `WClosure`, `WStream`) sits
 * immediately after an 8-byte `WObjHdr` packing a 24-bit share count, flags,
 * size-class index, object kind, and owning thread ID.
 *   - O(1) thread-local freelist pop/push (zero lock contention in Stage B5)
 *   - 64 KB contiguous slab pages per size class (no per-object malloc header)
 *   - Unique (`rc == 1`) objects ready for Perceus-style in-place reuse (Stage B4)
 * ------------------------------------------------------------------------- */

#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L && !defined(__STDC_NO_THREADS__)
#define W_TLS _Thread_local
#elif defined(__GNUC__) || defined(__clang__)
#define W_TLS __thread
#else
#define W_TLS
#endif

#define W_SLAB_CLASSES   9U
#define W_SLAB_PAGE_SIZE (64U * 1024U)

static const size_t W_SLAB_SIZES[W_SLAB_CLASSES] = {
    24U, 32U, 48U, 64U, 96U, 128U, 192U, 256U, 512U
};

typedef struct {
    uint16_t tid;
    bool initialized;
    void *freelist[W_SLAB_CLASSES];
    unsigned char *bump_cur[W_SLAB_CLASSES];
    unsigned char *bump_end[W_SLAB_CLASSES];
    WHeapStats stats;
} WThreadHeap;

static volatile uint32_t g_next_heap_tid = 0;
static W_TLS WThreadHeap g_tl_heap;

static inline WThreadHeap *w_tl_heap(void) {
    if (!g_tl_heap.initialized) {
        memset(&g_tl_heap, 0, sizeof(g_tl_heap));
#if defined(__GNUC__) || defined(__clang__)
        uint32_t id = __sync_add_and_fetch(&g_next_heap_tid, 1U);
#else
        uint32_t id = ++g_next_heap_tid;
#endif
        g_tl_heap.tid = (uint16_t)(id & 0xFFFFU);
        if (g_tl_heap.tid == 0) g_tl_heap.tid = 1;
        g_tl_heap.initialized = true;
    }
    return &g_tl_heap;
}

uint16_t w_heap_thread_id(void) {
    return w_tl_heap()->tid;
}

WHeapStats w_heap_get_stats(void) {
    return w_tl_heap()->stats;
}

void w_heap_reset_stats(void) {
    WThreadHeap *h = w_tl_heap();
    memset(&h->stats, 0, sizeof(h->stats));
}

WRes w_heap_inplace_reuses(WVal unit_arg) {
    (void)unit_arg;
    return w_ok(w_int((int64_t)w_tl_heap()->stats.inplace_reuses));
}

static inline uint8_t w_slab_class_for(size_t total_bytes) {
    if (total_bytes <= 24U) return 0U;
    if (total_bytes <= 32U) return 1U;
    if (total_bytes <= 48U) return 2U;
    if (total_bytes <= 64U) return 3U;
    if (total_bytes <= 96U) return 4U;
    if (total_bytes <= 128U) return 5U;
    if (total_bytes <= 192U) return 6U;
    if (total_bytes <= 256U) return 7U;
    if (total_bytes <= 512U) return 8U;
    return W_SLAB_CLASS_LARGE;
}

void *w_slab_alloc_obj(size_t payload_size, WObjKind kind, bool hot) {
    WThreadHeap *h = w_tl_heap();
    size_t need = sizeof(WObjHdr) + (payload_size ? payload_size : 1U);
    uint8_t cls = w_slab_class_for(need);
    uint8_t flags = (uint8_t)(W_HDR_SLAB | (hot ? W_HDR_HOT : 0U));
    WObjHdr *hdr = NULL;
    if (cls == W_SLAB_CLASS_LARGE) {
        size_t alloc_sz = (need + 7U) & ~(size_t)7U;
        hdr = (WObjHdr *)w_xmalloc(alloc_sz);
        h->stats.large_allocs++;
        h->stats.live_objs++;
    } else if (h->freelist[cls] != NULL) {
        void *payload = h->freelist[cls];
        h->freelist[cls] = *(void **)payload;
        hdr = w_obj_hdr(payload);
        h->stats.slab_reuses++;
        h->stats.live_objs++;
    } else {
        size_t stride = W_SLAB_SIZES[cls];
        if (!h->bump_cur[cls] || (size_t)(h->bump_end[cls] - h->bump_cur[cls]) < stride) {
            unsigned char *page = (unsigned char *)w_xmalloc(W_SLAB_PAGE_SIZE);
            h->bump_cur[cls] = page;
            h->bump_end[cls] = page + W_SLAB_PAGE_SIZE;
            h->stats.slab_pages++;
        }
        hdr = (WObjHdr *)h->bump_cur[cls];
        h->bump_cur[cls] += stride;
        h->stats.slab_allocs++;
        h->stats.live_objs++;
    }
    hdr->meta = w_hdr_pack(1U, flags, cls, (uint8_t)kind, h->tid);
    return (void *)(hdr + 1);
}

void *w_slab_alloc_raw(size_t n) {
    return w_slab_alloc_obj(n, W_OBJ_RAW, false);
}

void *w_slab_calloc_raw(size_t n) {
    void *p = w_slab_alloc_obj(n, W_OBJ_RAW, false);
    if (n > 0) memset(p, 0, n);
    return p;
}

static inline void w_slab_recycle(void *p) {
    if (!p) return;
    WObjHdr *hdr = w_obj_hdr(p);
    uint8_t flags = (uint8_t)((hdr->meta >> W_HDR_FLAGS_SHIFT) & 0xFFU);
    if ((flags & (W_HDR_PINNED | W_HDR_FREED)) != 0U) return;
    uint8_t cls = (uint8_t)((hdr->meta >> W_HDR_CLASS_SHIFT) & 0xFFU);
    uint16_t owner_tid = (uint16_t)((hdr->meta >> W_HDR_TID_SHIFT) & 0xFFFFU);
    hdr->meta = (hdr->meta & ~W_RC_MASK) | ((uint64_t)W_HDR_FREED << W_HDR_FLAGS_SHIFT);
    WThreadHeap *h = w_tl_heap();
    if (cls == W_SLAB_CLASS_LARGE) {
        h->stats.large_frees++;
        if (owner_tid == h->tid && h->stats.live_objs > 0) h->stats.live_objs--;
        free(hdr);
        return;
    }
    if (cls < W_SLAB_CLASSES && owner_tid == h->tid) {
        *(void **)p = h->freelist[cls];
        h->freelist[cls] = p;
        h->stats.slab_frees++;
        if (h->stats.live_objs > 0) h->stats.live_objs--;
    }
}

void w_slab_free_raw(void *p) {
    w_slab_recycle(p);
}

static inline void w_slab_ptr_inc(void *p) {
    if (!p) return;
    WObjHdr *hdr = w_obj_hdr(p);
    uint64_t m = hdr->meta;
    uint8_t flags = (uint8_t)((m >> W_HDR_FLAGS_SHIFT) & 0xFFU);
    if ((flags & (W_HDR_PINNED | W_HDR_FREED)) != 0U) return;
    uint16_t owner_tid = (uint16_t)((m >> W_HDR_TID_SHIFT) & 0xFFFFU);
    if (owner_tid == w_tl_heap()->tid) {
        uint32_t rc = (uint32_t)(m & W_RC_MASK);
        if (rc >= W_RC_IMMORTAL - 1U) {
            hdr->meta = (m & ~W_RC_MASK) | (uint64_t)W_RC_IMMORTAL | ((uint64_t)W_HDR_PINNED << W_HDR_FLAGS_SHIFT);
            return;
        }
        rc++;
        uint64_t hot_bit = (rc >= 2U) ? ((uint64_t)W_HDR_HOT << W_HDR_FLAGS_SHIFT) : 0ULL;
        hdr->meta = (m & ~W_RC_MASK) | (uint64_t)rc | hot_bit;
        return;
    }
#if defined(__GNUC__) || defined(__clang__)
    for (;;) {
        uint64_t cur = __sync_fetch_and_or(&hdr->meta, 0ULL);
        uint8_t fl = (uint8_t)((cur >> W_HDR_FLAGS_SHIFT) & 0xFFU);
        if ((fl & (W_HDR_PINNED | W_HDR_FREED)) != 0U) return;
        uint32_t rc = (uint32_t)(cur & W_RC_MASK);
        uint64_t next;
        if (rc >= W_RC_IMMORTAL - 1U) {
            next = (cur & ~W_RC_MASK) | (uint64_t)W_RC_IMMORTAL | ((uint64_t)W_HDR_PINNED << W_HDR_FLAGS_SHIFT);
        } else {
            rc++;
            uint64_t hot_bit = (rc >= 2U) ? ((uint64_t)W_HDR_HOT << W_HDR_FLAGS_SHIFT) : 0ULL;
            next = (cur & ~W_RC_MASK) | (uint64_t)rc | hot_bit;
        }
        if (__sync_bool_compare_and_swap(&hdr->meta, cur, next)) return;
    }
#endif
}

static inline bool w_slab_ptr_dec_hit_zero(void *p) {
    if (!p) return false;
    WObjHdr *hdr = w_obj_hdr(p);
    uint64_t m = hdr->meta;
    uint8_t flags = (uint8_t)((m >> W_HDR_FLAGS_SHIFT) & 0xFFU);
    if ((flags & (W_HDR_PINNED | W_HDR_FREED)) != 0U) return false;
    uint16_t owner_tid = (uint16_t)((m >> W_HDR_TID_SHIFT) & 0xFFFFU);
    if (owner_tid == w_tl_heap()->tid) {
        uint32_t rc = (uint32_t)(m & W_RC_MASK);
        if (rc <= 1U) {
            hdr->meta = m & ~W_RC_MASK;
            return true;
        }
        hdr->meta = (m & ~W_RC_MASK) | (uint64_t)(rc - 1U);
        return false;
    }
#if defined(__GNUC__) || defined(__clang__)
    for (;;) {
        uint64_t cur = __sync_fetch_and_or(&hdr->meta, 0ULL);
        uint8_t fl = (uint8_t)((cur >> W_HDR_FLAGS_SHIFT) & 0xFFU);
        if ((fl & (W_HDR_PINNED | W_HDR_FREED)) != 0U) return false;
        uint32_t rc = (uint32_t)(cur & W_RC_MASK);
        if (rc <= 1U) {
            uint64_t next = cur & ~W_RC_MASK;
            if (__sync_bool_compare_and_swap(&hdr->meta, cur, next)) return true;
        } else {
            uint64_t next = (cur & ~W_RC_MASK) | (uint64_t)(rc - 1U);
            if (__sync_bool_compare_and_swap(&hdr->meta, cur, next)) return false;
        }
    }
#else
    return false;
#endif
}

static void w_hamt_dec(WHamtNode *node);

static void w_listbuf_dec(WListBuf *b) {
    if (!b || !w_slab_ptr_dec_hit_zero(b)) return;
    for (size_t i = 0; i < b->used; i++) w_rc_dec(b->items[i]);
    free(b->items);
    w_slab_recycle(b);
}

void w_rc_inc(WVal v) {
    switch (v.tag) {
        case W_STR:     w_slab_ptr_inc(v.as.str); break;
        case W_TUPLE:   w_slab_ptr_inc(v.as.tup); break;
        case W_LIST:    w_slab_ptr_inc(v.as.list); break;
        case W_MAP:     w_slab_ptr_inc(v.as.map); break;
        case W_FINSET:  w_slab_ptr_inc(v.as.finset); break;
        case W_STRUCT:  w_slab_ptr_inc(v.as.st); break;
        case W_VARIANT: w_slab_ptr_inc(v.as.var); break;
        case W_CLOSURE: w_slab_ptr_inc(v.as.cl); break;
        case W_STREAM:  w_slab_ptr_inc(v.as.stream); break;
        case W_F64ARR:  w_slab_ptr_inc(v.as.f64arr); break;
        case W_BIGFLOAT: w_slab_ptr_inc(v.as.bf); break;
        default: break;
    }
}

void w_rc_dec(WVal v) {
    switch (v.tag) {
        case W_STR: {
            WStr *s = v.as.str;
            if (!s || !w_slab_ptr_dec_hit_zero(s)) return;
            uint8_t fl = w_obj_flags(s);
            if ((fl & W_HDR_BORROWED_DATA) == 0U && s->data) w_slab_free_raw(s->data);
            w_slab_recycle(s);
            return;
        }
        case W_TUPLE: {
            WTuple *t = v.as.tup;
            if (!t || !w_slab_ptr_dec_hit_zero(t)) return;
            for (size_t i = 0; i < t->len; i++) w_rc_dec(t->items[i]);
            if (t->items) w_slab_free_raw(t->items);
            w_slab_recycle(t);
            return;
        }
        case W_LIST: {
            WList *l = v.as.list;
            if (!l || !w_slab_ptr_dec_hit_zero(l)) return;
            if (l->buf) w_listbuf_dec(l->buf);
            w_slab_recycle(l);
            return;
        }
        case W_MAP: {
            WMap *m = v.as.map;
            if (!m || !w_slab_ptr_dec_hit_zero(m)) return;
            if (m->root) w_hamt_dec(m->root);
            w_slab_recycle(m);
            return;
        }
        case W_FINSET: {
            WFinSet *fs = v.as.finset;
            if (!fs || !w_slab_ptr_dec_hit_zero(fs)) return;
            if (fs->root) w_hamt_dec(fs->root);
            w_slab_recycle(fs);
            return;
        }
        case W_STRUCT: {
            WStruct *st = v.as.st;
            if (!st || !w_slab_ptr_dec_hit_zero(st)) return;
            for (size_t i = 0; i < st->len; i++) w_rc_dec(st->fields[i].val);
            if (st->fields) w_slab_free_raw(st->fields);
            w_slab_recycle(st);
            return;
        }
        case W_VARIANT: {
            WVariant *vr = v.as.var;
            if (!vr || !w_slab_ptr_dec_hit_zero(vr)) return;
            w_rc_dec(vr->payload);
            w_slab_recycle(vr);
            return;
        }
        case W_CLOSURE: {
            WClosure *cl = v.as.cl;
            if (!cl || !w_slab_ptr_dec_hit_zero(cl)) return;
            for (size_t i = 0; i < cl->env_len; i++) w_rc_dec(cl->env[i]);
            if (cl->env) w_slab_free_raw(cl->env);
            w_slab_recycle(cl);
            return;
        }
        case W_STREAM: {
            WStream *st = v.as.stream;
            if (!st || !w_slab_ptr_dec_hit_zero(st)) return;
            if (st->state) w_slab_free_raw(st->state);
            w_slab_recycle(st);
            return;
        }
        case W_F64ARR: {
            WF64Arr *fa = v.as.f64arr;
            if (!fa || !w_slab_ptr_dec_hit_zero(fa)) return;
            if (fa->data) free(fa->data);
            w_slab_recycle(fa);
            return;
        }
        case W_BIGFLOAT: {
            WBigFloat *bf = v.as.bf;
            if (!bf || !w_slab_ptr_dec_hit_zero(bf)) return;
            if (bf->limbs) free(bf->limbs);
            w_slab_recycle(bf);
            return;
        }
        default:
            return;
    }
}

static inline void *w_val_heap_ptr(WVal v) {
    switch (v.tag) {
        case W_STR:     return v.as.str;
        case W_TUPLE:   return v.as.tup;
        case W_LIST:    return v.as.list;
        case W_MAP:     return v.as.map;
        case W_FINSET:  return v.as.finset;
        case W_STRUCT:  return v.as.st;
        case W_VARIANT: return v.as.var;
        case W_CLOSURE: return v.as.cl;
        case W_STREAM:  return v.as.stream;
        case W_F64ARR:  return v.as.f64arr;
        case W_BIGFLOAT: return v.as.bf;
        default:        return NULL;
    }
}

bool w_val_is_unique(WVal v) {
    void *p = w_val_heap_ptr(v);
    return p != NULL && w_obj_is_unique(p) && w_obj_owner_tid(p) == w_tl_heap()->tid;
}

void *w_slab_try_reuse(WVal v, WObjKind want_kind) {
    void *p = w_val_heap_ptr(v);
    if (!p || !w_obj_is_unique(p) || w_obj_owner_tid(p) != w_tl_heap()->tid) return NULL;
    if (w_obj_kind(p) != want_kind) return NULL;
    return p;
}

/* -------------------------------------------------------------------------
 * Global CLI Args, Owner Tree, Generational Slot Table & Undo Log
 * ------------------------------------------------------------------------- */

static int g_argc = 0;
static char **g_argv = NULL;

typedef struct {
    uint32_t parent;
    uint32_t first_child;
    uint32_t next_sibling;
    bool is_region;
    uint32_t inline_slots[4];
    uint32_t *slots;
    size_t slot_len;
    size_t slot_cap;
} WOwner;

static W_TLS WOwner *g_owners = NULL;
static W_TLS size_t g_owner_len = 0;
static W_TLS size_t g_owner_cap = 0;

typedef struct {
    WVal val;
    bool initialized;
    uint32_t gen;
    uint8_t lifetime;
    uint32_t owner_id;
} WSlot;

static W_TLS WSlot *g_slots = NULL;
static W_TLS size_t g_slot_len = 0;
static W_TLS size_t g_slot_cap = 0;

typedef struct {
    uint32_t slot_id;
    WVal prev_val;
    bool prev_init;
    uint32_t prev_gen;
} WUndoEntry;

static W_TLS WUndoEntry *g_undo = NULL;
static W_TLS size_t g_undo_len = 0;
static W_TLS size_t g_undo_cap = 0;
static W_TLS int g_tx_depth = 0;
static W_TLS uint32_t *g_tx_owner_marks = NULL;
static W_TLS size_t g_tx_owner_cap = 0;

static inline void w_ensure_tl_frame(void) {
    if (g_owner_len == 0) {
        g_owner_cap = 64;
        g_owners = (WOwner *)calloc(g_owner_cap, sizeof(WOwner));
        g_owner_len = 1; /* owner 0 = global/heap/static */
    }
    if (g_slot_len == 0) {
        g_slot_cap = 128;
        g_slots = (WSlot *)calloc(g_slot_cap, sizeof(WSlot));
        g_slot_len = 1; /* slot 0 reserved */
    }
}

static uint64_t w_fnv1a(const char *data, size_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)(unsigned char)data[i];
        h *= 1099511628211ULL;
    }
    return h;
}

typedef struct { WObjHdr hdr; WStr val; } WPinnedStr;
static char g_byte_chars[256][2];
static WPinnedStr g_byte_strs[256];
static WPinnedStr g_empty_str;
static bool g_str_tables_init = false;

static void w_init_str_tables(void) {
    if (g_str_tables_init) return;
    g_empty_str.hdr.meta = w_hdr_pack(W_RC_IMMORTAL, W_HDR_PINNED | W_HDR_BORROWED_DATA, W_SLAB_CLASS_LARGE, W_OBJ_STR, 0);
    g_empty_str.val.len = 0;
    g_empty_str.val.data = (char *)"";
    g_empty_str.val.hash = w_fnv1a("", 0);
    g_empty_str.val.has_hash = true;
    for (int i = 0; i < 256; i++) {
        g_byte_chars[i][0] = (char)i;
        g_byte_chars[i][1] = '\0';
        g_byte_strs[i].hdr.meta = w_hdr_pack(W_RC_IMMORTAL, W_HDR_PINNED | W_HDR_BORROWED_DATA, W_SLAB_CLASS_LARGE, W_OBJ_STR, 0);
        g_byte_strs[i].val.len = 1;
        g_byte_strs[i].val.data = g_byte_chars[i];
        g_byte_strs[i].val.hash = w_fnv1a(g_byte_chars[i], 1);
        g_byte_strs[i].val.has_hash = true;
    }
    g_str_tables_init = true;
}

static inline uint64_t w_str_hash(WStr *s) {
    if (!s->has_hash) {
        uint64_t h = w_fnv1a(s->data, s->len);
        s->hash = h;
#if defined(__GNUC__) || defined(__clang__)
        __sync_synchronize();
#endif
        s->has_hash = true;
        return h;
    }
    return s->hash;
}

void w_rt_init(int argc, char **argv) {
    struct rlimit rl;
    if (getrlimit(RLIMIT_STACK, &rl) == 0) {
        rlim_t want = (rlim_t)64 * 1024 * 1024;
        if (rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur < want) {
            rl.rlim_cur = (rl.rlim_max == RLIM_INFINITY || want < rl.rlim_max) ? want : rl.rlim_max;
            (void)setrlimit(RLIMIT_STACK, &rl);
        }
    }
    g_argc = argc;
    g_argv = argv;
    w_init_str_tables();
    w_ensure_tl_frame();
}

void w_rt_set_cli_args(int argc, char **argv) {
    g_argc = argc;
    g_argv = argv;
}

static void w_undo_record(uint32_t slot_id) {
    if (g_tx_depth <= 0) return;
    WSlot *s = &g_slots[slot_id];
    /* Any local/region slot created AFTER the innermost tx started cannot escape
     * that tx, so rollback never needs to restore its previous value. */
    if (s->owner_id != 0 && s->owner_id >= g_tx_owner_marks[g_tx_depth - 1]) return;
    if (g_undo_len >= g_undo_cap) {
        g_undo_cap = g_undo_cap ? g_undo_cap * 2 : 64;
        g_undo = (WUndoEntry *)w_xrealloc(g_undo, g_undo_cap * sizeof(WUndoEntry));
    }
    WUndoEntry e;
    e.slot_id = slot_id;
    e.prev_val = s->val;
    e.prev_init = s->initialized;
    e.prev_gen = s->gen;
    g_undo[g_undo_len++] = e;
}

size_t w_tx_begin(void) {
    if ((size_t)g_tx_depth >= g_tx_owner_cap) {
        g_tx_owner_cap = g_tx_owner_cap ? g_tx_owner_cap * 2 : 64;
        g_tx_owner_marks = (uint32_t *)w_xrealloc(g_tx_owner_marks, g_tx_owner_cap * sizeof(uint32_t));
    }
    g_tx_owner_marks[g_tx_depth++] = (uint32_t)g_owner_len;
    return g_undo_len;
}

void w_tx_commit(size_t mark) {
    (void)mark;
    if (g_tx_depth > 0) g_tx_depth--;
    if (g_tx_depth == 0) g_undo_len = 0;
}

void w_tx_rollback(size_t mark) {
    while (g_undo_len > mark) {
        WUndoEntry e = g_undo[--g_undo_len];
        g_slots[e.slot_id].val = e.prev_val;
        g_slots[e.slot_id].initialized = e.prev_init;
        g_slots[e.slot_id].gen = e.prev_gen;
    }
    if (g_tx_depth > 0) g_tx_depth--;
}

uint32_t w_new_owner(uint32_t parent_owner, bool is_region) {
    w_ensure_tl_frame();
    if (g_owner_len >= g_owner_cap) {
        g_owner_cap = g_owner_cap ? g_owner_cap * 2 : 64;
        g_owners = (WOwner *)w_xrealloc(g_owners, g_owner_cap * sizeof(WOwner));
    }
    uint32_t oid = (uint32_t)g_owner_len++;
    g_owners[oid].parent = parent_owner;
    g_owners[oid].first_child = 0;
    g_owners[oid].next_sibling = 0;
    g_owners[oid].is_region = is_region;
    g_owners[oid].slots = NULL;
    g_owners[oid].slot_len = 0;
    g_owners[oid].slot_cap = 0;
    if (parent_owner != 0 && parent_owner < g_owner_len) {
        g_owners[oid].next_sibling = g_owners[parent_owner].first_child;
        g_owners[parent_owner].first_child = oid;
    }
    return oid;
}

static inline bool w_val_has_ref(WVal v) {
    switch (v.tag) {
        case W_REF:
        case W_REGION:
            return true;
        case W_TUPLE:   return v.as.tup->has_ref;
        case W_LIST:    return v.as.list->has_ref;
        case W_STRUCT:  return v.as.st->has_ref;
        case W_VARIANT: return v.as.var->has_ref;
        default:        return false;
    }
}

bool w_owner_outlives(uint32_t outer_owner, uint32_t inner_owner) {
    if (outer_owner == 0) return true;
    if (inner_owner == 0) return false;
    uint32_t cur = inner_owner;
    while (cur != 0) {
        if (cur == outer_owner) return true;
        cur = g_owners[cur].parent;
    }
    return false;
}

static WRes w_check_escape_into(WVal val, uint32_t dst_owner) {
    if (!w_val_has_ref(val)) return w_ok(w_unit());
    switch (val.tag) {
        case W_REF:
            if (val.as.ref.owner_id != 0 && !w_owner_outlives(val.as.ref.owner_id, dst_owner)) {
                return w_fail("escape error: cannot store local/region reference into longer-lived slot");
            }
            return w_ok(w_unit());
        case W_REGION:
            if (!w_owner_outlives(val.as.region_id, dst_owner)) {
                return w_fail("escape error: cannot store region handle into longer-lived slot");
            }
            return w_ok(w_unit());
        case W_TUPLE:
            for (size_t i = 0; i < val.as.tup->len; i++) {
                WRes r = w_check_escape_into(val.as.tup->items[i], dst_owner);
                if (!r.ok) return r;
            }
            return w_ok(w_unit());
        case W_LIST:
            for (size_t i = 0; i < val.as.list->len; i++) {
                WRes r = w_check_escape_into(w_list_get_unchecked(val.as.list, i), dst_owner);
                if (!r.ok) return r;
            }
            return w_ok(w_unit());
        case W_STRUCT:
            for (size_t i = 0; i < val.as.st->len; i++) {
                WRes r = w_check_escape_into(val.as.st->fields[i].val, dst_owner);
                if (!r.ok) return r;
            }
            return w_ok(w_unit());
        case W_VARIANT:
            return w_check_escape_into(val.as.var->payload, dst_owner);
        default:
            return w_ok(w_unit());
    }
}

WRes w_check_no_escape_from_owner(WVal val, uint32_t closed_owner) {
    if (closed_owner == 0 || !w_val_has_ref(val)) return w_ok(w_unit());
    switch (val.tag) {
        case W_REF:
            if (val.as.ref.owner_id != 0 && w_owner_outlives(closed_owner, val.as.ref.owner_id)) {
                return w_fail("escape error: local/region reference cannot escape its enclosing block");
            }
            return w_ok(w_unit());
        case W_REGION:
            if (w_owner_outlives(closed_owner, val.as.region_id)) {
                return w_fail("escape error: region handle cannot escape its enclosing withRegion block");
            }
            return w_ok(w_unit());
        case W_TUPLE:
            for (size_t i = 0; i < val.as.tup->len; i++) {
                WRes r = w_check_no_escape_from_owner(val.as.tup->items[i], closed_owner);
                if (!r.ok) return r;
            }
            return w_ok(w_unit());
        case W_LIST:
            for (size_t i = 0; i < val.as.list->len; i++) {
                WRes r = w_check_no_escape_from_owner(w_list_get_unchecked(val.as.list, i), closed_owner);
                if (!r.ok) return r;
            }
            return w_ok(w_unit());
        case W_STRUCT:
            for (size_t i = 0; i < val.as.st->len; i++) {
                WRes r = w_check_no_escape_from_owner(val.as.st->fields[i].val, closed_owner);
                if (!r.ok) return r;
            }
            return w_ok(w_unit());
        case W_VARIANT:
            return w_check_no_escape_from_owner(val.as.var->payload, closed_owner);
        default:
            return w_ok(w_unit());
    }
}

void w_close_owner(uint32_t owner_id) {
    if (owner_id == 0 || owner_id >= g_owner_len) return;
    WOwner *ow = &g_owners[owner_id];
    uint32_t *sarr = ow->slots ? ow->slots : ow->inline_slots;
    for (size_t i = 0; i < ow->slot_len; i++) {
        uint32_t sid = sarr[i];
        w_undo_record(sid);
        g_slots[sid].gen++;
    }
    uint32_t child = ow->first_child;
    while (child != 0) {
        w_close_owner(child);
        child = g_owners[child].next_sibling;
    }
}

WRes w_alloc(uint8_t lifetime, uint32_t owner_id, bool has_init, WVal init_val, bool is_ptr) {
    w_ensure_tl_frame();
    if (has_init) {
        if (!is_ptr && init_val.tag == W_REF && !init_val.as.ref.is_ptr) {
            WRes dv = w_read_ref(init_val);
            if (!dv.ok) return dv;
            init_val = dv.val;
        }
        WRes esc = w_check_escape_into(init_val, owner_id);
        if (!esc.ok) return esc;
    }
    if (g_slot_len >= g_slot_cap) {
        g_slot_cap = g_slot_cap ? g_slot_cap * 2 : 128;
        g_slots = (WSlot *)w_xrealloc(g_slots, g_slot_cap * sizeof(WSlot));
    }
    uint32_t sid = (uint32_t)g_slot_len++;
    g_slots[sid].val = has_init ? init_val : w_unit();
    g_slots[sid].initialized = has_init;
    g_slots[sid].gen = 1;
    g_slots[sid].lifetime = lifetime;
    g_slots[sid].owner_id = owner_id;
    if (owner_id != 0 && owner_id < g_owner_len) {
        WOwner *ow = &g_owners[owner_id];
        if (!ow->slots && ow->slot_len < 4) {
            ow->inline_slots[ow->slot_len++] = sid;
        } else {
            if (!ow->slots) {
                ow->slot_cap = 16;
                ow->slots = (uint32_t *)w_xmalloc(ow->slot_cap * sizeof(uint32_t));
                memcpy(ow->slots, ow->inline_slots, 4 * sizeof(uint32_t));
            } else if (ow->slot_len >= ow->slot_cap) {
                ow->slot_cap *= 2;
                ow->slots = (uint32_t *)w_xrealloc(ow->slots, ow->slot_cap * sizeof(uint32_t));
            }
            ow->slots[ow->slot_len++] = sid;
        }
    }
    WVal ref_v;
    ref_v.tag = W_REF;
    ref_v.as.ref.slot_id = sid;
    ref_v.as.ref.gen = 1;
    ref_v.as.ref.owner_id = owner_id;
    ref_v.as.ref.lifetime = lifetime;
    ref_v.as.ref.is_ptr = is_ptr ? 1 : 0;
    return w_ok(ref_v);
}

WRes w_read_ref(WVal ref_val) {
    if (ref_val.tag != W_REF) return w_fail("read_ref on non-reference");
    WRef r = ref_val.as.ref;
    if (r.slot_id == 0 || r.slot_id >= g_slot_len) return w_fail("invalid reference");
    WSlot *s = &g_slots[r.slot_id];
    if (s->gen != r.gen) return w_fail("use-after-free: reference is no longer alive");
    if (!s->initialized) return w_fail("read of uninitialized reference");
    return w_ok(s->val);
}

WRes w_write_ref(WVal ref_val, WVal val) {
    if (ref_val.tag != W_REF) return w_fail("write_ref on non-reference");
    WRef r = ref_val.as.ref;
    if (r.slot_id == 0 || r.slot_id >= g_slot_len) return w_fail("invalid reference");
    WSlot *s = &g_slots[r.slot_id];
    if (s->gen != r.gen) return w_fail("use-after-free: cannot write to freed reference");
    if (val.tag == W_REF && !val.as.ref.is_ptr) {
        WRes dv = w_read_ref(val);
        if (!dv.ok) return dv;
        val = dv.val;
    }
    WRes esc = w_check_escape_into(val, r.owner_id);
    if (!esc.ok) return esc;
    w_undo_record(r.slot_id);
    s->val = val;
    s->initialized = true;
    return w_ok(val);
}

WRes w_compound_assign(const char *op, WVal ref_val, WVal rhs) {
    WRes cur = w_read_ref(ref_val);
    if (!cur.ok) return cur;
    WRes rd = w_deref(rhs);
    if (!rd.ok) return rd;
    WRes nv;
    if (strcmp(op, "+") == 0) nv = w_add(cur.val, rd.val);
    else if (strcmp(op, "-") == 0) nv = w_sub(cur.val, rd.val);
    else if (strcmp(op, "*") == 0) nv = w_mul(cur.val, rd.val);
    else return w_fail("unsupported compound assign operator");
    if (!nv.ok) return nv;
    return w_write_ref(ref_val, nv.val);
}

WRes w_delete_ref(WVal ref_val) {
    if (ref_val.tag != W_REF) return w_fail("delete requires heap Assignable or Pointer");
    WRef r = ref_val.as.ref;
    if (r.lifetime == W_LT_STATIC) return w_fail("cannot delete static reference");
    if (r.lifetime == W_LT_LOCAL) return w_fail("cannot delete local reference");
    if (r.lifetime == W_LT_REGION) return w_fail("cannot delete region reference");
    WSlot *s = &g_slots[r.slot_id];
    if (s->gen != r.gen) return w_fail("double-delete: heap reference already deleted");
    w_undo_record(r.slot_id);
    s->gen++;
    return w_ok(w_unit());
}

WVal w_is_alive(WVal ref_val) {
    if (ref_val.tag != W_REF) return w_bool(false);
    WRef r = ref_val.as.ref;
    if (r.slot_id == 0 || r.slot_id >= g_slot_len) return w_bool(false);
    return w_bool(g_slots[r.slot_id].gen == r.gen);
}

WVal w_ref_lifetime(WVal ref_val) {
    if (ref_val.tag != W_REF) return w_str_cstr("unknown");
    switch (ref_val.as.ref.lifetime) {
        case W_LT_HEAP: return w_str_cstr("heap");
        case W_LT_LOCAL: return w_str_cstr("local");
        case W_LT_STATIC: return w_str_cstr("static");
        case W_LT_REGION: return w_str_cstr("region");
        default: return w_str_cstr("unknown");
    }
}

WRes w_as_pointer(WVal ref_val) {
    if (ref_val.tag != W_REF) return w_fail("asPointer on non-reference");
    ref_val.as.ref.is_ptr = 1;
    return w_ok(ref_val);
}

WRes w_as_assignable(WVal ref_val) {
    if (ref_val.tag != W_REF) return w_fail("asAssignable on non-reference");
    ref_val.as.ref.is_ptr = 0;
    return w_ok(ref_val);
}

WRes w_with_region(WVal fn, uint32_t parent_owner) {
    uint32_t rid = w_new_owner(parent_owner, true);
    WVal rhandle;
    rhandle.tag = W_REGION;
    rhandle.as.region_id = rid;
    WRes res = w_call(fn, rhandle);
    if (!res.ok) {
        w_close_owner(rid);
        return res;
    }
    WRes esc = w_check_no_escape_from_owner(res.val, rid);
    w_close_owner(rid);
    if (!esc.ok) return esc;
    return res;
}

WRes w_region_new(WVal reg_val, bool has_init, WVal init_val, bool is_ptr) {
    if (reg_val.tag != W_REGION) return w_fail("regionNew expects Region handle");
    return w_alloc(W_LT_REGION, reg_val.as.region_id, has_init, init_val, is_ptr);
}

/* -------------------------------------------------------------------------
 * Constructors
 * ------------------------------------------------------------------------- */

WVal w_str_new(const char *s, size_t len) {
    if (!g_str_tables_init) w_init_str_tables();
    WVal v;
    v.tag = W_STR;
    if (len == 0) {
        v.as.str = &g_empty_str.val;
        return v;
    }
    if (len == 1) {
        v.as.str = &g_byte_strs[(unsigned char)s[0]].val;
        return v;
    }
    WStr *ws = (WStr *)w_slab_alloc_obj(sizeof(WStr), W_OBJ_STR, false);
    ws->len = len;
    ws->data = (char *)w_slab_alloc_raw(len + 1);
    memcpy(ws->data, s, len);
    ws->data[len] = '\0';
    ws->hash = 0;
    ws->has_hash = false;
    v.as.str = ws;
    return v;
}

WVal w_str_cstr(const char *s) {
    return w_str_new(s ? s : "", s ? strlen(s) : 0);
}

WVal w_tuple_new(size_t n, const WVal *items) {
    if (n == 0) return w_unit();
    WTuple *t = (WTuple *)w_slab_alloc_obj(sizeof(WTuple), W_OBJ_TUPLE, false);
    t->len = n;
    t->items = (WVal *)w_slab_alloc_raw(n * sizeof(WVal));
    memcpy(t->items, items, n * sizeof(WVal));
    bool hr = false;
    for (size_t i = 0; i < n; i++) {
        w_rc_inc(items[i]);
        if (w_val_has_ref(items[i])) hr = true;
    }
    t->has_ref = hr;
    WVal v;
    v.tag = W_TUPLE;
    v.as.tup = t;
    return v;
}

WVal w_pair(WVal a, WVal b) {
    WVal items[2] = {a, b};
    return w_tuple_new(2, items);
}

typedef struct { WObjHdr hdr; WList val; } WPinnedList;
static WPinnedList g_empty_list_obj = {
    { ((uint64_t)W_RC_IMMORTAL) | ((uint64_t)W_HDR_PINNED << W_HDR_FLAGS_SHIFT) | ((uint64_t)W_SLAB_CLASS_LARGE << W_HDR_CLASS_SHIFT) | ((uint64_t)W_OBJ_LIST << W_HDR_KIND_SHIFT) },
    { 0, 0, NULL, false }
};

WVal w_list_new(size_t n, const WVal *items) {
    if (n == 0) {
        WVal v;
        v.tag = W_LIST;
        v.as.list = &g_empty_list_obj.val;
        return v;
    }
    WListBuf *b = (WListBuf *)w_slab_alloc_obj(sizeof(WListBuf), W_OBJ_LISTBUF, false);
    b->used = n;
    b->cap = n < 8 ? 8 : n;
    b->items = (WVal *)w_xmalloc(b->cap * sizeof(WVal));
    bool hr = false;
    if (items) {
        memcpy(b->items, items, n * sizeof(WVal));
        for (size_t i = 0; i < n; i++) {
            w_rc_inc(items[i]);
            if (w_val_has_ref(items[i])) hr = true;
        }
    }
    WList *l = (WList *)w_slab_alloc_obj(sizeof(WList), W_OBJ_LIST, false);
    l->offset = 0;
    l->len = n;
    l->buf = b;
    l->has_ref = hr;
    WVal v;
    v.tag = W_LIST;
    v.as.list = l;
    return v;
}

WVal w_list_empty(void) {
    WVal v;
    v.tag = W_LIST;
    v.as.list = &g_empty_list_obj.val;
    return v;
}

WVal w_struct_new(const char *type_name, size_t n, const char **names, const WVal *vals) {
    WStruct *st = (WStruct *)w_slab_alloc_obj(sizeof(WStruct), W_OBJ_STRUCT, false);
    st->type_name = type_name;
    st->len = n;
    st->fields = n ? (WField *)w_slab_alloc_raw(n * sizeof(WField)) : NULL;
    bool hr = false;
    for (size_t i = 0; i < n; i++) {
        st->fields[i].name = names[i];
        st->fields[i].val = vals[i];
        w_rc_inc(vals[i]);
        if (w_val_has_ref(vals[i])) hr = true;
    }
    st->has_ref = hr;
    WVal v;
    v.tag = W_STRUCT;
    v.as.st = st;
    return v;
}

WVal w_variant_new(const char *union_name, const char *tag, WVal payload) {
    WVariant *vr = (WVariant *)w_slab_alloc_obj(sizeof(WVariant), W_OBJ_VARIANT, false);
    vr->union_name = union_name;
    vr->tag = tag;
    vr->payload = payload;
    w_rc_inc(payload);
    vr->has_ref = w_val_has_ref(payload);
    WVal v;
    v.tag = W_VARIANT;
    v.as.var = vr;
    return v;
}

WVal w_variant_new_reuse(WVal dead_var, const char *union_name, const char *tag, WVal payload) {
    if (g_tx_depth == 0) {
        WVariant *vr = (WVariant *)w_slab_try_reuse(dead_var, W_OBJ_VARIANT);
        if (vr != NULL) {
            WVal old_p = vr->payload;
            vr->union_name = union_name;
            vr->tag = tag;
            vr->payload = payload;
            w_rc_inc(payload);
            w_rc_dec(old_p);
            vr->has_ref = w_val_has_ref(payload);
            w_tl_heap()->stats.inplace_reuses++;
            return dead_var;
        }
    }
    return w_variant_new(union_name, tag, payload);
}

WVal w_closure_new(WFnPtr fn, size_t env_len, const WVal *env, const char *name) {
    WClosure *cl = (WClosure *)w_slab_alloc_obj(sizeof(WClosure), W_OBJ_CLOSURE, false);
    cl->fn = fn;
    cl->env_len = env_len;
    cl->env = env_len ? (WVal *)w_slab_alloc_raw(env_len * sizeof(WVal)) : NULL;
    if (env_len > 0 && env) {
        memcpy(cl->env, env, env_len * sizeof(WVal));
        for (size_t i = 0; i < env_len; i++) w_rc_inc(env[i]);
    }
    cl->name = name;
    WVal v;
    v.tag = W_CLOSURE;
    v.as.cl = cl;
    return v;
}

WVal w_closure_new_empty(WFnPtr fn, size_t env_len, const char *name) {
    WClosure *cl = (WClosure *)w_slab_alloc_obj(sizeof(WClosure), W_OBJ_CLOSURE, false);
    cl->fn = fn;
    cl->env_len = env_len;
    cl->env = env_len ? (WVal *)w_slab_calloc_raw(env_len * sizeof(WVal)) : NULL;
    cl->name = name;
    WVal v;
    v.tag = W_CLOSURE;
    v.as.cl = cl;
    return v;
}

/* -------------------------------------------------------------------------
 * Deref, Equality, Comparison, Arithmetic, Dispatch
 * ------------------------------------------------------------------------- */

WRes w_deref(WVal v) {
    if (v.tag == W_REF && !v.as.ref.is_ptr) {
        return w_read_ref(v);
    }
    return w_ok(v);
}

static bool w_hamt_eq_map(const WHamtNode *a, WVal b_map);
static bool w_hamt_eq_set(const WHamtNode *a, WVal b_set);

static bool w_unwrap_alg_scalar(WVal v, WVal *out) {
    if (v.tag != W_STRUCT || !v.as.st || !v.as.st->type_name) return false;
    const char *tn = v.as.st->type_name;
    bool is_mv = (strcmp(tn, "ExactMV") == 0);
    bool is_sym = (strcmp(tn, "OscExpr") == 0 || strcmp(tn, "VirExpr") == 0);
    if (!is_mv && !is_sym) return false;
    for (size_t i = 0; i < v.as.st->len; i++) {
        if (strcmp(v.as.st->fields[i].name, "terms") == 0) {
            WVal tl = v.as.st->fields[i].val;
            if (tl.tag != W_LIST) return false;
            if (tl.as.list->len == 0) {
                *out = w_int(0);
                return true;
            }
            if (tl.as.list->len == 1) {
                WVal entry = w_list_get_unchecked(tl.as.list, 0);
                if (entry.tag != W_TUPLE || entry.as.tup->len != 2) return false;
                WVal key = entry.as.tup->items[0];
                WVal coeff = entry.as.tup->items[1];
                if (is_mv && key.tag == W_INT && key.as.i == 0) {
                    *out = coeff;
                    return true;
                }
                if (is_sym && key.tag == W_LIST && key.as.list->len == 0) {
                    *out = coeff;
                    return true;
                }
            }
            return false;
        }
    }
    return false;
}

static int w_bf_cmp_raw_ptr(const WBigFloat *a, const WBigFloat *b);
static char *w_bf_format_cstr(const WBigFloat *a, int digits);

bool w_eq(WVal a, WVal b) {
    if (a.tag == W_INT && b.tag == W_FLOAT) return (double)a.as.i == b.as.f;
    if (a.tag == W_FLOAT && b.tag == W_INT) return a.as.f == (double)b.as.i;
    if (a.tag != b.tag) {
        WVal sa, sb;
        if (w_unwrap_alg_scalar(a, &sa)) return w_eq(sa, b);
        if (w_unwrap_alg_scalar(b, &sb)) return w_eq(a, sb);
        return false;
    }
    switch (a.tag) {
        case W_UNIT: return true;
        case W_BOOL: return a.as.b == b.as.b;
        case W_INT: return a.as.i == b.as.i;
        case W_FLOAT: return a.as.f == b.as.f;
        case W_ATOM: return a.as.atom == b.as.atom || strcmp(a.as.atom, b.as.atom) == 0;
        case W_STR:
            if (a.as.str == b.as.str) return true;
            if (a.as.str->len != b.as.str->len) return false;
            if (a.as.str->has_hash && b.as.str->has_hash && a.as.str->hash != b.as.str->hash) return false;
            return memcmp(a.as.str->data, b.as.str->data, a.as.str->len) == 0;
        case W_TUPLE:
            if (a.as.tup->len != b.as.tup->len) return false;
            for (size_t i = 0; i < a.as.tup->len; i++) {
                if (!w_eq(a.as.tup->items[i], b.as.tup->items[i])) return false;
            }
            return true;
        case W_LIST:
            if (a.as.list->len != b.as.list->len) return false;
            for (size_t i = 0; i < a.as.list->len; i++) {
                if (!w_eq(w_list_get_unchecked(a.as.list, i), w_list_get_unchecked(b.as.list, i))) return false;
            }
            return true;
        case W_MAP:
            if (a.as.map == b.as.map) return true;
            if (a.as.map->len != b.as.map->len) return false;
            return w_hamt_eq_map(a.as.map->root, b);
        case W_FINSET:
            if (a.as.finset == b.as.finset) return true;
            if (a.as.finset->len != b.as.finset->len) return false;
            return w_hamt_eq_set(a.as.finset->root, b);
        case W_STRUCT:
            if (a.as.st->len != b.as.st->len) return false;
            for (size_t i = 0; i < a.as.st->len; i++) {
                if (strcmp(a.as.st->fields[i].name, b.as.st->fields[i].name) != 0) return false;
                if (!w_eq(a.as.st->fields[i].val, b.as.st->fields[i].val)) return false;
            }
            return true;
        case W_VARIANT:
            return strcmp(a.as.var->tag, b.as.var->tag) == 0 && w_eq(a.as.var->payload, b.as.var->payload);
        case W_REF:
            return a.as.ref.slot_id == b.as.ref.slot_id && a.as.ref.gen == b.as.ref.gen;
        case W_REGION:
            return a.as.region_id == b.as.region_id;
        case W_CLOSURE:
            return a.as.cl == b.as.cl;
        case W_STREAM:
            return a.as.stream == b.as.stream;
        case W_TYPE:
            return strcmp(a.as.type_name, b.as.type_name) == 0;
        case W_F64ARR:
            if (a.as.f64arr == b.as.f64arr) return true;
            if (a.as.f64arr->len != b.as.f64arr->len) return false;
            for (size_t i = 0; i < a.as.f64arr->len; i++) {
                if (a.as.f64arr->data[i] != b.as.f64arr->data[i]) return false;
            }
            return true;
        case W_BIGFLOAT:
            return w_bf_cmp_raw_ptr(a.as.bf, b.as.bf) == 0;
    }
    return false;
}

WRes w_eq_or_fail(WVal a, WVal b) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    WRes db = w_deref(b);
    if (!db.ok) return db;
    if (w_eq(da.val, db.val)) return w_ok(da.val);
    return w_fail("equality check failed");
}

static int w_ord_cmp(WVal a, WVal b, bool *ok) {
    *ok = true;
    if (a.tag == W_INT && b.tag == W_INT) {
        return (a.as.i < b.as.i) ? -1 : ((a.as.i > b.as.i) ? 1 : 0);
    }
    if ((a.tag == W_INT || a.tag == W_FLOAT) && (b.tag == W_INT || b.tag == W_FLOAT)) {
        double da = (a.tag == W_INT) ? (double)a.as.i : a.as.f;
        double db = (b.tag == W_INT) ? (double)b.as.i : b.as.f;
        return (da < db) ? -1 : ((da > db) ? 1 : 0);
    }
    if (a.tag == W_STR && b.tag == W_STR) {
        int c = strcmp(a.as.str->data, b.as.str->data);
        return (c < 0) ? -1 : ((c > 0) ? 1 : 0);
    }
    *ok = false;
    return 0;
}

WRes w_cmp_op(const char *op, WVal a, WVal b, bool as_bool) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    WRes db = w_deref(b);
    if (!db.ok) return db;
    bool res = false;
    if (strcmp(op, "==") == 0 || strcmp(op, "=?") == 0 || strcmp(op, "=") == 0) {
        res = w_eq(da.val, db.val);
    } else if (strcmp(op, "≠") == 0 || strcmp(op, "≠?") == 0) {
        res = !w_eq(da.val, db.val);
    } else {
        bool ok = false;
        int c = w_ord_cmp(da.val, db.val, &ok);
        if (!ok) return w_fail("incomparable values");
        if (strcmp(op, "<") == 0 || strcmp(op, "<?") == 0) res = (c < 0);
        else if (strcmp(op, "<=") == 0 || strcmp(op, "<=?") == 0) res = (c <= 0);
        else if (strcmp(op, ">") == 0 || strcmp(op, ">?") == 0) res = (c > 0);
        else if (strcmp(op, ">=") == 0 || strcmp(op, ">=?") == 0) res = (c >= 0);
        else return w_fail("unknown comparison op");
    }
    if (as_bool) return w_ok(w_bool(res));
    return res ? w_ok(da.val) : w_fail("comparison failed");
}

WRes w_add(WVal a, WVal b) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    WRes db = w_deref(b);
    if (!db.ok) return db;
    a = da.val;
    b = db.val;
    if (a.tag == W_INT && b.tag == W_INT) return w_ok(w_int(a.as.i + b.as.i));
    if ((a.tag == W_INT || a.tag == W_FLOAT) && (b.tag == W_INT || b.tag == W_FLOAT)) {
        double x = (a.tag == W_INT) ? (double)a.as.i : a.as.f;
        double y = (b.tag == W_INT) ? (double)b.as.i : b.as.f;
        return w_ok(w_float(x + y));
    }
    if (a.tag == W_STR && b.tag == W_STR) {
        size_t n = a.as.str->len + b.as.str->len;
        char *buf = (char *)w_xmalloc(n + 1);
        memcpy(buf, a.as.str->data, a.as.str->len);
        memcpy(buf + a.as.str->len, b.as.str->data, b.as.str->len);
        buf[n] = '\0';
        WVal r = w_str_new(buf, n);
        free(buf);
        return w_ok(r);
    }
    if (a.tag == W_LIST && b.tag == W_LIST) return w_list_concat(a, b);
    return w_fail("unsupported operands for '+'");
}

WRes w_sub(WVal a, WVal b) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    WRes db = w_deref(b);
    if (!db.ok) return db;
    a = da.val;
    b = db.val;
    if (a.tag == W_INT && b.tag == W_INT) return w_ok(w_int(a.as.i - b.as.i));
    if ((a.tag == W_INT || a.tag == W_FLOAT) && (b.tag == W_INT || b.tag == W_FLOAT)) {
        double x = (a.tag == W_INT) ? (double)a.as.i : a.as.f;
        double y = (b.tag == W_INT) ? (double)b.as.i : b.as.f;
        return w_ok(w_float(x - y));
    }
    return w_fail("unsupported operands for '-'");
}

WRes w_neg(WVal a) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    a = da.val;
    if (a.tag == W_INT) {
        if (a.as.i == INT64_MIN) return w_fail("integer negation overflow");
        return w_ok(w_int(-a.as.i));
    }
    if (a.tag == W_FLOAT) return w_ok(w_float(-a.as.f));
    return w_fail("unsupported operand for prefix '-'");
}

WRes w_assert_nat(WVal v) {
    WRes dv = w_deref(v);
    if (!dv.ok) return dv;
    if (dv.val.tag != W_INT) return w_fail("Nat constraint failed: expected integer");
    if (dv.val.as.i < 0) return w_fail("Nat constraint failed: negative value");
    return w_ok(dv.val);
}

WRes w_sub_nat(WVal a, WVal b) {
    WRes da = w_assert_nat(a);
    if (!da.ok) return da;
    WRes db = w_assert_nat(b);
    if (!db.ok) return db;
    if (da.val.as.i < db.val.as.i) return w_fail("Nat subtraction underflow: a < b");
    return w_ok(w_int(da.val.as.i - db.val.as.i));
}

WRes w_mul(WVal a, WVal b) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    WRes db = w_deref(b);
    if (!db.ok) return db;
    a = da.val;
    b = db.val;
    if (a.tag == W_INT && b.tag == W_INT) return w_ok(w_int(a.as.i * b.as.i));
    if ((a.tag == W_INT || a.tag == W_FLOAT) && (b.tag == W_INT || b.tag == W_FLOAT)) {
        double x = (a.tag == W_INT) ? (double)a.as.i : a.as.f;
        double y = (b.tag == W_INT) ? (double)b.as.i : b.as.f;
        return w_ok(w_float(x * y));
    }
    return w_fail("unsupported operands for '*'");
}

WRes w_div(WVal a, WVal b) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    WRes db = w_deref(b);
    if (!db.ok) return db;
    a = da.val;
    b = db.val;
    if (a.tag == W_INT && b.tag == W_INT) {
        if (b.as.i == 0) return w_fail("division by zero");
        if (a.as.i % b.as.i == 0) return w_ok(w_int(a.as.i / b.as.i));
        return w_ok(w_float((double)a.as.i / (double)b.as.i));
    }
    if ((a.tag == W_INT || a.tag == W_FLOAT) && (b.tag == W_INT || b.tag == W_FLOAT)) {
        double x = (a.tag == W_INT) ? (double)a.as.i : a.as.f;
        double y = (b.tag == W_INT) ? (double)b.as.i : b.as.f;
        if (y == 0.0) return w_fail("division by zero");
        return w_ok(w_float(x / y));
    }
    return w_fail("unsupported operands for '/'");
}

WRes w_pow(WVal a, WVal b) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    WRes db = w_deref(b);
    if (!db.ok) return db;
    a = da.val;
    b = db.val;
    if (a.tag == W_INT && b.tag == W_INT && b.as.i >= 0) {
        int64_t r = 1, base = a.as.i, exp = b.as.i;
        while (exp > 0) {
            if (exp & 1) r *= base;
            base *= base;
            exp >>= 1;
        }
        return w_ok(w_int(r));
    }
    if ((a.tag == W_INT || a.tag == W_FLOAT) && (b.tag == W_INT || b.tag == W_FLOAT)) {
        double x = (a.tag == W_INT) ? (double)a.as.i : a.as.f;
        double y = (b.tag == W_INT) ? (double)b.as.i : b.as.f;
        return w_ok(w_float(pow(x, y)));
    }
    return w_fail("unsupported operands for '^'");
}

WRes w_call(WVal fn, WVal arg) {
    if (fn.tag == W_CLOSURE) {
        return fn.as.cl->fn(fn.as.cl->env, arg);
    }
    if (fn.tag == W_STREAM) {
        return w_stream_next(fn);
    }
    return w_fail("attempted to call non-procedure value");
}

WRes w_fallback(WVal f, WVal g, WVal arg) {
    size_t mark = w_tx_begin();
    WRes r1 = w_call(f, arg);
    if (r1.ok) {
        w_tx_commit(mark);
        return r1;
    }
    w_tx_rollback(mark);
    return w_call(g, arg);
}

WRes w_combine_plus(WVal f, WVal g, WVal arg) {
    size_t m1 = w_tx_begin();
    WRes r1 = w_call(f, arg);
    if (!r1.ok) {
        w_tx_rollback(m1);
        return w_call(g, arg);
    }
    /* Both might succeed: test right branch in isolated tx */
    size_t m2 = w_tx_begin();
    WRes r2 = w_call(g, arg);
    if (!r2.ok) {
        w_tx_rollback(m2);
        w_tx_commit(m1);
        return r1;
    }
    w_tx_rollback(m2);
    if (!w_eq(r1.val, r2.val)) {
        w_tx_rollback(m1);
        return w_fail("combine '+' branches disagreed");
    }
    w_tx_commit(m1);
    return r1;
}

WRes w_tuple_get(WVal tup, size_t idx) {
    WRes dt = w_deref(tup);
    if (!dt.ok) return dt;
    tup = dt.val;
    if (tup.tag != W_TUPLE || idx >= tup.as.tup->len) return w_fail("tuple index out of bounds");
    return w_ok(tup.as.tup->items[idx]);
}

WRes w_list_cons(WVal head, WVal tail) {
    WRes dh = w_deref(head);
    if (!dh.ok) return dh;
    WRes dt = w_deref(tail);
    if (!dt.ok) return dt;
    if (dt.val.tag != W_LIST) return w_fail("list cons tail is not a List");
    size_t n = dt.val.as.list->len;
    WVal *items = (WVal *)w_xmalloc((n + 1) * sizeof(WVal));
    items[0] = dh.val;
    if (n > 0) memcpy(items + 1, dt.val.as.list->buf->items + dt.val.as.list->offset, n * sizeof(WVal));
    WVal r = w_list_new(n + 1, items);
    free(items);
    return w_ok(r);
}

WRes w_list_uncons(WVal xs, WVal *out_head, WVal *out_tail) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST || dx.val.as.list->len == 0) return w_fail("cannot destructure empty List");
    WList *ol = dx.val.as.list;
    *out_head = w_list_get_unchecked(ol, 0);
    WList *tl = (WList *)w_slab_alloc_obj(sizeof(WList), W_OBJ_LIST, false);
    tl->offset = ol->offset + 1;
    tl->len = ol->len - 1;
    tl->buf = ol->buf;
    w_slab_ptr_inc(ol->buf);
    tl->has_ref = ol->has_ref;
    WVal tv;
    tv.tag = W_LIST;
    tv.as.list = tl;
    *out_tail = tv;
    return w_ok(dx.val);
}

/* --- Bound Method Thunks for `.set`, `.at`, `.put`, `.get`, etc. --- */
static WRes w_thunk_ref_set(WVal *env, WVal arg) { return w_write_ref(env[0], arg); }
static WRes w_thunk_list_at(WVal *env, WVal arg) { return w_list_at(env[0], arg); }
static WRes w_thunk_str_char_at(WVal *env, WVal arg) { return w_str_char_at(env[0], arg); }
static WRes w_thunk_str_slice(WVal *env, WVal arg) {
    WRes a = w_tuple_get(arg, 0), b = w_tuple_get(arg, 1);
    if (!a.ok) return a;
    if (!b.ok) return b;
    return w_str_slice(env[0], a.val, b.val);
}
static WRes w_thunk_str_sw(WVal *env, WVal arg) { return w_str_starts_with(env[0], arg); }
static WRes w_thunk_str_ew(WVal *env, WVal arg) { return w_str_ends_with(env[0], arg); }
static WRes w_thunk_str_ct(WVal *env, WVal arg) { return w_str_contains(env[0], arg); }
static WRes w_thunk_map_has(WVal *env, WVal arg) { return w_map_has(env[0], arg); }
static WRes w_thunk_map_get(WVal *env, WVal arg) { return w_map_get(env[0], arg); }
static WRes w_thunk_map_rem(WVal *env, WVal arg) { return w_map_remove(env[0], arg); }
static WRes w_thunk_map_put(WVal *env, WVal arg) {
    WRes k = w_tuple_get(arg, 0), v = w_tuple_get(arg, 1);
    if (!k.ok) return k;
    if (!v.ok) return v;
    return w_map_put(env[0], k.val, v.val);
}
static WRes w_thunk_map_get_or(WVal *env, WVal arg) {
    WRes k = w_tuple_get(arg, 0), d = w_tuple_get(arg, 1);
    if (!k.ok) return k;
    if (!d.ok) return d;
    return w_map_get_or(env[0], k.val, d.val);
}
static WRes w_thunk_fs_has(WVal *env, WVal arg) { return w_finset_has(env[0], arg); }
static WRes w_thunk_fs_add(WVal *env, WVal arg) { return w_finset_add(env[0], arg); }
static WRes w_thunk_fs_rem(WVal *env, WVal arg) { return w_finset_remove(env[0], arg); }
static WRes w_thunk_fs_un(WVal *env, WVal arg) { return w_finset_union(env[0], arg); }
static WRes w_thunk_fs_in(WVal *env, WVal arg) { return w_finset_inter(env[0], arg); }
static WRes w_thunk_fs_df(WVal *env, WVal arg) { return w_finset_diff(env[0], arg); }
static WRes w_thunk_f64_at(WVal *env, WVal arg) { return w_f64_get(env[0], arg); }
static WRes w_thunk_reg_new(WVal *env, WVal arg) {
    if (arg.tag == W_TUPLE && arg.as.tup->len == 2 && arg.as.tup->items[0].tag == W_TYPE) {
        bool is_p = strncmp(arg.as.tup->items[0].as.type_name, "Pointer", 7) == 0;
        return w_region_new(env[0], true, arg.as.tup->items[1], is_p);
    }
    if (arg.tag == W_TYPE) {
        bool is_p = strncmp(arg.as.type_name, "Pointer", 7) == 0;
        return w_region_new(env[0], false, w_unit(), is_p);
    }
    return w_region_new(env[0], true, arg, false);
}

WRes w_field_get(WVal obj, const char *atom) {
    if (obj.tag == W_REF) {
        if (strcmp(atom, ".get") == 0) return w_read_ref(obj);
        if (strcmp(atom, ".set") == 0) return w_ok(w_closure_new(w_thunk_ref_set, 1, &obj, "ref.set"));
        if (strcmp(atom, ".isAlive") == 0) return w_ok(w_is_alive(obj));
        if (strcmp(atom, ".lifetime") == 0) return w_ok(w_ref_lifetime(obj));
        if (strcmp(atom, ".asPointer") == 0) return w_as_pointer(obj);
        if (strcmp(atom, ".asAssignable") == 0) return w_as_assignable(obj);
        if (!obj.as.ref.is_ptr) {
            WRes dv = w_read_ref(obj);
            if (!dv.ok) return dv;
            obj = dv.val;
        } else {
            return w_fail("unknown field on Pointer");
        }
    }
    if (obj.tag == W_REGION) {
        if (strcmp(atom, ".new") == 0) return w_ok(w_closure_new(w_thunk_reg_new, 1, &obj, "region.new"));
        return w_fail("unknown field on Region");
    }
    if (obj.tag == W_STRUCT) {
        const char *fname = (atom[0] == '.') ? atom + 1 : atom;
        for (size_t i = 0; i < obj.as.st->len; i++) {
            if (strcmp(obj.as.st->fields[i].name, fname) == 0) return w_ok(obj.as.st->fields[i].val);
        }
        return w_fail("no such field on Structure");
    }
    if (obj.tag == W_LIST) {
        if (strcmp(atom, ".length") == 0) return w_ok(w_int((int64_t)obj.as.list->len));
        if (strcmp(atom, ".at") == 0) return w_ok(w_closure_new(w_thunk_list_at, 1, &obj, "list.at"));
        return w_fail("unknown field on List");
    }
    if (obj.tag == W_F64ARR) {
        if (strcmp(atom, ".length") == 0) return w_ok(w_int((int64_t)obj.as.f64arr->len));
        if (strcmp(atom, ".at") == 0) return w_ok(w_closure_new(w_thunk_f64_at, 1, &obj, "f64arr.at"));
        return w_fail("unknown field on Float64Array");
    }
    if (obj.tag == W_STR) {
        if (strcmp(atom, ".length") == 0) return w_ok(w_int((int64_t)obj.as.str->len));
        if (strcmp(atom, ".charAt") == 0) return w_ok(w_closure_new(w_thunk_str_char_at, 1, &obj, "str.charAt"));
        if (strcmp(atom, ".slice") == 0) return w_ok(w_closure_new(w_thunk_str_slice, 1, &obj, "str.slice"));
        if (strcmp(atom, ".startsWith") == 0) return w_ok(w_closure_new(w_thunk_str_sw, 1, &obj, "str.startsWith"));
        if (strcmp(atom, ".endsWith") == 0) return w_ok(w_closure_new(w_thunk_str_ew, 1, &obj, "str.endsWith"));
        if (strcmp(atom, ".contains") == 0) return w_ok(w_closure_new(w_thunk_str_ct, 1, &obj, "str.contains"));
        return w_fail("unknown field on String");
    }
    if (obj.tag == W_MAP) {
        if (strcmp(atom, ".size") == 0 || strcmp(atom, ".length") == 0) return w_map_size(obj);
        if (strcmp(atom, ".keys") == 0) return w_map_keys(obj);
        if (strcmp(atom, ".values") == 0) return w_map_values(obj);
        if (strcmp(atom, ".entries") == 0) return w_map_entries(obj);
        if (strcmp(atom, ".has") == 0) return w_ok(w_closure_new(w_thunk_map_has, 1, &obj, "map.has"));
        if (strcmp(atom, ".get") == 0) return w_ok(w_closure_new(w_thunk_map_get, 1, &obj, "map.get"));
        if (strcmp(atom, ".remove") == 0) return w_ok(w_closure_new(w_thunk_map_rem, 1, &obj, "map.remove"));
        if (strcmp(atom, ".put") == 0) return w_ok(w_closure_new(w_thunk_map_put, 1, &obj, "map.put"));
        if (strcmp(atom, ".getOr") == 0) return w_ok(w_closure_new(w_thunk_map_get_or, 1, &obj, "map.getOr"));
        return w_fail("unknown field on Map");
    }
    if (obj.tag == W_FINSET) {
        if (strcmp(atom, ".size") == 0 || strcmp(atom, ".length") == 0) return w_finset_size(obj);
        if (strcmp(atom, ".toList") == 0) return w_finset_to_list(obj);
        if (strcmp(atom, ".has") == 0) return w_ok(w_closure_new(w_thunk_fs_has, 1, &obj, "finset.has"));
        if (strcmp(atom, ".add") == 0) return w_ok(w_closure_new(w_thunk_fs_add, 1, &obj, "finset.add"));
        if (strcmp(atom, ".remove") == 0) return w_ok(w_closure_new(w_thunk_fs_rem, 1, &obj, "finset.remove"));
        if (strcmp(atom, ".union") == 0) return w_ok(w_closure_new(w_thunk_fs_un, 1, &obj, "finset.union"));
        if (strcmp(atom, ".inter") == 0) return w_ok(w_closure_new(w_thunk_fs_in, 1, &obj, "finset.inter"));
        if (strcmp(atom, ".diff") == 0) return w_ok(w_closure_new(w_thunk_fs_df, 1, &obj, "finset.diff"));
        return w_fail("unknown field on FinSet");
    }
    if (obj.tag == W_STREAM) {
        if (strcmp(atom, ".next") == 0) return w_stream_next(obj);
        if (strcmp(atom, ".isEmpty") == 0) return w_stream_is_empty(obj);
        if (strcmp(atom, ".toList") == 0) return w_stream_to_list(obj);
        return w_fail("unknown field on Stream");
    }
    return w_fail("field access on unsupported value");
}

/* -------------------------------------------------------------------------
 * Streams & `for`
 * ------------------------------------------------------------------------- */

typedef struct {
    WVal list_val;
    size_t idx;
} WListStreamState;

static int w_list_stream_step(void *st, WVal *out_item, WStream **out_next, const char **out_err) {
    (void)out_err;
    WListStreamState *ls = (WListStreamState *)st;
    if (ls->idx >= ls->list_val.as.list->len) return 0;
    *out_item = w_list_get_unchecked(ls->list_val.as.list, ls->idx);
    WListStreamState *ns = (WListStreamState *)w_slab_alloc_raw(sizeof(WListStreamState));
    ns->list_val = ls->list_val;
    ns->idx = ls->idx + 1;
    WStream *nxt = (WStream *)w_slab_alloc_obj(sizeof(WStream), W_OBJ_STREAM, false);
    nxt->is_action = false;
    nxt->step_fn = w_list_stream_step;
    nxt->state = ns;
    *out_next = nxt;
    return 1;
}

WVal w_stream_from_list(WVal list_val) {
    WListStreamState *st = (WListStreamState *)w_slab_alloc_raw(sizeof(WListStreamState));
    st->list_val = list_val;
    st->idx = 0;
    WStream *s = (WStream *)w_slab_alloc_obj(sizeof(WStream), W_OBJ_STREAM, false);
    s->is_action = false;
    s->step_fn = w_list_stream_step;
    s->state = st;
    WVal v;
    v.tag = W_STREAM;
    v.as.stream = s;
    return v;
}

typedef struct {
    int64_t rem;
    WStream *inner;
} WTakeStreamState;

static int w_take_stream_step(void *st, WVal *out_item, WStream **out_next, const char **out_err) {
    WTakeStreamState *ts = (WTakeStreamState *)st;
    if (ts->rem <= 0) return 0;
    WStream *inner_next = NULL;
    int rc = ts->inner->step_fn(ts->inner->state, out_item, &inner_next, out_err);
    if (rc != 1) return rc;
    WTakeStreamState *ns = (WTakeStreamState *)w_slab_alloc_raw(sizeof(WTakeStreamState));
    ns->rem = ts->rem - 1;
    ns->inner = inner_next;
    WStream *nxt = (WStream *)w_slab_alloc_obj(sizeof(WStream), W_OBJ_STREAM, false);
    nxt->is_action = ts->inner->is_action;
    nxt->step_fn = w_take_stream_step;
    nxt->state = ns;
    *out_next = nxt;
    return 1;
}

WVal w_stream_take_lazy(WVal n_val, WVal src) {
    WVal s_val = src;
    if (s_val.tag == W_LIST) s_val = w_stream_from_list(s_val);
    if (s_val.tag == W_FINSET) s_val = w_stream_from_list(w_finset_to_list(s_val).val);
    WTakeStreamState *ts = (WTakeStreamState *)w_slab_alloc_raw(sizeof(WTakeStreamState));
    ts->rem = (n_val.tag == W_INT && n_val.as.i > 0) ? n_val.as.i : 0;
    ts->inner = s_val.as.stream;
    WStream *s = (WStream *)w_slab_alloc_obj(sizeof(WStream), W_OBJ_STREAM, false);
    s->is_action = ts->inner->is_action;
    s->step_fn = w_take_stream_step;
    s->state = ts;
    WVal v;
    v.tag = W_STREAM;
    v.as.stream = s;
    return v;
}

WRes w_stream_next(WVal stream_val) {
    if (stream_val.tag != W_STREAM) return w_fail("stream.next on non-Stream");
    WVal item;
    WStream *nxt = NULL;
    const char *err = NULL;
    int rc = stream_val.as.stream->step_fn(stream_val.as.stream->state, &item, &nxt, &err);
    if (rc < 0) return w_fail(err ? err : "stream error");
    if (rc == 0) return w_fail("stream exhausted (end of stream)");
    WVal ns;
    ns.tag = W_STREAM;
    ns.as.stream = nxt;
    return w_ok(w_pair(item, ns));
}

WRes w_stream_is_empty(WVal stream_val) {
    if (stream_val.tag != W_STREAM) return w_fail("stream.isEmpty on non-Stream");
    size_t mark = w_tx_begin();
    WVal item;
    WStream *nxt = NULL;
    const char *err = NULL;
    int rc = stream_val.as.stream->step_fn(stream_val.as.stream->state, &item, &nxt, &err);
    w_tx_rollback(mark);
    if (rc < 0) return w_fail(err ? err : "stream error");
    return w_ok(w_bool(rc == 0));
}

WRes w_stream_to_list(WVal stream_val) {
    if (stream_val.tag != W_STREAM) return w_fail("stream.toList on non-Stream");
    size_t cap = 16, len = 0;
    WVal *items = (WVal *)w_xmalloc(cap * sizeof(WVal));
    WStream *cur = stream_val.as.stream;
    for (;;) {
        WVal item;
        WStream *nxt = NULL;
        const char *err = NULL;
        int rc = cur->step_fn(cur->state, &item, &nxt, &err);
        if (rc < 0) { free(items); return w_fail(err ? err : "stream error"); }
        if (rc == 0) break;
        if (len >= cap) { cap *= 2; items = (WVal *)w_xrealloc(items, cap * sizeof(WVal)); }
        items[len++] = item;
        cur = nxt;
    }
    WVal r = w_list_new(len, items);
    free(items);
    return w_ok(r);
}

WRes w_stream_take(WVal n_val, WVal src) {
    WRes dn = w_deref(n_val);
    if (!dn.ok) return dn;
    WRes ds = w_deref(src);
    if (!ds.ok) return ds;
    if (dn.val.tag != W_INT || dn.val.as.i < 0) return w_fail("take expects non-negative Nat");
    WVal s_val = ds.val;
    if (s_val.tag == W_LIST) s_val = w_stream_from_list(s_val);
    if (s_val.tag == W_FINSET) s_val = w_stream_from_list(w_finset_to_list(s_val).val);
    if (s_val.tag != W_STREAM) return w_fail("take expects Stream or List");
    size_t n = (size_t)dn.val.as.i;
    WVal *items = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    size_t len = 0;
    WStream *cur = s_val.as.stream;
    for (size_t i = 0; i < n; i++) {
        WVal item;
        WStream *nxt = NULL;
        const char *err = NULL;
        int rc = cur->step_fn(cur->state, &item, &nxt, &err);
        if (rc < 0) { free(items); return w_fail(err ? err : "stream error"); }
        if (rc == 0) break;
        items[len++] = item;
        cur = nxt;
    }
    WVal r = w_list_new(len, items);
    free(items);
    return w_ok(r);
}

WRes w_for_each(WVal iterable, WVal body_closure) {
    WRes di = w_deref(iterable);
    if (!di.ok) return di;
    iterable = di.val;
    if (iterable.tag == W_LIST) {
        size_t n = iterable.as.list->len;
        WVal *outs = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
        for (size_t i = 0; i < n; i++) {
            WRes r = w_call(body_closure, w_list_get_unchecked(iterable.as.list, i));
            if (!r.ok) { free(outs); return r; }
            outs[i] = r.val;
        }
        WVal res = w_list_new(n, outs);
        free(outs);
        return w_ok(res);
    }
    if (iterable.tag == W_F64ARR) {
        size_t n = iterable.as.f64arr->len;
        WVal *outs = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
        for (size_t i = 0; i < n; i++) {
            WRes r = w_call(body_closure, w_float(iterable.as.f64arr->data[i]));
            if (!r.ok) { free(outs); return r; }
            outs[i] = r.val;
        }
        WVal res = w_list_new(n, outs);
        free(outs);
        return w_ok(res);
    }
    if (iterable.tag == W_FINSET) {
        return w_for_each(w_finset_to_list(iterable).val, body_closure);
    }
    if (iterable.tag == W_STREAM) {
        size_t cap = 16, len = 0;
        WVal *outs = (WVal *)w_xmalloc(cap * sizeof(WVal));
        WStream *cur = iterable.as.stream;
        for (;;) {
            WVal item;
            WStream *nxt = NULL;
            const char *err = NULL;
            int rc = cur->step_fn(cur->state, &item, &nxt, &err);
            if (rc < 0) { free(outs); return w_fail(err ? err : "stream error"); }
            if (rc == 0) break;
            WRes r = w_call(body_closure, item);
            if (!r.ok) { free(outs); return r; }
            if (len >= cap) { cap *= 2; outs = (WVal *)w_xrealloc(outs, cap * sizeof(WVal)); }
            outs[len++] = r.val;
            cur = nxt;
        }
        WVal res = w_list_new(len, outs);
        free(outs);
        return w_ok(res);
    }
    return w_fail("'for' expects List, FinSet, or Stream");
}

/* -------------------------------------------------------------------------
 * Phase 0 Stdlib: Strings & Regex
 * ------------------------------------------------------------------------- */

WRes w_str_len(WVal s) {
    WRes ds = w_deref(s);
    if (!ds.ok) return ds;
    if (ds.val.tag != W_STR) return w_fail("strLen expects String");
    return w_ok(w_int((int64_t)ds.val.as.str->len));
}

WRes w_str_char_at(WVal s, WVal idx) {
    WRes ds = w_deref(s), di = w_deref(idx);
    if (!ds.ok) return ds;
    if (!di.ok) return di;
    if (ds.val.tag != W_STR || di.val.tag != W_INT) return w_fail("charAt type error");
    int64_t i = di.val.as.i;
    if (i < 0 || (size_t)i >= ds.val.as.str->len) return w_fail("charAt index out of bounds");
    return w_ok(w_str_new(ds.val.as.str->data + i, 1));
}

WRes w_str_slice(WVal s, WVal a, WVal b) {
    WRes ds = w_deref(s), da = w_deref(a), db = w_deref(b);
    if (!ds.ok) return ds;
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (ds.val.tag != W_STR || da.val.tag != W_INT || db.val.tag != W_INT) return w_fail("strSlice type error");
    int64_t n = (int64_t)ds.val.as.str->len;
    int64_t i = da.val.as.i, j = db.val.as.i;
    if (i < 0) i += n;
    if (j < 0) j += n;
    if (i < 0) i = 0;
    if (j > n) j = n;
    if (j <= i) return w_ok(w_str_new("", 0));
    if (i == 0 && j == n) return w_ok(ds.val);
    if (j == n && (j - i) > 1) {
        WStr *ws = (WStr *)w_slab_alloc_obj(sizeof(WStr), W_OBJ_STR, false);
        w_obj_hdr(ws)->meta |= ((uint64_t)W_HDR_BORROWED_DATA << W_HDR_FLAGS_SHIFT);
        ws->len = (size_t)(j - i);
        ws->data = ds.val.as.str->data + i;
        ws->hash = 0;
        ws->has_hash = false;
        WVal v;
        v.tag = W_STR;
        v.as.str = ws;
        return w_ok(v);
    }
    return w_ok(w_str_new(ds.val.as.str->data + i, (size_t)(j - i)));
}

WRes w_str_starts_with(WVal s, WVal pre) {
    WRes ds = w_deref(s), dp = w_deref(pre);
    if (!ds.ok) return ds;
    if (!dp.ok) return dp;
    if (ds.val.tag != W_STR || dp.val.tag != W_STR) return w_fail("startsWith expects Strings");
    size_t pl = dp.val.as.str->len;
    bool ok = ds.val.as.str->len >= pl && memcmp(ds.val.as.str->data, dp.val.as.str->data, pl) == 0;
    return w_ok(w_bool(ok));
}

WRes w_str_ends_with(WVal s, WVal suf) {
    WRes ds = w_deref(s), dp = w_deref(suf);
    if (!ds.ok) return ds;
    if (!dp.ok) return dp;
    if (ds.val.tag != W_STR || dp.val.tag != W_STR) return w_fail("endsWith expects Strings");
    size_t sl = ds.val.as.str->len, pl = dp.val.as.str->len;
    bool ok = sl >= pl && memcmp(ds.val.as.str->data + (sl - pl), dp.val.as.str->data, pl) == 0;
    return w_ok(w_bool(ok));
}

WRes w_str_contains(WVal s, WVal sub) {
    WRes ds = w_deref(s), dp = w_deref(sub);
    if (!ds.ok) return ds;
    if (!dp.ok) return dp;
    if (ds.val.tag != W_STR || dp.val.tag != W_STR) return w_fail("strContains expects Strings");
    return w_ok(w_bool(strstr(ds.val.as.str->data, dp.val.as.str->data) != NULL));
}

WRes w_str_index_of(WVal s, WVal sub, WVal start) {
    WRes ds = w_deref(s), dp = w_deref(sub), di = w_deref(start);
    if (!ds.ok) return ds;
    if (!dp.ok) return dp;
    if (!di.ok) return di;
    if (ds.val.tag != W_STR || dp.val.tag != W_STR || di.val.tag != W_INT) return w_fail("indexOf type error");
    int64_t pos = di.val.as.i;
    if (pos < 0) pos = 0;
    if ((size_t)pos > ds.val.as.str->len) return w_ok(w_int(-1));
    const char *hit = strstr(ds.val.as.str->data + pos, dp.val.as.str->data);
    if (!hit) return w_ok(w_int(-1));
    return w_ok(w_int((int64_t)(hit - ds.val.as.str->data)));
}

WRes w_str_split(WVal s, WVal sep) {
    WRes ds = w_deref(s), dp = w_deref(sep);
    if (!ds.ok) return ds;
    if (!dp.ok) return dp;
    if (ds.val.tag != W_STR || dp.val.tag != W_STR) return w_fail("strSplit expects Strings");
    const char *src = ds.val.as.str->data;
    size_t slen = ds.val.as.str->len;
    const char *d = dp.val.as.str->data;
    size_t dlen = dp.val.as.str->len;
    size_t cap = 16, len = 0;
    WVal *parts = (WVal *)w_xmalloc(cap * sizeof(WVal));
    if (dlen == 0) {
        for (size_t i = 0; i < slen; i++) {
            if (len >= cap) { cap *= 2; parts = (WVal *)w_xrealloc(parts, cap * sizeof(WVal)); }
            parts[len++] = w_str_new(src + i, 1);
        }
    } else {
        const char *cur = src;
        for (;;) {
            const char *hit = strstr(cur, d);
            if (len >= cap) { cap *= 2; parts = (WVal *)w_xrealloc(parts, cap * sizeof(WVal)); }
            if (!hit) {
                parts[len++] = w_str_new(cur, strlen(cur));
                break;
            }
            parts[len++] = w_str_new(cur, (size_t)(hit - cur));
            cur = hit + dlen;
        }
    }
    WVal r = w_list_new(len, parts);
    free(parts);
    return w_ok(r);
}

WRes w_str_join(WVal sep, WVal xs) {
    WRes dp = w_deref(sep), dx = w_deref(xs);
    if (!dp.ok) return dp;
    if (!dx.ok) return dx;
    if (dp.val.tag != W_STR || dx.val.tag != W_LIST) return w_fail("strJoin type error");
    size_t n = dx.val.as.list->len;
    size_t dlen = dp.val.as.str->len;
    size_t total = 0;
    for (size_t i = 0; i < n; i++) {
        WVal el = w_list_get_unchecked(dx.val.as.list, i);
        if (el.tag != W_STR) return w_fail("strJoin element is not String");
        total += el.as.str->len;
        if (i + 1 < n) total += dlen;
    }
    char *buf = (char *)w_xmalloc(total + 1);
    size_t off = 0;
    for (size_t i = 0; i < n; i++) {
        WStr *it = w_list_get_unchecked(dx.val.as.list, i).as.str;
        if (it->len > 0) { memcpy(buf + off, it->data, it->len); off += it->len; }
        if (i + 1 < n && dlen > 0) { memcpy(buf + off, dp.val.as.str->data, dlen); off += dlen; }
    }
    buf[off] = '\0';
    WVal r = w_str_new(buf, off);
    free(buf);
    return w_ok(r);
}

WRes w_str_replace(WVal s, WVal old_s, WVal new_s) {
    WRes ds = w_deref(s), dold = w_deref(old_s), dnew = w_deref(new_s);
    if (!ds.ok) return ds;
    if (!dold.ok) return dold;
    if (!dnew.ok) return dnew;
    if (ds.val.tag != W_STR || dold.val.tag != W_STR || dnew.val.tag != W_STR) return w_fail("strReplace expects Strings");
    const char *src = ds.val.as.str->data;
    const char *o = dold.val.as.str->data;
    size_t olen = dold.val.as.str->len;
    const char *nw = dnew.val.as.str->data;
    size_t nlen = dnew.val.as.str->len;
    if (olen == 0) return w_ok(ds.val);
    size_t cap = ds.val.as.str->len + 32, len = 0;
    char *buf = (char *)w_xmalloc(cap);
    const char *cur = src;
    for (;;) {
        const char *hit = strstr(cur, o);
        size_t chunk = hit ? (size_t)(hit - cur) : strlen(cur);
        while (len + chunk + nlen + 1 > cap) { cap *= 2; buf = (char *)w_xrealloc(buf, cap); }
        if (chunk > 0) { memcpy(buf + len, cur, chunk); len += chunk; }
        if (!hit) break;
        if (nlen > 0) { memcpy(buf + len, nw, nlen); len += nlen; }
        cur = hit + olen;
    }
    buf[len] = '\0';
    WVal r = w_str_new(buf, len);
    free(buf);
    return w_ok(r);
}

WRes w_str_trim(WVal s) {
    WRes ds = w_deref(s);
    if (!ds.ok) return ds;
    if (ds.val.tag != W_STR) return w_fail("strTrim expects String");
    const char *p = ds.val.as.str->data;
    size_t a = 0, b = ds.val.as.str->len;
    while (a < b && isspace((unsigned char)p[a])) a++;
    while (b > a && isspace((unsigned char)p[b - 1])) b--;
    return w_ok(w_str_new(p + a, b - a));
}

WRes w_str_char_code(WVal s) {
    WRes ds = w_deref(s);
    if (!ds.ok) return ds;
    if (ds.val.tag != W_STR || ds.val.as.str->len == 0) return w_fail("charCode expects non-empty String");
    return w_ok(w_int((unsigned char)ds.val.as.str->data[0]));
}

WRes w_str_from_char_code(WVal n) {
    WRes dn = w_deref(n);
    if (!dn.ok) return dn;
    if (dn.val.tag != W_INT || dn.val.as.i < 0 || dn.val.as.i > 0x10FFFF) {
        return w_fail("fromCharCode out of Unicode range");
    }
    uint32_t cp = (uint32_t)dn.val.as.i;
    char buf[4];
    size_t len = 0;
    if (cp <= 0x7F) {
        buf[0] = (char)cp;
        len = 1;
    } else if (cp <= 0x7FF) {
        buf[0] = (char)(0xC0 | (cp >> 6));
        buf[1] = (char)(0x80 | (cp & 0x3F));
        len = 2;
    } else if (cp <= 0xFFFF) {
        buf[0] = (char)(0xE0 | (cp >> 12));
        buf[1] = (char)(0x80 | ((cp >> 6) & 0x3F));
        buf[2] = (char)(0x80 | (cp & 0x3F));
        len = 3;
    } else {
        buf[0] = (char)(0xF0 | (cp >> 18));
        buf[1] = (char)(0x80 | ((cp >> 12) & 0x3F));
        buf[2] = (char)(0x80 | ((cp >> 6) & 0x3F));
        buf[3] = (char)(0x80 | (cp & 0x3F));
        len = 4;
    }
    return w_ok(w_str_new(buf, len));
}

WRes w_to_string(WVal v) {
    WRes dv = w_deref(v);
    if (!dv.ok) return dv;
    v = dv.val;
    char buf[128];
    switch (v.tag) {
        case W_STR: return w_ok(v);
        case W_INT: snprintf(buf, sizeof(buf), "%lld", (long long)v.as.i); return w_ok(w_str_cstr(buf));
        case W_FLOAT: snprintf(buf, sizeof(buf), "%g", v.as.f); return w_ok(w_str_cstr(buf));
        case W_BOOL: return w_ok(w_str_cstr(v.as.b ? "true" : "false"));
        case W_ATOM: return w_ok(w_str_cstr(v.as.atom));
        case W_UNIT: return w_ok(w_str_cstr("()"));
        case W_BIGFLOAT: {
            char *s = w_bf_format_cstr(v.as.bf, 24);
            WVal out = w_str_cstr(s);
            free(s);
            return w_ok(out);
        }
        default: return w_ok(w_str_cstr("<val>"));
    }
}

WRes w_parse_nat(WVal s) {
    WRes ds = w_deref(s);
    if (!ds.ok) return ds;
    if (ds.val.tag != W_STR || ds.val.as.str->len == 0) return w_fail("parseNat failed");
    const char *p = ds.val.as.str->data;
    for (size_t i = 0; i < ds.val.as.str->len; i++) {
        if (!isdigit((unsigned char)p[i])) return w_fail("parseNat failed");
    }
    return w_ok(w_int(strtoll(p, NULL, 10)));
}

WRes w_parse_int(WVal s) {
    WRes ds = w_deref(s);
    if (!ds.ok) return ds;
    if (ds.val.tag != W_STR || ds.val.as.str->len == 0) return w_fail("parseInt failed");
    char *end = NULL;
    long long v = strtoll(ds.val.as.str->data, &end, 10);
    if (end == ds.val.as.str->data) return w_fail("parseInt failed");
    while (*end && isspace((unsigned char)*end)) end++;
    if (*end != '\0') return w_fail("parseInt failed");
    return w_ok(w_int((int64_t)v));
}

static WRes w_regex_impl(WVal pat, WVal txt, WVal pos, bool full_pair) {
    WRes dp = w_deref(pat), dt = w_deref(txt), di = w_deref(pos);
    if (!dp.ok) return dp;
    if (!dt.ok) return dt;
    if (!di.ok) return di;
    if (dp.val.tag != W_STR || dt.val.tag != W_STR || di.val.tag != W_INT) return w_fail("regexMatch type error");
    int64_t off = di.val.as.i;
    if (off < 0 || (size_t)off > dt.val.as.str->len) return w_fail("regexMatch pos out of bounds");
    /* Convert Python `(?P<token>...)` to POSIX ERE `(...)` and anchor with `^` */
    const char *raw = dp.val.as.str->data;
    size_t rlen = dp.val.as.str->len;
    char *ere = (char *)w_xmalloc(rlen + 4);
    size_t ei = 0;
    ere[ei++] = '^';
    int tok_group = -1;
    int cur_group = 0;
    for (size_t i = 0; i < rlen; i++) {
        if (raw[i] == '\\' && i + 1 < rlen) {
            ere[ei++] = raw[i++];
            ere[ei++] = raw[i];
            continue;
        }
        if (raw[i] == '(') {
            cur_group++;
            if (strncmp(raw + i, "(?P<token>", 10) == 0) {
                tok_group = cur_group;
                ere[ei++] = '(';
                i += 9;
                continue;
            }
        }
        ere[ei++] = raw[i];
    }
    ere[ei] = '\0';
    regex_t re;
    if (regcomp(&re, ere, REG_EXTENDED) != 0) {
        free(ere);
        return w_fail("invalid regex pattern");
    }
    free(ere);
    regmatch_t pm[16];
    int rc = regexec(&re, dt.val.as.str->data + off, 16, pm, 0);
    regfree(&re);
    if (rc != 0 || pm[0].rm_so != 0) return w_fail("regex did not match");
    const char *base = dt.val.as.str->data + off;
    WVal full_v = w_str_new(base, (size_t)(pm[0].rm_eo - pm[0].rm_so));
    WVal tok_v = full_v;
    if (tok_group > 0 && tok_group < 16 && pm[tok_group].rm_so >= 0) {
        tok_v = w_str_new(base + pm[tok_group].rm_so, (size_t)(pm[tok_group].rm_eo - pm[tok_group].rm_so));
    }
    return full_pair ? w_ok(w_pair(full_v, tok_v)) : w_ok(tok_v);
}

WRes w_regex_match_at(WVal pat, WVal txt, WVal pos) { return w_regex_impl(pat, txt, pos, false); }
WRes w_regex_match_full(WVal pat, WVal txt, WVal pos) { return w_regex_impl(pat, txt, pos, true); }

/* -------------------------------------------------------------------------
 * Phase 0 Stdlib: Lists
 * ------------------------------------------------------------------------- */

WRes w_list_append(WVal xs, WVal item) {
    WRes dx = w_deref(xs), di = w_deref(item);
    if (!dx.ok) return dx;
    if (!di.ok) return di;
    if (dx.val.tag != W_LIST) return w_fail("listAppend expects List");
    WList *ol = dx.val.as.list;
    WListBuf *b = ol->buf;
    /* Persistent O(1) amortized append when `ol` sits at the live frontier of `b`! */
    if (b && ol->offset + ol->len == b->used) {
        if (b->used >= b->cap) {
            b->cap = b->cap ? b->cap * 2 : 16;
            b->items = (WVal *)w_xrealloc(b->items, b->cap * sizeof(WVal));
        }
        b->items[b->used++] = di.val;
        w_rc_inc(di.val);
        WList *nl = (WList *)w_slab_alloc_obj(sizeof(WList), W_OBJ_LIST, false);
        nl->offset = ol->offset;
        nl->len = ol->len + 1;
        nl->buf = b;
        w_slab_ptr_inc(b);
        nl->has_ref = ol->has_ref || w_val_has_ref(di.val);
        WVal res;
        res.tag = W_LIST;
        res.as.list = nl;
        return w_ok(res);
    }
    size_t n = ol->len;
    WVal *buf = (WVal *)w_xmalloc((n + 1) * sizeof(WVal));
    if (n > 0) memcpy(buf, b->items + ol->offset, n * sizeof(WVal));
    buf[n] = di.val;
    WVal r = w_list_new(n + 1, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_append_uniq(WVal xs, WVal item) {
    WRes dx = w_deref(xs), di = w_deref(item);
    if (!dx.ok) return dx;
    if (!di.ok) return di;
    if (dx.val.tag != W_LIST) return w_fail("listAppend expects List");
    if (g_tx_depth == 0 && w_val_is_unique(dx.val)) {
        WList *ol = dx.val.as.list;
        WListBuf *b = ol->buf;
        if (b && w_obj_is_unique(b) && ol->offset + ol->len == b->used) {
            if (b->used >= b->cap) {
                b->cap = b->cap ? b->cap * 2 : 16;
                b->items = (WVal *)w_xrealloc(b->items, b->cap * sizeof(WVal));
            }
            b->items[b->used++] = di.val;
            w_rc_inc(di.val);
            ol->len++;
            ol->has_ref = ol->has_ref || w_val_has_ref(di.val);
            w_tl_heap()->stats.inplace_reuses++;
            return w_ok(dx.val);
        }
    }
    return w_list_append(dx.val, di.val);
}

WRes w_list_concat(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_LIST || db.val.tag != W_LIST) return w_fail("listConcat expects Lists");
    size_t na = da.val.as.list->len, nb = db.val.as.list->len;
    WVal *buf = (na + nb) ? (WVal *)w_xmalloc((na + nb) * sizeof(WVal)) : NULL;
    if (na > 0) memcpy(buf, da.val.as.list->buf->items + da.val.as.list->offset, na * sizeof(WVal));
    if (nb > 0) memcpy(buf + na, db.val.as.list->buf->items + db.val.as.list->offset, nb * sizeof(WVal));
    WVal r = w_list_new(na + nb, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_reverse(WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST) return w_fail("listReverse expects List");
    size_t n = dx.val.as.list->len;
    WVal *buf = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) buf[i] = w_list_get_unchecked(dx.val.as.list, n - 1 - i);
    WVal r = w_list_new(n, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_slice(WVal xs, WVal a, WVal b) {
    WRes dx = w_deref(xs), da = w_deref(a), db = w_deref(b);
    if (!dx.ok) return dx;
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (dx.val.tag != W_LIST || da.val.tag != W_INT || db.val.tag != W_INT) return w_fail("listSlice type error");
    int64_t n = (int64_t)dx.val.as.list->len, i = da.val.as.i, j = db.val.as.i;
    if (i < 0) i += n;
    if (j < 0) j += n;
    if (i < 0) i = 0;
    if (j > n) j = n;
    if (j <= i) return w_ok(w_list_empty());
    WList *sl = (WList *)w_slab_alloc_obj(sizeof(WList), W_OBJ_LIST, false);
    sl->offset = dx.val.as.list->offset + (size_t)i;
    sl->len = (size_t)(j - i);
    sl->buf = dx.val.as.list->buf;
    w_slab_ptr_inc(sl->buf);
    sl->has_ref = dx.val.as.list->has_ref;
    WVal rv;
    rv.tag = W_LIST;
    rv.as.list = sl;
    return w_ok(rv);
}

WRes w_list_zip(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_LIST || db.val.tag != W_LIST) return w_fail("listZip expects Lists");
    size_t n = da.val.as.list->len < db.val.as.list->len ? da.val.as.list->len : db.val.as.list->len;
    WVal *buf = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) buf[i] = w_pair(w_list_get_unchecked(da.val.as.list, i), w_list_get_unchecked(db.val.as.list, i));
    WVal r = w_list_new(n, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_contains(WVal xs, WVal item) {
    WRes dx = w_deref(xs), di = w_deref(item);
    if (!dx.ok) return dx;
    if (!di.ok) return di;
    if (dx.val.tag != W_LIST) return w_fail("listContains expects List");
    for (size_t i = 0; i < dx.val.as.list->len; i++) {
        if (w_eq(w_list_get_unchecked(dx.val.as.list, i), di.val)) return w_ok(w_bool(true));
    }
    return w_ok(w_bool(false));
}

WRes w_list_set_at(WVal xs, WVal idx, WVal val) {
    WRes dx = w_deref(xs), di = w_deref(idx), dv = w_deref(val);
    if (!dx.ok) return dx;
    if (!di.ok) return di;
    if (!dv.ok) return dv;
    if (dx.val.tag != W_LIST || di.val.tag != W_INT) return w_fail("listSetAt type error");
    WList *l = dx.val.as.list;
    int64_t i = di.val.as.i;
    if (i < 0 || (size_t)i >= l->len) return w_fail("listSetAt index out of bounds");
    size_t n = l->len;
    WVal *buf = (WVal *)w_xmalloc(n * sizeof(WVal));
    memcpy(buf, l->buf->items + l->offset, n * sizeof(WVal));
    buf[i] = dv.val;
    WVal r = w_list_new(n, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_set_at_uniq(WVal xs, WVal idx, WVal val) {
    WRes dx = w_deref(xs), di = w_deref(idx), dv = w_deref(val);
    if (!dx.ok) return dx;
    if (!di.ok) return di;
    if (!dv.ok) return dv;
    if (dx.val.tag != W_LIST || di.val.tag != W_INT) return w_fail("listSetAt type error");
    WList *l = dx.val.as.list;
    int64_t i = di.val.as.i;
    if (i < 0 || (size_t)i >= l->len) return w_fail("listSetAt index out of bounds");
    if (g_tx_depth == 0 && w_val_is_unique(dx.val) && l->buf && w_obj_is_unique(l->buf)) {
        WVal old_v = l->buf->items[l->offset + (size_t)i];
        l->buf->items[l->offset + (size_t)i] = dv.val;
        w_rc_inc(dv.val);
        w_rc_dec(old_v);
        if (w_val_has_ref(dv.val)) l->has_ref = true;
        w_tl_heap()->stats.inplace_reuses++;
        return w_ok(dx.val);
    }
    return w_list_set_at(dx.val, di.val, dv.val);
}

static int w_cmp_int_pair(const void *pa, const void *pb) {
    const WVal *a = (const WVal *)pa;
    const WVal *b = (const WVal *)pb;
    int64_t ka = (a->tag == W_TUPLE && a->as.tup->len >= 1 && a->as.tup->items[0].tag == W_INT) ? a->as.tup->items[0].as.i : 0;
    int64_t kb = (b->tag == W_TUPLE && b->as.tup->len >= 1 && b->as.tup->items[0].tag == W_INT) ? b->as.tup->items[0].as.i : 0;
    return (ka < kb) ? -1 : ((ka > kb) ? 1 : 0);
}

WRes w_sort_int_pairs(WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST) return w_fail("sortIntPairs expects List");
    WList *l = dx.val.as.list;
    size_t n = l->len;
    if (n <= 1) return w_ok(dx.val);
    WVal *buf = (WVal *)w_xmalloc(n * sizeof(WVal));
    memcpy(buf, l->buf->items + l->offset, n * sizeof(WVal));
    qsort(buf, n, sizeof(WVal), w_cmp_int_pair);
    WVal r = w_list_new(n, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_at(WVal xs, WVal idx) {
    WRes dx = w_deref(xs), di = w_deref(idx);
    if (!dx.ok) return dx;
    if (!di.ok) return di;
    if (dx.val.tag == W_F64ARR) return w_f64_get(dx.val, di.val);
    if (dx.val.tag != W_LIST || di.val.tag != W_INT) return w_fail("list.at type error");
    int64_t i = di.val.as.i;
    if (i < 0 || (size_t)i >= dx.val.as.list->len) return w_fail("list.at index out of bounds");
    return w_ok(w_list_get_unchecked(dx.val.as.list, (size_t)i));
}

WRes w_list_length(WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag == W_F64ARR) return w_ok(w_int((int64_t)dx.val.as.f64arr->len));
    if (dx.val.tag != W_LIST) return w_fail("list.length expects List");
    return w_ok(w_int((int64_t)dx.val.as.list->len));
}

WRes w_list_range(WVal n) {
    WRes dn = w_deref(n);
    if (!dn.ok) return dn;
    if (dn.val.tag != W_INT || dn.val.as.i < 0) return w_fail("listRange expects non-negative Nat");
    size_t len = (size_t)dn.val.as.i;
    WVal *buf = len ? (WVal *)w_xmalloc(len * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < len; i++) buf[i] = w_int((int64_t)i);
    WVal r = w_list_new(len, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_map(WVal fn, WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST) return w_fail("listMap expects List");
    size_t n = dx.val.as.list->len;
    WVal *buf = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) {
        WRes r = w_call(fn, w_list_get_unchecked(dx.val.as.list, i));
        if (!r.ok) { free(buf); return r; }
        buf[i] = r.val;
    }
    WVal r = w_list_new(n, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_filter(WVal fn, WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST) return w_fail("listFilter expects List");
    size_t n = dx.val.as.list->len, len = 0;
    WVal *buf = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) {
        WVal el = w_list_get_unchecked(dx.val.as.list, i);
        WRes r = w_call(fn, el);
        if (!r.ok) { free(buf); return r; }
        if (r.val.tag != W_BOOL) { free(buf); return w_fail("listFilter predicate must return Bool"); }
        if (r.val.as.b) buf[len++] = el;
    }
    WVal r = w_list_new(len, buf);
    free(buf);
    return w_ok(r);
}

WRes w_list_sum(WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST) return w_fail("listSum expects List");
    if (dx.val.as.list->len == 0) return w_ok(w_int(0));
    WVal acc = w_list_get_unchecked(dx.val.as.list, 0);
    for (size_t i = 1; i < dx.val.as.list->len; i++) {
        WRes r = w_add(acc, w_list_get_unchecked(dx.val.as.list, i));
        if (!r.ok) return r;
        acc = r.val;
    }
    return w_ok(acc);
}

WRes w_list_all_true(WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST) return w_fail("listAllTrue expects List");
    for (size_t i = 0; i < dx.val.as.list->len; i++) {
        WVal el = w_list_get_unchecked(dx.val.as.list, i);
        if (el.tag != W_BOOL) return w_fail("listAllTrue element not Bool");
        if (!el.as.b) return w_ok(w_bool(false));
    }
    return w_ok(w_bool(true));
}

/* -------------------------------------------------------------------------
 * Phase 0 Stdlib: Persistent 32-way HAMT for Map & FinSet (Class 1 Rigid Spec Opt)
 * ------------------------------------------------------------------------- */

struct WHamtNode {
    bool is_leaf;
    uint32_t bitmap;        /* internal node child presence mask (5 bits/level) */
    uint64_t leaf_hash;     /* leaf bucket hash */
    size_t count;           /* number of entries (leaf) or children (internal) */
    union {
        WMapEntry *entries;
        WHamtNode **children;
    } u;
};

static inline uint32_t w_popcount32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555U);
    x = (x & 0x33333333U) + ((x >> 2) & 0x33333333U);
    return (((x + (x >> 4)) & 0x0F0F0F0FU) * 0x01010101U) >> 24;
}

static uint64_t w_splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static uint64_t w_val_hash(WVal v) {
    switch (v.tag) {
        case W_UNIT: return 0x1111ULL;
        case W_BOOL: return v.as.b ? 0x2223ULL : 0x2222ULL;
        case W_INT:  return w_splitmix64((uint64_t)v.as.i);
        case W_FLOAT: {
            uint64_t bits = 0;
            memcpy(&bits, &v.as.f, sizeof(bits));
            return w_splitmix64(bits);
        }
        case W_ATOM: return w_fnv1a(v.as.atom, strlen(v.as.atom));
        case W_STR:  return w_str_hash(v.as.str);
        case W_TUPLE: {
            uint64_t h = 0x3333ULL;
            for (size_t i = 0; i < v.as.tup->len; i++) h = w_splitmix64(h ^ w_val_hash(v.as.tup->items[i]));
            return h;
        }
        case W_LIST: {
            uint64_t h = 0x4444ULL;
            for (size_t i = 0; i < v.as.list->len; i++) h = w_splitmix64(h ^ w_val_hash(w_list_get_unchecked(v.as.list, i)));
            return h;
        }
        case W_STRUCT: {
            uint64_t h = 0x5555ULL;
            for (size_t i = 0; i < v.as.st->len; i++) h = w_splitmix64(h ^ w_val_hash(v.as.st->fields[i].val));
            return h;
        }
        case W_VARIANT:
            return w_splitmix64(w_fnv1a(v.as.var->tag, strlen(v.as.var->tag)) ^ w_val_hash(v.as.var->payload));
        case W_REF:
            return w_splitmix64(((uint64_t)v.as.ref.slot_id << 32) | v.as.ref.gen);
        default:
            return 0x9999ULL;
    }
}

static void w_hamt_dec(WHamtNode *node) {
    if (!node || !w_slab_ptr_dec_hit_zero(node)) return;
    if (node->is_leaf) {
        for (size_t i = 0; i < node->count; i++) {
            w_rc_dec(node->u.entries[i].key);
            w_rc_dec(node->u.entries[i].val);
        }
        if (node->u.entries) w_slab_free_raw(node->u.entries);
    } else {
        for (size_t i = 0; i < node->count; i++) w_hamt_dec(node->u.children[i]);
        if (node->u.children) w_slab_free_raw(node->u.children);
    }
    w_slab_recycle(node);
}

static WHamtNode *w_hamt_leaf1(uint64_t hash, WVal k, WVal v) {
    WHamtNode *n = (WHamtNode *)w_slab_alloc_obj(sizeof(WHamtNode), W_OBJ_HAMT, false);
    n->is_leaf = true;
    n->bitmap = 0;
    n->leaf_hash = hash;
    n->count = 1;
    n->u.entries = (WMapEntry *)w_slab_alloc_raw(sizeof(WMapEntry));
    n->u.entries[0].key = k;
    n->u.entries[0].val = v;
    w_rc_inc(k);
    w_rc_inc(v);
    return n;
}

static const WMapEntry *w_hamt_find(const WHamtNode *node, uint64_t hash, WVal k, unsigned shift) {
    while (node != NULL) {
        if (node->is_leaf) {
            if (node->leaf_hash != hash) return NULL;
            for (size_t i = 0; i < node->count; i++) {
                if (w_eq(node->u.entries[i].key, k)) return &node->u.entries[i];
            }
            return NULL;
        }
        uint32_t bit = 1U << ((hash >> shift) & 31U);
        if ((node->bitmap & bit) == 0) return NULL;
        uint32_t idx = w_popcount32(node->bitmap & (bit - 1U));
        node = node->u.children[idx];
        shift += 5;
    }
    return NULL;
}

static WHamtNode *w_hamt_put(WHamtNode *node, uint64_t hash, WVal k, WVal v, unsigned shift, bool *added) {
    if (node == NULL) {
        *added = true;
        return w_hamt_leaf1(hash, k, v);
    }
    if (node->is_leaf) {
        if (node->leaf_hash == hash) {
            for (size_t i = 0; i < node->count; i++) {
                if (w_eq(node->u.entries[i].key, k)) {
                    *added = false;
                    WHamtNode *nn = (WHamtNode *)w_slab_alloc_obj(sizeof(WHamtNode), W_OBJ_HAMT, false);
                    *nn = *node;
                    nn->u.entries = (WMapEntry *)w_slab_alloc_raw(node->count * sizeof(WMapEntry));
                    memcpy(nn->u.entries, node->u.entries, node->count * sizeof(WMapEntry));
                    nn->u.entries[i].val = v;
                    for (size_t j = 0; j < node->count; j++) {
                        w_rc_inc(nn->u.entries[j].key);
                        w_rc_inc(nn->u.entries[j].val);
                    }
                    return nn;
                }
            }
            *added = true;
            WHamtNode *nn = (WHamtNode *)w_slab_alloc_obj(sizeof(WHamtNode), W_OBJ_HAMT, false);
            nn->is_leaf = true;
            nn->bitmap = 0;
            nn->leaf_hash = hash;
            nn->count = node->count + 1;
            nn->u.entries = (WMapEntry *)w_slab_alloc_raw(nn->count * sizeof(WMapEntry));
            memcpy(nn->u.entries, node->u.entries, node->count * sizeof(WMapEntry));
            nn->u.entries[node->count].key = k;
            nn->u.entries[node->count].val = v;
            for (size_t j = 0; j < nn->count; j++) {
                w_rc_inc(nn->u.entries[j].key);
                w_rc_inc(nn->u.entries[j].val);
            }
            return nn;
        }
        /* Split leaf into internal node at current shift */
        uint32_t old_frag = (uint32_t)((node->leaf_hash >> shift) & 31U);
        uint32_t new_frag = (uint32_t)((hash >> shift) & 31U);
        WHamtNode *in = (WHamtNode *)w_slab_alloc_obj(sizeof(WHamtNode), W_OBJ_HAMT, false);
        in->is_leaf = false;
        in->leaf_hash = 0;
        if (old_frag == new_frag) {
            in->bitmap = 1U << old_frag;
            in->count = 1;
            in->u.children = (WHamtNode **)w_slab_alloc_raw(sizeof(WHamtNode *));
            in->u.children[0] = w_hamt_put(node, hash, k, v, shift + 5, added);
        } else {
            *added = true;
            WHamtNode *nl = w_hamt_leaf1(hash, k, v);
            w_slab_ptr_inc(node);
            in->bitmap = (1U << old_frag) | (1U << new_frag);
            in->count = 2;
            in->u.children = (WHamtNode **)w_slab_alloc_raw(2 * sizeof(WHamtNode *));
            if (old_frag < new_frag) {
                in->u.children[0] = node;
                in->u.children[1] = nl;
            } else {
                in->u.children[0] = nl;
                in->u.children[1] = node;
            }
        }
        return in;
    }
    uint32_t bit = 1U << ((hash >> shift) & 31U);
    uint32_t idx = w_popcount32(node->bitmap & (bit - 1U));
    WHamtNode *nn = (WHamtNode *)w_slab_alloc_obj(sizeof(WHamtNode), W_OBJ_HAMT, false);
    nn->is_leaf = false;
    nn->leaf_hash = 0;
    if (node->bitmap & bit) {
        WHamtNode *new_child = w_hamt_put(node->u.children[idx], hash, k, v, shift + 5, added);
        nn->bitmap = node->bitmap;
        nn->count = node->count;
        nn->u.children = (WHamtNode **)w_slab_alloc_raw(node->count * sizeof(WHamtNode *));
        memcpy(nn->u.children, node->u.children, node->count * sizeof(WHamtNode *));
        for (size_t j = 0; j < node->count; j++) {
            if (j != idx) w_slab_ptr_inc(nn->u.children[j]);
        }
        nn->u.children[idx] = new_child;
    } else {
        *added = true;
        nn->bitmap = node->bitmap | bit;
        nn->count = node->count + 1;
        nn->u.children = (WHamtNode **)w_slab_alloc_raw(nn->count * sizeof(WHamtNode *));
        if (idx > 0) memcpy(nn->u.children, node->u.children, idx * sizeof(WHamtNode *));
        nn->u.children[idx] = w_hamt_leaf1(hash, k, v);
        if (idx < node->count) memcpy(nn->u.children + idx + 1, node->u.children + idx, (node->count - idx) * sizeof(WHamtNode *));
        for (size_t j = 0; j < nn->count; j++) {
            if (j != idx) w_slab_ptr_inc(nn->u.children[j]);
        }
    }
    return nn;
}

static WHamtNode *w_hamt_remove(WHamtNode *node, uint64_t hash, WVal k, unsigned shift, bool *removed) {
    if (node == NULL) return NULL;
    if (node->is_leaf) {
        if (node->leaf_hash != hash) return node;
        for (size_t i = 0; i < node->count; i++) {
            if (w_eq(node->u.entries[i].key, k)) {
                *removed = true;
                if (node->count == 1) return NULL;
                WHamtNode *nn = (WHamtNode *)w_slab_alloc_obj(sizeof(WHamtNode), W_OBJ_HAMT, false);
                nn->is_leaf = true;
                nn->bitmap = 0;
                nn->leaf_hash = hash;
                nn->count = node->count - 1;
                nn->u.entries = (WMapEntry *)w_slab_alloc_raw(nn->count * sizeof(WMapEntry));
                size_t dst = 0;
                for (size_t j = 0; j < node->count; j++) {
                    if (j != i) {
                        nn->u.entries[dst] = node->u.entries[j];
                        w_rc_inc(nn->u.entries[dst].key);
                        w_rc_inc(nn->u.entries[dst].val);
                        dst++;
                    }
                }
                return nn;
            }
        }
        return node;
    }
    uint32_t bit = 1U << ((hash >> shift) & 31U);
    if ((node->bitmap & bit) == 0) return node;
    uint32_t idx = w_popcount32(node->bitmap & (bit - 1U));
    WHamtNode *new_child = w_hamt_remove(node->u.children[idx], hash, k, shift + 5, removed);
    if (!*removed) return node;
    if (new_child == NULL) {
        if (node->count == 1) return NULL;
        if (node->count == 2) {
            WHamtNode *other = node->u.children[1 - idx];
            if (other->is_leaf) {
                w_slab_ptr_inc(other);
                return other;
            }
        }
        WHamtNode *nn = (WHamtNode *)w_slab_alloc_obj(sizeof(WHamtNode), W_OBJ_HAMT, false);
        nn->is_leaf = false;
        nn->leaf_hash = 0;
        nn->bitmap = node->bitmap & ~bit;
        nn->count = node->count - 1;
        nn->u.children = (WHamtNode **)w_slab_alloc_raw(nn->count * sizeof(WHamtNode *));
        if (idx > 0) memcpy(nn->u.children, node->u.children, idx * sizeof(WHamtNode *));
        if (idx + 1 < node->count) memcpy(nn->u.children + idx, node->u.children + idx + 1, (node->count - idx - 1) * sizeof(WHamtNode *));
        for (size_t j = 0; j < nn->count; j++) w_slab_ptr_inc(nn->u.children[j]);
        return nn;
    }
    WHamtNode *nn = (WHamtNode *)w_slab_alloc_obj(sizeof(WHamtNode), W_OBJ_HAMT, false);
    nn->is_leaf = false;
    nn->leaf_hash = 0;
    nn->bitmap = node->bitmap;
    nn->count = node->count;
    nn->u.children = (WHamtNode **)w_slab_alloc_raw(node->count * sizeof(WHamtNode *));
    memcpy(nn->u.children, node->u.children, node->count * sizeof(WHamtNode *));
    for (size_t j = 0; j < node->count; j++) {
        if (j != idx) w_slab_ptr_inc(nn->u.children[j]);
    }
    nn->u.children[idx] = new_child;
    return nn;
}

static WHamtNode *w_hamt_put_uniq(WHamtNode *node, uint64_t hash, WVal k, WVal v, unsigned shift, bool *added) {
    if (node == NULL) {
        *added = true;
        return w_hamt_leaf1(hash, k, v);
    }
    if (!w_obj_is_unique(node)) {
        return w_hamt_put(node, hash, k, v, shift, added);
    }
    if (node->is_leaf) {
        if (node->leaf_hash == hash) {
            for (size_t i = 0; i < node->count; i++) {
                if (w_eq(node->u.entries[i].key, k)) {
                    *added = false;
                    WVal old_v = node->u.entries[i].val;
                    node->u.entries[i].val = v;
                    w_rc_inc(v);
                    w_rc_dec(old_v);
                    w_tl_heap()->stats.inplace_reuses++;
                    return node;
                }
            }
            *added = true;
            size_t nc = node->count + 1;
            WMapEntry *ne = (WMapEntry *)w_slab_alloc_raw(nc * sizeof(WMapEntry));
            memcpy(ne, node->u.entries, node->count * sizeof(WMapEntry));
            ne[node->count].key = k;
            ne[node->count].val = v;
            w_rc_inc(k);
            w_rc_inc(v);
            w_slab_free_raw(node->u.entries);
            node->u.entries = ne;
            node->count = nc;
            w_tl_heap()->stats.inplace_reuses++;
            return node;
        }
        return w_hamt_put(node, hash, k, v, shift, added);
    }
    uint32_t bit = 1U << ((hash >> shift) & 31U);
    uint32_t idx = w_popcount32(node->bitmap & (bit - 1U));
    if (node->bitmap & bit) {
        WHamtNode *old_c = node->u.children[idx];
        WHamtNode *new_c = w_hamt_put_uniq(old_c, hash, k, v, shift + 5, added);
        if (new_c != old_c) {
            node->u.children[idx] = new_c;
            w_hamt_dec(old_c);
        }
        w_tl_heap()->stats.inplace_reuses++;
        return node;
    }
    *added = true;
    size_t nc = node->count + 1;
    WHamtNode **narr = (WHamtNode **)w_slab_alloc_raw(nc * sizeof(WHamtNode *));
    if (idx > 0) memcpy(narr, node->u.children, idx * sizeof(WHamtNode *));
    narr[idx] = w_hamt_leaf1(hash, k, v);
    if (idx < node->count) memcpy(narr + idx + 1, node->u.children + idx, (node->count - idx) * sizeof(WHamtNode *));
    w_slab_free_raw(node->u.children);
    node->bitmap |= bit;
    node->count = nc;
    node->u.children = narr;
    w_tl_heap()->stats.inplace_reuses++;
    return node;
}

static WHamtNode *w_hamt_remove_uniq(WHamtNode *node, uint64_t hash, WVal k, unsigned shift, bool *removed) {
    if (node == NULL) return NULL;
    if (!w_obj_is_unique(node)) {
        return w_hamt_remove(node, hash, k, shift, removed);
    }
    if (node->is_leaf) {
        if (node->leaf_hash != hash) return node;
        for (size_t i = 0; i < node->count; i++) {
            if (w_eq(node->u.entries[i].key, k)) {
                *removed = true;
                if (node->count == 1) return NULL;
                w_rc_dec(node->u.entries[i].key);
                w_rc_dec(node->u.entries[i].val);
                size_t nc = node->count - 1;
                WMapEntry *ne = (WMapEntry *)w_slab_alloc_raw(nc * sizeof(WMapEntry));
                size_t dst = 0;
                for (size_t j = 0; j < node->count; j++) {
                    if (j != i) ne[dst++] = node->u.entries[j];
                }
                w_slab_free_raw(node->u.entries);
                node->u.entries = ne;
                node->count = nc;
                w_tl_heap()->stats.inplace_reuses++;
                return node;
            }
        }
        return node;
    }
    uint32_t bit = 1U << ((hash >> shift) & 31U);
    if ((node->bitmap & bit) == 0) return node;
    uint32_t idx = w_popcount32(node->bitmap & (bit - 1U));
    WHamtNode *old_c = node->u.children[idx];
    WHamtNode *new_c = w_hamt_remove_uniq(old_c, hash, k, shift + 5, removed);
    if (!*removed) return node;
    if (new_c == NULL) {
        if (node->count == 1) return NULL;
        if (node->count == 2) {
            WHamtNode *other = node->u.children[1 - idx];
            if (other->is_leaf) {
                w_slab_ptr_inc(other);
                return other;
            }
        }
        w_hamt_dec(old_c);
        size_t nc = node->count - 1;
        WHamtNode **narr = (WHamtNode **)w_slab_alloc_raw(nc * sizeof(WHamtNode *));
        if (idx > 0) memcpy(narr, node->u.children, idx * sizeof(WHamtNode *));
        if (idx + 1 < node->count) memcpy(narr + idx, node->u.children + idx + 1, (node->count - idx - 1) * sizeof(WHamtNode *));
        w_slab_free_raw(node->u.children);
        node->bitmap &= ~bit;
        node->count = nc;
        node->u.children = narr;
        w_tl_heap()->stats.inplace_reuses++;
        return node;
    }
    if (new_c != old_c) {
        node->u.children[idx] = new_c;
        w_hamt_dec(old_c);
    }
    w_tl_heap()->stats.inplace_reuses++;
    return node;
}

static void w_hamt_collect(const WHamtNode *node, WVal *out, size_t *pos, int mode) {
    /* mode: 0=keys, 1=vals, 2=pairs */
    if (!node) return;
    if (node->is_leaf) {
        for (size_t i = 0; i < node->count; i++) {
            if (mode == 0) out[(*pos)++] = node->u.entries[i].key;
            else if (mode == 1) out[(*pos)++] = node->u.entries[i].val;
            else out[(*pos)++] = w_pair(node->u.entries[i].key, node->u.entries[i].val);
        }
        return;
    }
    for (size_t i = 0; i < node->count; i++) w_hamt_collect(node->u.children[i], out, pos, mode);
}

static bool w_hamt_eq_map(const WHamtNode *a, WVal b_map) {
    if (!a) return true;
    if (a->is_leaf) {
        for (size_t i = 0; i < a->count; i++) {
            const WMapEntry *be = w_hamt_find(b_map.as.map->root, a->leaf_hash, a->u.entries[i].key, 0);
            if (!be || !w_eq(a->u.entries[i].val, be->val)) return false;
        }
        return true;
    }
    for (size_t i = 0; i < a->count; i++) {
        if (!w_hamt_eq_map(a->u.children[i], b_map)) return false;
    }
    return true;
}

static bool w_hamt_eq_set(const WHamtNode *a, WVal b_set) {
    if (!a) return true;
    if (a->is_leaf) {
        for (size_t i = 0; i < a->count; i++) {
            if (!w_hamt_find(b_set.as.finset->root, a->leaf_hash, a->u.entries[i].key, 0)) return false;
        }
        return true;
    }
    for (size_t i = 0; i < a->count; i++) {
        if (!w_hamt_eq_set(a->u.children[i], b_set)) return false;
    }
    return true;
}

static void w_hamt_fprint(FILE *fp, const WHamtNode *node, bool is_map, bool *first) {
    if (!node) return;
    if (node->is_leaf) {
        for (size_t i = 0; i < node->count; i++) {
            if (!*first) fputs(", ", fp);
            *first = false;
            w_fprint_val(fp, node->u.entries[i].key);
            if (is_map) {
                fputs(" -> ", fp);
                w_fprint_val(fp, node->u.entries[i].val);
            }
        }
        return;
    }
    for (size_t i = 0; i < node->count; i++) w_hamt_fprint(fp, node->u.children[i], is_map, first);
}

typedef struct { WObjHdr hdr; WMap val; } WPinnedMap;
typedef struct { WObjHdr hdr; WFinSet val; } WPinnedFinSet;
static WPinnedMap g_empty_map = {
    { ((uint64_t)W_RC_IMMORTAL) | ((uint64_t)W_HDR_PINNED << W_HDR_FLAGS_SHIFT) | ((uint64_t)W_SLAB_CLASS_LARGE << W_HDR_CLASS_SHIFT) | ((uint64_t)W_OBJ_MAP << W_HDR_KIND_SHIFT) },
    { 0, NULL }
};
static WPinnedFinSet g_empty_finset = {
    { ((uint64_t)W_RC_IMMORTAL) | ((uint64_t)W_HDR_PINNED << W_HDR_FLAGS_SHIFT) | ((uint64_t)W_SLAB_CLASS_LARGE << W_HDR_CLASS_SHIFT) | ((uint64_t)W_OBJ_FINSET << W_HDR_KIND_SHIFT) },
    { 0, NULL }
};

WVal w_map_empty(void) {
    WVal v;
    v.tag = W_MAP;
    v.as.map = &g_empty_map.val;
    return v;
}

WRes w_method_has(WVal obj, WVal k) {
    WRes do_ = w_deref(obj);
    if (!do_.ok) return do_;
    if (do_.val.tag == W_MAP) return w_map_has(do_.val, k);
    if (do_.val.tag == W_FINSET) return w_finset_has(do_.val, k);
    return w_fail(".has expects Map or FinSet");
}

WRes w_method_remove_uniq(WVal obj, WVal k) {
    WRes do_ = w_deref(obj);
    if (!do_.ok) return do_;
    if (do_.val.tag == W_MAP) return w_map_remove_uniq(do_.val, k);
    if (do_.val.tag == W_FINSET) return w_finset_remove_uniq(do_.val, k);
    return w_fail(".remove expects Map or FinSet");
}

WRes w_map_put(WVal m, WVal k, WVal v) {
    WRes dm = w_deref(m), dk = w_deref(k), dv = w_deref(v);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (!dv.ok) return dv;
    if (dm.val.tag != W_MAP) return w_fail("map.put on non-Map");
    bool added = false;
    uint64_t h = w_val_hash(dk.val);
    WHamtNode *nr = w_hamt_put(dm.val.as.map->root, h, dk.val, dv.val, 0, &added);
    WMap *nm = (WMap *)w_slab_alloc_obj(sizeof(WMap), W_OBJ_MAP, false);
    nm->len = dm.val.as.map->len + (added ? 1 : 0);
    nm->root = nr;
    WVal res;
    res.tag = W_MAP;
    res.as.map = nm;
    return w_ok(res);
}

WRes w_map_put_uniq(WVal m, WVal k, WVal v) {
    WRes dm = w_deref(m), dk = w_deref(k), dv = w_deref(v);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (!dv.ok) return dv;
    if (dm.val.tag != W_MAP) return w_fail("map.put on non-Map");
    if (g_tx_depth == 0 && w_val_is_unique(dm.val)) {
        bool added = false;
        uint64_t h = w_val_hash(dk.val);
        WHamtNode *old_r = dm.val.as.map->root;
        WHamtNode *nr = w_hamt_put_uniq(old_r, h, dk.val, dv.val, 0, &added);
        if (nr != old_r && old_r) w_hamt_dec(old_r);
        dm.val.as.map->root = nr;
        if (added) dm.val.as.map->len++;
        w_tl_heap()->stats.inplace_reuses++;
        return w_ok(dm.val);
    }
    return w_map_put(dm.val, dk.val, dv.val);
}

WRes w_map_get(WVal m, WVal k) {
    WRes dm = w_deref(m), dk = w_deref(k);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (dm.val.tag != W_MAP) return w_fail("map.get on non-Map");
    const WMapEntry *e = w_hamt_find(dm.val.as.map->root, w_val_hash(dk.val), dk.val, 0);
    if (e) return w_ok(e->val);
    return w_fail("map key not found");
}

WRes w_map_get_or(WVal m, WVal k, WVal def) {
    WRes dm = w_deref(m), dk = w_deref(k), dd = w_deref(def);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (!dd.ok) return dd;
    if (dm.val.tag != W_MAP) return w_fail("map.getOr on non-Map");
    const WMapEntry *e = w_hamt_find(dm.val.as.map->root, w_val_hash(dk.val), dk.val, 0);
    if (e) return w_ok(e->val);
    return w_ok(dd.val);
}

WRes w_map_has(WVal m, WVal k) {
    WRes dm = w_deref(m), dk = w_deref(k);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (dm.val.tag != W_MAP) return w_fail("map.has on non-Map");
    const WMapEntry *e = w_hamt_find(dm.val.as.map->root, w_val_hash(dk.val), dk.val, 0);
    return w_ok(w_bool(e != NULL));
}

WRes w_map_remove(WVal m, WVal k) {
    WRes dm = w_deref(m), dk = w_deref(k);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (dm.val.tag != W_MAP) return w_fail("map.remove on non-Map");
    bool removed = false;
    WHamtNode *nr = w_hamt_remove(dm.val.as.map->root, w_val_hash(dk.val), dk.val, 0, &removed);
    if (!removed) return w_ok(dm.val);
    if (nr == NULL) return w_ok(w_map_empty());
    WMap *nm = (WMap *)w_slab_alloc_obj(sizeof(WMap), W_OBJ_MAP, false);
    nm->len = dm.val.as.map->len - 1;
    nm->root = nr;
    WVal res;
    res.tag = W_MAP;
    res.as.map = nm;
    return w_ok(res);
}

WRes w_map_remove_uniq(WVal m, WVal k) {
    WRes dm = w_deref(m), dk = w_deref(k);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (dm.val.tag != W_MAP) return w_fail("map.remove on non-Map");
    if (g_tx_depth == 0 && w_val_is_unique(dm.val)) {
        bool removed = false;
        WHamtNode *old_r = dm.val.as.map->root;
        WHamtNode *nr = w_hamt_remove_uniq(old_r, w_val_hash(dk.val), dk.val, 0, &removed);
        if (!removed) return w_ok(dm.val);
        if (nr != old_r && old_r) w_hamt_dec(old_r);
        if (nr == NULL) {
            dm.val.as.map->root = NULL;
            dm.val.as.map->len = 0;
            w_tl_heap()->stats.inplace_reuses++;
            return w_ok(dm.val);
        }
        dm.val.as.map->root = nr;
        dm.val.as.map->len--;
        w_tl_heap()->stats.inplace_reuses++;
        return w_ok(dm.val);
    }
    return w_map_remove(dm.val, dk.val);
}

WRes w_map_size(WVal m) {
    WRes dm = w_deref(m);
    if (!dm.ok) return dm;
    if (dm.val.tag != W_MAP) return w_fail("map.size on non-Map");
    return w_ok(w_int((int64_t)dm.val.as.map->len));
}

WRes w_map_keys(WVal m) {
    WRes dm = w_deref(m);
    if (!dm.ok) return dm;
    if (dm.val.tag != W_MAP) return w_fail("map.keys on non-Map");
    size_t n = dm.val.as.map->len, pos = 0;
    WVal *ks = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    w_hamt_collect(dm.val.as.map->root, ks, &pos, 0);
    WVal r = w_list_new(pos, ks);
    free(ks);
    return w_ok(r);
}

WRes w_map_values(WVal m) {
    WRes dm = w_deref(m);
    if (!dm.ok) return dm;
    if (dm.val.tag != W_MAP) return w_fail("map.values on non-Map");
    size_t n = dm.val.as.map->len, pos = 0;
    WVal *vs = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    w_hamt_collect(dm.val.as.map->root, vs, &pos, 1);
    WVal r = w_list_new(pos, vs);
    free(vs);
    return w_ok(r);
}

WRes w_map_entries(WVal m) {
    WRes dm = w_deref(m);
    if (!dm.ok) return dm;
    if (dm.val.tag != W_MAP) return w_fail("map.entries on non-Map");
    size_t n = dm.val.as.map->len, pos = 0;
    WVal *ps = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    w_hamt_collect(dm.val.as.map->root, ps, &pos, 2);
    WVal r = w_list_new(pos, ps);
    free(ps);
    return w_ok(r);
}

WRes w_map_from_list(WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST) return w_fail("mapFromList expects List");
    WVal m = w_map_empty();
    for (size_t i = 0; i < dx.val.as.list->len; i++) {
        WVal it = w_list_get_unchecked(dx.val.as.list, i);
        if (it.tag != W_TUPLE || it.as.tup->len != 2) return w_fail("mapFromList element must be 2-tuple");
        WRes r = w_map_put(m, it.as.tup->items[0], it.as.tup->items[1]);
        if (!r.ok) return r;
        m = r.val;
    }
    return w_ok(m);
}

WVal w_finset_empty(void) {
    WVal v;
    v.tag = W_FINSET;
    v.as.finset = &g_empty_finset.val;
    return v;
}

WRes w_finset_has(WVal s, WVal x) {
    WRes ds = w_deref(s), dx = w_deref(x);
    if (!ds.ok) return ds;
    if (!dx.ok) return dx;
    if (ds.val.tag != W_FINSET) return w_fail("finset.has on non-FinSet");
    const WMapEntry *e = w_hamt_find(ds.val.as.finset->root, w_val_hash(dx.val), dx.val, 0);
    return w_ok(w_bool(e != NULL));
}

WRes w_finset_add(WVal s, WVal x) {
    WRes ds = w_deref(s), dx = w_deref(x);
    if (!ds.ok) return ds;
    if (!dx.ok) return dx;
    if (ds.val.tag != W_FINSET) return w_fail("finset.add on non-FinSet");
    uint64_t h = w_val_hash(dx.val);
    if (w_hamt_find(ds.val.as.finset->root, h, dx.val, 0) != NULL) return w_ok(ds.val);
    bool added = false;
    WHamtNode *nr = w_hamt_put(ds.val.as.finset->root, h, dx.val, w_unit(), 0, &added);
    WFinSet *ns = (WFinSet *)w_slab_alloc_obj(sizeof(WFinSet), W_OBJ_FINSET, false);
    ns->len = ds.val.as.finset->len + (added ? 1 : 0);
    ns->root = nr;
    WVal v;
    v.tag = W_FINSET;
    v.as.finset = ns;
    return w_ok(v);
}

WRes w_finset_add_uniq(WVal s, WVal x) {
    WRes ds = w_deref(s), dx = w_deref(x);
    if (!ds.ok) return ds;
    if (!dx.ok) return dx;
    if (ds.val.tag != W_FINSET) return w_fail("finset.add on non-FinSet");
    if (g_tx_depth == 0 && w_val_is_unique(ds.val)) {
        uint64_t h = w_val_hash(dx.val);
        if (w_hamt_find(ds.val.as.finset->root, h, dx.val, 0) != NULL) return w_ok(ds.val);
        bool added = false;
        WHamtNode *old_r = ds.val.as.finset->root;
        WHamtNode *nr = w_hamt_put_uniq(old_r, h, dx.val, w_unit(), 0, &added);
        if (nr != old_r && old_r) w_hamt_dec(old_r);
        ds.val.as.finset->root = nr;
        if (added) ds.val.as.finset->len++;
        w_tl_heap()->stats.inplace_reuses++;
        return w_ok(ds.val);
    }
    return w_finset_add(ds.val, dx.val);
}

WRes w_finset_remove(WVal s, WVal x) {
    WRes ds = w_deref(s), dx = w_deref(x);
    if (!ds.ok) return ds;
    if (!dx.ok) return dx;
    if (ds.val.tag != W_FINSET) return w_fail("finset.remove on non-FinSet");
    bool removed = false;
    WHamtNode *nr = w_hamt_remove(ds.val.as.finset->root, w_val_hash(dx.val), dx.val, 0, &removed);
    if (!removed) return w_ok(ds.val);
    if (nr == NULL) return w_ok(w_finset_empty());
    WFinSet *ns = (WFinSet *)w_slab_alloc_obj(sizeof(WFinSet), W_OBJ_FINSET, false);
    ns->len = ds.val.as.finset->len - 1;
    ns->root = nr;
    WVal v;
    v.tag = W_FINSET;
    v.as.finset = ns;
    return w_ok(v);
}

WRes w_finset_remove_uniq(WVal s, WVal x) {
    WRes ds = w_deref(s), dx = w_deref(x);
    if (!ds.ok) return ds;
    if (!dx.ok) return dx;
    if (ds.val.tag != W_FINSET) return w_fail("finset.remove on non-FinSet");
    if (g_tx_depth == 0 && w_val_is_unique(ds.val)) {
        bool removed = false;
        WHamtNode *old_r = ds.val.as.finset->root;
        WHamtNode *nr = w_hamt_remove_uniq(old_r, w_val_hash(dx.val), dx.val, 0, &removed);
        if (!removed) return w_ok(ds.val);
        if (nr != old_r && old_r) w_hamt_dec(old_r);
        if (nr == NULL) {
            ds.val.as.finset->root = NULL;
            ds.val.as.finset->len = 0;
            w_tl_heap()->stats.inplace_reuses++;
            return w_ok(ds.val);
        }
        ds.val.as.finset->root = nr;
        ds.val.as.finset->len--;
        w_tl_heap()->stats.inplace_reuses++;
        return w_ok(ds.val);
    }
    return w_finset_remove(ds.val, dx.val);
}

WRes w_finset_size(WVal s) {
    WRes ds = w_deref(s);
    if (!ds.ok) return ds;
    if (ds.val.tag != W_FINSET) return w_fail("finset.size on non-FinSet");
    return w_ok(w_int((int64_t)ds.val.as.finset->len));
}

WRes w_finset_to_list(WVal s) {
    WRes ds = w_deref(s);
    if (!ds.ok) return ds;
    if (ds.val.tag != W_FINSET) return w_fail("finset.toList on non-FinSet");
    size_t n = ds.val.as.finset->len, pos = 0;
    WVal *xs = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    w_hamt_collect(ds.val.as.finset->root, xs, &pos, 0);
    WVal r = w_list_new(pos, xs);
    free(xs);
    return w_ok(r);
}

WRes w_finset_from_list(WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST) return w_fail("finSetFromList expects List");
    WVal s = w_finset_empty();
    for (size_t i = 0; i < dx.val.as.list->len; i++) {
        s = w_finset_add(s, w_list_get_unchecked(dx.val.as.list, i)).val;
    }
    return w_ok(s);
}

WRes w_finset_union(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_FINSET || db.val.tag != W_FINSET) return w_fail("finset.union expects FinSets");
    WVal bl = w_finset_to_list(db.val).val;
    WVal s = da.val;
    for (size_t i = 0; i < bl.as.list->len; i++) {
        s = w_finset_add(s, w_list_get_unchecked(bl.as.list, i)).val;
    }
    return w_ok(s);
}

WRes w_finset_inter(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_FINSET || db.val.tag != W_FINSET) return w_fail("finset.inter expects FinSets");
    WVal al = w_finset_to_list(da.val).val;
    WVal s = w_finset_empty();
    for (size_t i = 0; i < al.as.list->len; i++) {
        WVal item = w_list_get_unchecked(al.as.list, i);
        if (w_finset_has(db.val, item).val.as.b) s = w_finset_add(s, item).val;
    }
    return w_ok(s);
}

WRes w_finset_diff(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_FINSET || db.val.tag != W_FINSET) return w_fail("finset.diff expects FinSets");
    WVal al = w_finset_to_list(da.val).val;
    WVal s = w_finset_empty();
    for (size_t i = 0; i < al.as.list->len; i++) {
        WVal item = w_list_get_unchecked(al.as.list, i);
        if (!w_finset_has(db.val, item).val.as.b) s = w_finset_add(s, item).val;
    }
    return w_ok(s);
}

/* -------------------------------------------------------------------------
 * Phase 0 Stdlib: Thin OS / File / Process I/O
 * ------------------------------------------------------------------------- */

WRes w_io_path_dirname(WVal p) {
    WRes dp = w_deref(p);
    if (!dp.ok) return dp;
    if (dp.val.tag != W_STR) return w_fail("pathDirname expects String");
    const char *s = dp.val.as.str->data;
    const char *sl = strrchr(s, '/');
    if (!sl) return w_ok(w_str_new("", 0));
    if (sl == s) return w_ok(w_str_new("/", 1));
    return w_ok(w_str_new(s, (size_t)(sl - s)));
}

WRes w_io_path_join(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_STR || db.val.tag != W_STR) return w_fail("pathJoin expects Strings");
    if (db.val.as.str->len > 0 && db.val.as.str->data[0] == '/') return w_ok(db.val);
    if (da.val.as.str->len == 0) return w_ok(db.val);
    bool has_sl = da.val.as.str->data[da.val.as.str->len - 1] == '/';
    size_t n = da.val.as.str->len + (has_sl ? 0 : 1) + db.val.as.str->len;
    char *buf = (char *)w_xmalloc(n + 1);
    memcpy(buf, da.val.as.str->data, da.val.as.str->len);
    size_t off = da.val.as.str->len;
    if (!has_sl) buf[off++] = '/';
    memcpy(buf + off, db.val.as.str->data, db.val.as.str->len);
    buf[n] = '\0';
    WVal r = w_str_new(buf, n);
    free(buf);
    return w_ok(r);
}

WRes w_io_read_file(WVal p) {
    WRes dp = w_deref(p);
    if (!dp.ok) return dp;
    if (dp.val.tag != W_STR) return w_fail("readFile expects String");
    FILE *fp = fopen(dp.val.as.str->data, "rb");
    if (!fp) return w_fail("readFile: cannot open file");
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return w_fail("readFile: seek failed"); }
    long sz = ftell(fp);
    if (sz < 0) { fclose(fp); return w_fail("readFile: ftell failed"); }
    rewind(fp);
    char *buf = (char *)w_xmalloc((size_t)sz + 1);
    size_t rd = fread(buf, 1, (size_t)sz, fp);
    fclose(fp);
    buf[rd] = '\0';
    WVal r = w_str_new(buf, rd);
    free(buf);
    return w_ok(r);
}

WRes w_io_write_file(WVal p, WVal content) {
    WRes dp = w_deref(p), dc = w_deref(content);
    if (!dp.ok) return dp;
    if (!dc.ok) return dc;
    if (dp.val.tag != W_STR || dc.val.tag != W_STR) return w_fail("writeFile expects Strings");
    FILE *fp = fopen(dp.val.as.str->data, "wb");
    if (!fp) return w_fail("writeFile: cannot open file for writing");
    size_t wr = fwrite(dc.val.as.str->data, 1, dc.val.as.str->len, fp);
    fclose(fp);
    if (wr != dc.val.as.str->len) return w_fail("writeFile: short write");
    return w_ok(w_unit());
}

WRes w_io_file_exists(WVal p) {
    WRes dp = w_deref(p);
    if (!dp.ok) return dp;
    if (dp.val.tag != W_STR) return w_fail("fileExists expects String");
    struct stat st;
    return w_ok(w_bool(stat(dp.val.as.str->data, &st) == 0));
}

WRes w_io_path_abs(WVal p) {
    WRes dp = w_deref(p);
    if (!dp.ok) return dp;
    if (dp.val.tag != W_STR) return w_fail("pathAbs expects String");
    char *rp = realpath(dp.val.as.str->data, NULL);
    if (rp) {
        WVal r = w_str_cstr(rp);
        free(rp);
        return w_ok(r);
    }
    return w_ok(dp.val);
}

WRes w_io_print(WVal v) {
    WRes dv = w_deref(v);
    if (!dv.ok) return dv;
    if (dv.val.tag == W_STR) {
        fputs(dv.val.as.str->data, stdout);
    } else {
        w_fprint_val(stdout, dv.val);
    }
    fputc('\n', stdout);
    fflush(stdout);
    return w_ok(w_unit());
}

WRes w_io_eprint(WVal v) {
    WRes dv = w_deref(v);
    if (!dv.ok) return dv;
    if (dv.val.tag == W_STR) {
        fputs(dv.val.as.str->data, stderr);
    } else {
        w_fprint_val(stderr, dv.val);
    }
    fputc('\n', stderr);
    fflush(stderr);
    return w_ok(w_unit());
}

WRes w_io_cli_args(WVal unit_arg) {
    (void)unit_arg;
    size_t n = g_argc > 1 ? (size_t)(g_argc - 1) : 0;
    WVal *items = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) items[i] = w_str_cstr(g_argv[i + 1]);
    WVal r = w_list_new(n, items);
    free(items);
    return w_ok(r);
}

WRes w_io_run_cmd(WVal argv_list) {
    WRes dx = w_deref(argv_list);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_LIST || dx.val.as.list->len == 0) return w_fail("runCmd expects non-empty List(String)");
    size_t n = dx.val.as.list->len;
    char **argv = (char **)w_xmalloc((n + 1) * sizeof(char *));
    for (size_t i = 0; i < n; i++) {
        WVal el = w_list_get_unchecked(dx.val.as.list, i);
        if (el.tag != W_STR) { free(argv); return w_fail("runCmd arg not String"); }
        argv[i] = el.as.str->data;
    }
    argv[n] = NULL;
    pid_t pid = fork();
    if (pid < 0) { free(argv); return w_fail("runCmd: fork failed"); }
    if (pid == 0) {
        execvp(argv[0], argv);
        _exit(127);
    }
    free(argv);
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) return w_fail("runCmd: waitpid failed");
    int code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    return w_ok(w_int(code));
}

WRes w_io_read_stdin_line(WVal unit_arg) {
    (void)unit_arg;
    size_t cap = 256, len = 0;
    char *buf = (char *)w_xmalloc(cap);
    int c;
    while ((c = fgetc(stdin)) != EOF) {
        if (len + 1 >= cap) {
            cap *= 2;
            buf = (char *)realloc(buf, cap);
            if (!buf) { fprintf(stderr, "wombat OOM\n"); exit(1); }
        }
        buf[len++] = (char)c;
        if (c == '\n') break;
    }
    WVal r = w_str_new(buf, len);
    free(buf);
    return w_ok(r);
}

WRes w_io_read_stdin_bytes(WVal n_val) {
    WRes dn = w_deref(n_val);
    if (!dn.ok) return dn;
    if (dn.val.tag != W_INT || dn.val.as.i < 0) return w_fail("readStdinBytes expects Nat");
    size_t want = (size_t)dn.val.as.i;
    char *buf = (char *)w_xmalloc(want + 1);
    size_t got = 0;
    while (got < want) {
        size_t r = fread(buf + got, 1, want - got, stdin);
        if (r == 0) break;
        got += r;
    }
    WVal res = w_str_new(buf, got);
    free(buf);
    return w_ok(res);
}

WRes w_io_write_stdout(WVal s_val) {
    WRes ds = w_deref(s_val);
    if (!ds.ok) return ds;
    if (ds.val.tag != W_STR) return w_fail("writeStdout expects String");
    if (ds.val.as.str->len > 0) {
        if (fwrite(ds.val.as.str->data, 1, ds.val.as.str->len, stdout) != ds.val.as.str->len) {
            return w_fail("writeStdout: write failed");
        }
    }
    fflush(stdout);
    return w_ok(w_unit());
}

WRes w_io_make_dir(WVal p) {
    WRes dp = w_deref(p);
    if (!dp.ok) return dp;
    if (dp.val.tag != W_STR) return w_fail("makeDir expects String");
    size_t len = dp.val.as.str->len;
    if (len == 0) return w_ok(w_unit());
    char *tmp = (char *)w_xmalloc(len + 1);
    memcpy(tmp, dp.val.as.str->data, len + 1);
    for (size_t i = 1; i < len; i++) {
        if (tmp[i] == '/') {
            tmp[i] = '\0';
            (void)mkdir(tmp, 0755);
            tmp[i] = '/';
        }
    }
    (void)mkdir(tmp, 0755);
    free(tmp);
    return w_ok(w_unit());
}

WRes w_io_remove_file(WVal p) {
    WRes dp = w_deref(p);
    if (!dp.ok) return dp;
    if (dp.val.tag != W_STR) return w_fail("removeFile expects String");
    (void)unlink(dp.val.as.str->data);
    return w_ok(w_unit());
}

WRes w_io_get_pid(WVal unit_arg) {
    (void)unit_arg;
    return w_ok(w_int((int64_t)getpid()));
}

WRes w_io_which(WVal name) {
    WRes dn = w_deref(name);
    if (!dn.ok) return dn;
    if (dn.val.tag != W_STR) return w_fail("whichBin expects String");
    const char *prog = dn.val.as.str->data;
    if (!prog || !prog[0]) return w_ok(w_str_cstr(""));
    if (strchr(prog, '/')) {
        return w_ok(w_str_cstr(access(prog, X_OK) == 0 ? prog : ""));
    }
    const char *path_env = getenv("PATH");
    if (!path_env) return w_ok(w_str_cstr(""));
    const char *p = path_env;
    while (*p) {
        const char *sep = strchr(p, ':');
        size_t dlen = sep ? (size_t)(sep - p) : strlen(p);
        size_t plen = strlen(prog);
        char *cand = (char *)w_xmalloc(dlen + plen + 2);
        if (dlen > 0) {
            memcpy(cand, p, dlen);
            cand[dlen] = '/';
            memcpy(cand + dlen + 1, prog, plen + 1);
        } else {
            memcpy(cand, prog, plen + 1);
        }
        if (access(cand, X_OK) == 0) {
            WVal r = w_str_cstr(cand);
            free(cand);
            return w_ok(r);
        }
        free(cand);
        if (!sep) break;
        p = sep + 1;
    }
    return w_ok(w_str_cstr(""));
}

/* -------------------------------------------------------------------------
 * Pure Math, Bitwise & Introspection Primitives
 * ------------------------------------------------------------------------- */

static bool w_as_double(WVal v, double *out) {
    if (v.tag == W_FLOAT) { *out = v.as.f; return true; }
    if (v.tag == W_INT) { *out = (double)v.as.i; return true; }
    return false;
}

WRes w_math_sqrt(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathSqrt expects number");
    return w_ok(w_float(sqrt(d)));
}

WRes w_math_sin(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathSin expects number");
    return w_ok(w_float(sin(d)));
}

WRes w_math_cos(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathCos expects number");
    return w_ok(w_float(cos(d)));
}

WRes w_math_tan(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathTan expects number");
    return w_ok(w_float(tan(d)));
}

WRes w_math_asin(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathAsin expects number");
    return w_ok(w_float(asin(d)));
}

WRes w_math_acos(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathAcos expects number");
    return w_ok(w_float(acos(d)));
}

WRes w_math_atan(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathAtan expects number");
    return w_ok(w_float(atan(d)));
}

WRes w_math_sinh(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathSinh expects number");
    return w_ok(w_float(sinh(d)));
}

WRes w_math_cosh(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathCosh expects number");
    return w_ok(w_float(cosh(d)));
}

WRes w_math_tanh(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathTanh expects number");
    return w_ok(w_float(tanh(d)));
}

WRes w_math_next_down(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathNextDown expects number");
    return w_ok(w_float(nextafter(d, -HUGE_VAL)));
}

WRes w_math_next_up(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathNextUp expects number");
    return w_ok(w_float(nextafter(d, HUGE_VAL)));
}

WRes w_math_is_nan(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_ok(w_bool(false));
    return w_ok(w_bool(isnan(d) != 0));
}

WRes w_math_is_inf(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_ok(w_bool(false));
    return w_ok(w_bool(isinf(d) != 0));
}

WRes w_math_exp(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathExp expects number");
    return w_ok(w_float(exp(d)));
}

WRes w_math_log(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathLog expects number");
    return w_ok(w_float(log(d)));
}

WRes w_math_abs(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    if (dx.val.tag == W_INT) return w_ok(w_int(dx.val.as.i < 0 ? -dx.val.as.i : dx.val.as.i));
    if (dx.val.tag == W_FLOAT) return w_ok(w_float(fabs(dx.val.as.f)));
    return w_fail("mathAbs expects number");
}

WRes w_math_atan2(WVal y, WVal x) {
    WRes dy = w_deref(y), dx = w_deref(x);
    if (!dy.ok) return dy;
    if (!dx.ok) return dx;
    double fy, fx;
    if (!w_as_double(dy.val, &fy) || !w_as_double(dx.val, &fx)) return w_fail("mathAtan2 expects numbers");
    return w_ok(w_float(atan2(fy, fx)));
}

WRes w_math_pow(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    double fa, fb;
    if (!w_as_double(da.val, &fa) || !w_as_double(db.val, &fb)) return w_fail("mathPow expects numbers");
    return w_ok(w_float(pow(fa, fb)));
}

WRes w_math_floor(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathFloor expects number");
    return w_ok(w_int((int64_t)floor(d)));
}

WRes w_math_round(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("mathRound expects number");
    return w_ok(w_int((int64_t)llround(d)));
}

WRes w_int_to_float(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d; if (!w_as_double(dx.val, &d)) return w_fail("intToFloat expects number");
    return w_ok(w_float(d));
}

WRes w_float_to_int(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    if (dx.val.tag == W_INT) return w_ok(dx.val);
    if (dx.val.tag == W_FLOAT) return w_ok(w_int((int64_t)dx.val.as.f));
    return w_fail("floatToInt expects number");
}

WRes w_float_div(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    double fa, fb;
    if (!w_as_double(da.val, &fa) || !w_as_double(db.val, &fb)) return w_fail("floatDiv expects numbers");
    if (fb == 0.0) return w_fail("division by zero");
    return w_ok(w_float(fa / fb));
}

WRes w_float_format(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    double d;
    if (!w_as_double(dx.val, &d)) return w_fail("floatFormat expects number");
    if (isnan(d)) return w_ok(w_str_cstr("\\mathrm{NaN}"));
    if (isinf(d)) return w_ok(w_str_cstr(d > 0 ? "+\\infty" : "-\\infty"));
    if (fabs(d) < 1e-15) return w_ok(w_str_cstr("0"));
    double r = (double)llround(d);
    if (fabs(d - r) < 1e-12 && fabs(d) < 1e12) {
        char buf[64];
        snprintf(buf, sizeof(buf), "%lld", (long long)llround(d));
        return w_ok(w_str_cstr(buf));
    }
    char buf[64];
    snprintf(buf, sizeof(buf), "%.6g", d);
    return w_ok(w_str_cstr(buf));
}

WRes w_int_mod(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_INT || db.val.tag != W_INT) return w_fail("intMod expects Ints");
    if (db.val.as.i == 0) return w_fail("modulo by zero");
    return w_ok(w_int(da.val.as.i % db.val.as.i));
}

WRes w_bit_and(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_INT || db.val.tag != W_INT) return w_fail("bitAnd expects Ints");
    return w_ok(w_int((int64_t)((uint64_t)da.val.as.i & (uint64_t)db.val.as.i)));
}

WRes w_bit_or(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_INT || db.val.tag != W_INT) return w_fail("bitOr expects Ints");
    return w_ok(w_int((int64_t)((uint64_t)da.val.as.i | (uint64_t)db.val.as.i)));
}

WRes w_bit_xor(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_INT || db.val.tag != W_INT) return w_fail("bitXor expects Ints");
    return w_ok(w_int((int64_t)((uint64_t)da.val.as.i ^ (uint64_t)db.val.as.i)));
}

WRes w_bit_shl(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_INT || db.val.tag != W_INT) return w_fail("bitShl expects Ints");
    uint64_t sh = (uint64_t)db.val.as.i;
    if (sh >= 64) return w_ok(w_int(0));
    return w_ok(w_int((int64_t)((uint64_t)da.val.as.i << sh)));
}

WRes w_bit_shr(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_INT || db.val.tag != W_INT) return w_fail("bitShr expects Ints");
    uint64_t sh = (uint64_t)db.val.as.i;
    if (sh >= 64) return w_ok(w_int(0));
    return w_ok(w_int((int64_t)((uint64_t)da.val.as.i >> sh)));
}

WRes w_bit_popcount(WVal a) {
    WRes da = w_deref(a); if (!da.ok) return da;
    if (da.val.tag != W_INT) return w_fail("bitPopcount expects Int");
    uint64_t x = (uint64_t)da.val.as.i;
    int64_t cnt = 0;
    while (x) { x &= (x - 1); cnt++; }
    return w_ok(w_int(cnt));
}

WRes w_val_tag(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    WVal v = dx.val;
    switch (v.tag) {
        case W_UNIT: return w_ok(w_str_cstr("unit"));
        case W_BOOL: return w_ok(w_str_cstr("bool"));
        case W_INT: return w_ok(w_str_cstr("int"));
        case W_FLOAT: return w_ok(w_str_cstr("float"));
        case W_ATOM: return w_ok(w_str_cstr("atom"));
        case W_STR: return w_ok(w_str_cstr("str"));
        case W_TUPLE: return w_ok(w_str_cstr("tuple"));
        case W_LIST: return w_ok(w_str_cstr("list"));
        case W_MAP: return w_ok(w_str_cstr("map"));
        case W_FINSET: return w_ok(w_str_cstr("finset"));
        case W_CLOSURE: return w_ok(w_str_cstr("closure"));
        case W_STREAM: return w_ok(w_str_cstr("stream"));
        case W_F64ARR: return w_ok(w_str_cstr("f64arr"));
        case W_BIGFLOAT: return w_ok(w_str_cstr("bigfloat"));
        case W_STRUCT: {
            const char *tn = (v.as.st && v.as.st->type_name) ? v.as.st->type_name : "Record";
            size_t len = 7 + strlen(tn);
            char *buf = (char *)w_xmalloc(len + 1);
            memcpy(buf, "struct:", 7);
            memcpy(buf + 7, tn, strlen(tn) + 1);
            WVal r = w_str_new(buf, len);
            free(buf);
            return w_ok(r);
        }
        case W_VARIANT: {
            const char *un = (v.as.var && v.as.var->union_name) ? v.as.var->union_name : "";
            const char *tg = (v.as.var && v.as.var->tag) ? v.as.var->tag : "";
            size_t len = 8 + strlen(un) + strlen(tg);
            char *buf = (char *)w_xmalloc(len + 1);
            snprintf(buf, len + 1, "variant:%s%s", un, tg);
            WVal r = w_str_new(buf, strlen(buf));
            free(buf);
            return w_ok(r);
        }
        case W_TYPE: {
            const char *tn = v.as.type_name ? v.as.type_name : "";
            size_t len = 5 + strlen(tn);
            char *buf = (char *)w_xmalloc(len + 1);
            memcpy(buf, "type:", 5);
            memcpy(buf + 5, tn, strlen(tn) + 1);
            WVal r = w_str_new(buf, len);
            free(buf);
            return w_ok(r);
        }
        default: return w_ok(w_str_cstr("other"));
    }
}

WRes w_tuple_to_list(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    if (dx.val.tag == W_TUPLE) {
        return w_ok(w_list_new(dx.val.as.tup->len, dx.val.as.tup->items));
    }
    if (dx.val.tag == W_UNIT) {
        return w_ok(w_list_empty());
    }
    return w_ok(w_list_new(1, &dx.val));
}

WRes w_struct_fields(WVal x) {
    WRes dx = w_deref(x); if (!dx.ok) return dx;
    if (dx.val.tag != W_STRUCT) return w_ok(w_list_empty());
    size_t n = dx.val.as.st->len;
    WVal *items = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) {
        items[i] = w_pair(w_str_cstr(dx.val.as.st->fields[i].name), dx.val.as.st->fields[i].val);
    }
    WVal r = w_list_new(n, items);
    free(items);
    return w_ok(r);
}

static WRes w_combined_plus_fn(WVal *env, WVal arg) {
    return w_combine_plus(env[0], env[1], arg);
}

WRes w_combine_closures(WVal f, WVal g) {
    WRes df = w_deref(f), dg = w_deref(g);
    if (!df.ok) return df;
    if (!dg.ok) return dg;
    WVal env[2] = { df.val, dg.val };
    return w_ok(w_closure_new(w_combined_plus_fn, 2, env, "combined+"));
}

/* -------------------------------------------------------------------------
 * Display / Formatting
 * ------------------------------------------------------------------------- */

void w_fprint_val(FILE *fp, WVal v) {
    switch (v.tag) {
        case W_UNIT: fputs("()", fp); break;
        case W_BOOL: fputs(v.as.b ? "true" : "false", fp); break;
        case W_INT: fprintf(fp, "%lld", (long long)v.as.i); break;
        case W_FLOAT: fprintf(fp, "%g", v.as.f); break;
        case W_ATOM: fputs(v.as.atom, fp); break;
        case W_STR:
            fputc('"', fp);
            fputs(v.as.str->data, fp);
            fputc('"', fp);
            break;
        case W_TUPLE:
            fputc('(', fp);
            for (size_t i = 0; i < v.as.tup->len; i++) {
                if (i > 0) fputs(", ", fp);
                w_fprint_val(fp, v.as.tup->items[i]);
            }
            fputc(')', fp);
            break;
        case W_LIST:
            fputc('[', fp);
            for (size_t i = 0; i < v.as.list->len; i++) {
                if (i > 0) fputs(", ", fp);
                w_fprint_val(fp, w_list_get_unchecked(v.as.list, i));
            }
            fputc(']', fp);
            break;
        case W_MAP: {
            fputc('{', fp);
            bool first = true;
            w_hamt_fprint(fp, v.as.map->root, true, &first);
            fputc('}', fp);
            break;
        }
        case W_FINSET: {
            fputc('{', fp);
            bool first = true;
            w_hamt_fprint(fp, v.as.finset->root, false, &first);
            fputc('}', fp);
            break;
        }
        case W_STRUCT:
            fprintf(fp, "@<%s:", v.as.st->type_name);
            for (size_t i = 0; i < v.as.st->len; i++) {
                if (i > 0) fputs("; ", fp);
                fprintf(fp, "%s=", v.as.st->fields[i].name);
                w_fprint_val(fp, v.as.st->fields[i].val);
            }
            fputc('>', fp);
            break;
        case W_VARIANT:
            fprintf(fp, "%s%s(", v.as.var->union_name, v.as.var->tag);
            w_fprint_val(fp, v.as.var->payload);
            fputc(')', fp);
            break;
        case W_CLOSURE:
            fprintf(fp, "<proc:%s>", v.as.cl->name ? v.as.cl->name : "closure");
            break;
        case W_REF:
            fprintf(fp, "<ref#%u:gen%u>", v.as.ref.slot_id, v.as.ref.gen);
            break;
        case W_REGION:
            fprintf(fp, "<region#%u>", v.as.region_id);
            break;
        case W_STREAM:
            fputs("<stream>", fp);
            break;
        case W_TYPE:
            fprintf(fp, "<type:%s>", v.as.type_name);
            break;
        case W_F64ARR:
            fputc('[', fp);
            for (size_t i = 0; i < v.as.f64arr->len; i++) {
                if (i > 0) fputs(", ", fp);
                fprintf(fp, "%g", v.as.f64arr->data[i]);
            }
            fputc(']', fp);
            break;
        case W_BIGFLOAT: {
            char *s = w_bf_format_cstr(v.as.bf, 24);
            fputs(s, fp);
            free(s);
            break;
        }
    }
}

/* -------------------------------------------------------------------------
 * Unboxed Contiguous Float64Array, Shewchuk Exact Sum & Dense C99 LinAlg
 * ------------------------------------------------------------------------- */

WVal w_f64arr_alloc(size_t n) {
    WF64Arr *fa = (WF64Arr *)w_slab_alloc_obj(sizeof(WF64Arr), W_OBJ_F64ARR, false);
    fa->len = n;
    fa->data = n ? (double *)w_xmalloc(n * sizeof(double)) : NULL;
    WVal v;
    v.tag = W_F64ARR;
    v.as.f64arr = fa;
    return v;
}

WRes w_f64_new(WVal n_val, WVal fill_val) {
    WRes dn = w_deref(n_val), df = w_deref(fill_val);
    if (!dn.ok) return dn;
    if (!df.ok) return df;
    if (dn.val.tag != W_INT || dn.val.as.i < 0) return w_fail("f64New expects non-negative Int length");
    double fv;
    if (!w_as_double(df.val, &fv)) return w_fail("f64New expects numeric fill");
    size_t n = (size_t)dn.val.as.i;
    WVal out = w_f64arr_alloc(n);
    for (size_t i = 0; i < n; i++) out.as.f64arr->data[i] = fv;
    return w_ok(out);
}

WRes w_f64_from_list(WVal xs) {
    WRes dx = w_deref(xs); if (!dx.ok) return dx;
    if (dx.val.tag == W_F64ARR) return w_ok(dx.val);
    if (dx.val.tag != W_LIST) return w_fail("f64FromList expects List or Float64Array");
    size_t n = dx.val.as.list->len;
    WVal out = w_f64arr_alloc(n);
    for (size_t i = 0; i < n; i++) {
        WVal it = w_list_get_unchecked(dx.val.as.list, i);
        double d;
        if (!w_as_double(it, &d)) { w_rc_dec(out); return w_fail("f64FromList expects numeric elements"); }
        out.as.f64arr->data[i] = d;
    }
    return w_ok(out);
}

WRes w_f64_to_list(WVal arr) {
    WRes da = w_deref(arr); if (!da.ok) return da;
    if (da.val.tag == W_LIST) return w_ok(da.val);
    if (da.val.tag != W_F64ARR) return w_fail("f64ToList expects Float64Array");
    size_t n = da.val.as.f64arr->len;
    WVal *items = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) items[i] = w_float(da.val.as.f64arr->data[i]);
    WVal r = w_list_new(n, items);
    free(items);
    return w_ok(r);
}

WRes w_f64_len(WVal arr) {
    WRes da = w_deref(arr); if (!da.ok) return da;
    if (da.val.tag == W_F64ARR) return w_ok(w_int((int64_t)da.val.as.f64arr->len));
    if (da.val.tag == W_LIST) return w_ok(w_int((int64_t)da.val.as.list->len));
    return w_fail("f64Len expects Float64Array");
}

WRes w_f64_get(WVal arr, WVal idx) {
    WRes da = w_deref(arr), di = w_deref(idx);
    if (!da.ok) return da;
    if (!di.ok) return di;
    if (da.val.tag != W_F64ARR || di.val.tag != W_INT) return w_fail("f64Get type error");
    int64_t k = di.val.as.i;
    if (k < 0 || (size_t)k >= da.val.as.f64arr->len) return w_fail("f64Get index out of bounds");
    return w_ok(w_float(da.val.as.f64arr->data[(size_t)k]));
}

WRes w_f64_set(WVal arr, WVal idx, WVal val) {
    WRes da = w_deref(arr), di = w_deref(idx), dv = w_deref(val);
    if (!da.ok) return da;
    if (!di.ok) return di;
    if (!dv.ok) return dv;
    if (da.val.tag != W_F64ARR || di.val.tag != W_INT) return w_fail("f64Set type error");
    double fv;
    if (!w_as_double(dv.val, &fv)) return w_fail("f64Set expects numeric value");
    int64_t k = di.val.as.i;
    size_t n = da.val.as.f64arr->len;
    if (k < 0 || (size_t)k >= n) return w_fail("f64Set index out of bounds");
    WVal out = w_f64arr_alloc(n);
    if (n) memcpy(out.as.f64arr->data, da.val.as.f64arr->data, n * sizeof(double));
    out.as.f64arr->data[(size_t)k] = fv;
    return w_ok(out);
}

WRes w_f64_set_uniq(WVal arr, WVal idx, WVal val) {
    WRes da = w_deref(arr), di = w_deref(idx), dv = w_deref(val);
    if (!da.ok) return da;
    if (!di.ok) return di;
    if (!dv.ok) return dv;
    if (da.val.tag != W_F64ARR || di.val.tag != W_INT) return w_fail("f64Set type error");
    double fv;
    if (!w_as_double(dv.val, &fv)) return w_fail("f64Set expects numeric value");
    int64_t k = di.val.as.i;
    size_t n = da.val.as.f64arr->len;
    if (k < 0 || (size_t)k >= n) return w_fail("f64Set index out of bounds");
    if (w_val_is_unique(da.val)) {
        da.val.as.f64arr->data[(size_t)k] = fv;
        w_tl_heap()->stats.inplace_reuses++;
        return w_ok(da.val);
    }
    return w_f64_set(da.val, di.val, dv.val);
}

WRes w_f64_slice(WVal arr, WVal a, WVal b) {
    WRes da = w_deref(arr), lo = w_deref(a), hi = w_deref(b);
    if (!da.ok) return da;
    if (!lo.ok) return lo;
    if (!hi.ok) return hi;
    if (da.val.tag != W_F64ARR || lo.val.tag != W_INT || hi.val.tag != W_INT) return w_fail("f64Slice type error");
    size_t n = da.val.as.f64arr->len;
    int64_t s = lo.val.as.i, e = hi.val.as.i;
    if (s < 0) s = 0;
    if (e < s) e = s;
    if ((size_t)s > n) s = (int64_t)n;
    if ((size_t)e > n) e = (int64_t)n;
    size_t len = (size_t)(e - s);
    WVal out = w_f64arr_alloc(len);
    if (len) memcpy(out.as.f64arr->data, da.val.as.f64arr->data + (size_t)s, len * sizeof(double));
    return w_ok(out);
}

WRes w_f64_concat(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_F64ARR || db.val.tag != W_F64ARR) return w_fail("f64Concat expects Float64Arrays");
    size_t na = da.val.as.f64arr->len, nb = db.val.as.f64arr->len;
    WVal out = w_f64arr_alloc(na + nb);
    if (na) memcpy(out.as.f64arr->data, da.val.as.f64arr->data, na * sizeof(double));
    if (nb) memcpy(out.as.f64arr->data + na, db.val.as.f64arr->data, nb * sizeof(double));
    return w_ok(out);
}

/* Exact Shewchuk adaptive floating-point summation (single final rounding) */
static double w_shewchuk_sum_raw(const double *xs, size_t n) {
    size_t cap = 32, np = 0;
    double *partials = (double *)w_xmalloc(cap * sizeof(double));
    for (size_t idx = 0; idx < n; idx++) {
        double x = xs[idx];
        if (!isfinite(x)) {
            double s = x;
            for (size_t k = idx + 1; k < n; k++) s += xs[k];
            for (size_t k = 0; k < np; k++) s += partials[k];
            free(partials);
            return s;
        }
        size_t i = 0;
        for (size_t j = 0; j < np; j++) {
            double y = partials[j];
            if (fabs(x) < fabs(y)) { double tmp = x; x = y; y = tmp; }
            double hi = x + y;
            double lo = y - (hi - x);
            if (lo != 0.0) partials[i++] = lo;
            x = hi;
        }
        if (i >= cap) { cap *= 2; partials = (double *)w_xrealloc(partials, cap * sizeof(double)); }
        if (x != 0.0) partials[i++] = x;
        np = i;
    }
    double hi = 0.0;
    if (np > 0) {
        size_t k = np;
        hi = partials[--k];
        while (k > 0) {
            double x = hi;
            double y = partials[--k];
            hi = x + y;
            double lo = y - (hi - x);
            if (lo != 0.0) {
                if (k > 0 && ((lo < 0.0 && partials[k - 1] < 0.0) || (lo > 0.0 && partials[k - 1] > 0.0))) {
                    double yr = lo * 2.0;
                    double x2 = hi + yr;
                    if (yr == x2 - hi) hi = x2;
                }
                break;
            }
        }
    }
    free(partials);
    return hi;
}

WRes w_f64_sum(WVal xs) {
    WRes dx = w_deref(xs); if (!dx.ok) return dx;
    if (dx.val.tag == W_F64ARR) {
        return w_ok(w_float(w_shewchuk_sum_raw(dx.val.as.f64arr->data, dx.val.as.f64arr->len)));
    }
    if (dx.val.tag == W_LIST) {
        size_t n = dx.val.as.list->len;
        double *buf = n ? (double *)w_xmalloc(n * sizeof(double)) : NULL;
        for (size_t i = 0; i < n; i++) {
            double d;
            if (!w_as_double(w_list_get_unchecked(dx.val.as.list, i), &d)) {
                free(buf);
                return w_fail("f64Sum expects numeric elements");
            }
            buf[i] = d;
        }
        double res = w_shewchuk_sum_raw(buf, n);
        free(buf);
        return w_ok(w_float(res));
    }
    return w_fail("f64Sum expects Float64Array or List");
}

WRes w_f64_add(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_F64ARR || db.val.tag != W_F64ARR) return w_fail("f64Add expects Float64Arrays");
    size_t n = da.val.as.f64arr->len;
    if (db.val.as.f64arr->len != n) return w_fail("f64Add length mismatch");
    WVal out = w_f64arr_alloc(n);
    const double *pa = da.val.as.f64arr->data, *pb = db.val.as.f64arr->data;
    double *po = out.as.f64arr->data;
    for (size_t i = 0; i < n; i++) po[i] = pa[i] + pb[i];
    return w_ok(out);
}

WRes w_f64_sub(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_F64ARR || db.val.tag != W_F64ARR) return w_fail("f64Sub expects Float64Arrays");
    size_t n = da.val.as.f64arr->len;
    if (db.val.as.f64arr->len != n) return w_fail("f64Sub length mismatch");
    WVal out = w_f64arr_alloc(n);
    const double *pa = da.val.as.f64arr->data, *pb = db.val.as.f64arr->data;
    double *po = out.as.f64arr->data;
    for (size_t i = 0; i < n; i++) po[i] = pa[i] - pb[i];
    return w_ok(out);
}

WRes w_f64_scale(WVal a, WVal s) {
    WRes da = w_deref(a), ds = w_deref(s);
    if (!da.ok) return da;
    if (!ds.ok) return ds;
    if (da.val.tag != W_F64ARR) return w_fail("f64Scale expects Float64Array");
    double fv;
    if (!w_as_double(ds.val, &fv)) return w_fail("f64Scale expects numeric scalar");
    size_t n = da.val.as.f64arr->len;
    WVal out = w_f64arr_alloc(n);
    const double *pa = da.val.as.f64arr->data;
    double *po = out.as.f64arr->data;
    for (size_t i = 0; i < n; i++) po[i] = pa[i] * fv;
    return w_ok(out);
}

WRes w_f64_dot(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_F64ARR || db.val.tag != W_F64ARR) return w_fail("f64Dot expects Float64Arrays");
    size_t n = da.val.as.f64arr->len;
    if (db.val.as.f64arr->len != n) return w_fail("f64Dot length mismatch");
    const double *pa = da.val.as.f64arr->data, *pb = db.val.as.f64arr->data;
    double acc = 0.0;
    for (size_t i = 0; i < n; i++) acc += pa[i] * pb[i];
    return w_ok(w_float(acc));
}

WRes w_f64_norm(WVal a) {
    WRes da = w_deref(a); if (!da.ok) return da;
    if (da.val.tag != W_F64ARR) return w_fail("f64Norm expects Float64Array");
    size_t n = da.val.as.f64arr->len;
    const double *pa = da.val.as.f64arr->data;
    double scale = 0.0, ssq = 1.0;
    for (size_t i = 0; i < n; i++) {
        double ax = fabs(pa[i]);
        if (ax != 0.0) {
            if (scale < ax) {
                double r = scale / ax;
                ssq = 1.0 + ssq * r * r;
                scale = ax;
            } else {
                double r = ax / scale;
                ssq += r * r;
            }
        }
    }
    return w_ok(w_float(scale * sqrt(ssq)));
}

WRes w_f64_axpy(WVal alpha, WVal x, WVal y) {
    WRes dal = w_deref(alpha), dx = w_deref(x), dy = w_deref(y);
    if (!dal.ok) return dal;
    if (!dx.ok) return dx;
    if (!dy.ok) return dy;
    double a;
    if (!w_as_double(dal.val, &a)) return w_fail("f64Axpy expects numeric alpha");
    if (dx.val.tag != W_F64ARR || dy.val.tag != W_F64ARR) return w_fail("f64Axpy expects Float64Arrays");
    size_t n = dx.val.as.f64arr->len;
    if (dy.val.as.f64arr->len != n) return w_fail("f64Axpy length mismatch");
    WVal out = w_f64arr_alloc(n);
    const double *px = dx.val.as.f64arr->data, *py = dy.val.as.f64arr->data;
    double *po = out.as.f64arr->data;
    for (size_t i = 0; i < n; i++) po[i] = a * px[i] + py[i];
    return w_ok(out);
}

WRes w_f64_transpose(WVal a, WVal nr_val, WVal nc_val) {
    WRes da = w_deref(a), dr = w_deref(nr_val), dc = w_deref(nc_val);
    if (!da.ok) return da;
    if (!dr.ok) return dr;
    if (!dc.ok) return dc;
    if (da.val.tag != W_F64ARR || dr.val.tag != W_INT || dc.val.tag != W_INT) return w_fail("f64Transpose type error");
    if (dr.val.as.i < 0 || dc.val.as.i < 0) return w_fail("f64Transpose negative dim");
    size_t nr = (size_t)dr.val.as.i, nc = (size_t)dc.val.as.i;
    if (da.val.as.f64arr->len != nr * nc) return w_fail("f64Transpose size mismatch");
    WVal out = w_f64arr_alloc(nr * nc);
    const double *pa = da.val.as.f64arr->data;
    double *po = out.as.f64arr->data;
    for (size_t r = 0; r < nr; r++) {
        for (size_t c = 0; c < nc; c++) {
            po[c * nr + r] = pa[r * nc + c];
        }
    }
    return w_ok(out);
}

WRes w_f64_gemm(WVal arg) {
    WRes r0 = w_tuple_get(arg, 0), r1 = w_tuple_get(arg, 1), r2 = w_tuple_get(arg, 2),
         r3 = w_tuple_get(arg, 3), r4 = w_tuple_get(arg, 4);
    if (!r0.ok) return r0;
    if (!r1.ok) return r1;
    if (!r2.ok) return r2;
    if (!r3.ok) return r3;
    if (!r4.ok) return r4;
    WRes da = w_deref(r0.val), db = w_deref(r1.val), dm = w_deref(r2.val), dk = w_deref(r3.val), dn = w_deref(r4.val);
    if (!da.ok || !db.ok || !dm.ok || !dk.ok || !dn.ok) return w_fail("f64Gemm deref failed");
    if (da.val.tag != W_F64ARR || db.val.tag != W_F64ARR || dm.val.tag != W_INT || dk.val.tag != W_INT || dn.val.tag != W_INT)
        return w_fail("f64Gemm type error");
    if (dm.val.as.i < 0 || dk.val.as.i < 0 || dn.val.as.i < 0) return w_fail("f64Gemm negative dim");
    size_t m = (size_t)dm.val.as.i, k = (size_t)dk.val.as.i, n = (size_t)dn.val.as.i;
    if (da.val.as.f64arr->len != m * k || db.val.as.f64arr->len != k * n) return w_fail("f64Gemm size mismatch");
    WVal out = w_f64arr_alloc(m * n);
    double *C = out.as.f64arr->data;
    const double *A = da.val.as.f64arr->data, *B = db.val.as.f64arr->data;
    if (m > 0 && n > 0) memset(C, 0, m * n * sizeof(double));
    for (size_t i = 0; i < m; i++) {
        double *ci = C + i * n;
        for (size_t t = 0; t < k; t++) {
            double ait = A[i * k + t];
            if (ait == 0.0) continue;
            const double *bt = B + t * n;
            for (size_t j = 0; j < n; j++) ci[j] += ait * bt[j];
        }
    }
    return w_ok(out);
}

WRes w_f64_gemv(WVal arg) {
    WRes r0 = w_tuple_get(arg, 0), r1 = w_tuple_get(arg, 1), r2 = w_tuple_get(arg, 2), r3 = w_tuple_get(arg, 3);
    if (!r0.ok) return r0;
    if (!r1.ok) return r1;
    if (!r2.ok) return r2;
    if (!r3.ok) return r3;
    WRes da = w_deref(r0.val), dx = w_deref(r1.val), dm = w_deref(r2.val), dn = w_deref(r3.val);
    if (!da.ok || !dx.ok || !dm.ok || !dn.ok) return w_fail("f64Gemv deref failed");
    if (da.val.tag != W_F64ARR || dx.val.tag != W_F64ARR || dm.val.tag != W_INT || dn.val.tag != W_INT)
        return w_fail("f64Gemv type error");
    if (dm.val.as.i < 0 || dn.val.as.i < 0) return w_fail("f64Gemv negative dim");
    size_t m = (size_t)dm.val.as.i, n = (size_t)dn.val.as.i;
    if (da.val.as.f64arr->len != m * n || dx.val.as.f64arr->len != n) return w_fail("f64Gemv size mismatch");
    WVal out = w_f64arr_alloc(m);
    const double *A = da.val.as.f64arr->data, *X = dx.val.as.f64arr->data;
    double *Y = out.as.f64arr->data;
    for (size_t i = 0; i < m; i++) {
        double acc = 0.0;
        const double *ai = A + i * n;
        for (size_t j = 0; j < n; j++) acc += ai[j] * X[j];
        Y[i] = acc;
    }
    return w_ok(out);
}

/* Partial-pivoted LU solve for A (n x n) * X (n x m) = B (n x m) */
static bool w_lu_solve_raw(const double *A, const double *B, size_t n, size_t m, double *X) {
    if (n == 0) return true;
    double *lu = (double *)w_xmalloc(n * n * sizeof(double));
    size_t *piv = (size_t *)w_xmalloc(n * sizeof(size_t));
    memcpy(lu, A, n * n * sizeof(double));
    for (size_t i = 0; i < n; i++) piv[i] = i;
    for (size_t c = 0; c < n; c++) {
        size_t pr = c;
        double maxv = fabs(lu[c * n + c]);
        for (size_t r = c + 1; r < n; r++) {
            double v = fabs(lu[r * n + c]);
            if (v > maxv) { maxv = v; pr = r; }
        }
        if (maxv < 1e-14) { free(lu); free(piv); return false; }
        if (pr != c) {
            size_t tp = piv[c]; piv[c] = piv[pr]; piv[pr] = tp;
            for (size_t k = 0; k < n; k++) {
                double t = lu[c * n + k]; lu[c * n + k] = lu[pr * n + k]; lu[pr * n + k] = t;
            }
        }
        double diag = lu[c * n + c];
        for (size_t r = c + 1; r < n; r++) {
            double fac = lu[r * n + c] / diag;
            lu[r * n + c] = fac;
            for (size_t k = c + 1; k < n; k++) lu[r * n + k] -= fac * lu[c * n + k];
        }
    }
    for (size_t col = 0; col < m; col++) {
        for (size_t i = 0; i < n; i++) {
            double s = B[piv[i] * m + col];
            for (size_t j = 0; j < i; j++) s -= lu[i * n + j] * X[j * m + col];
            X[i * m + col] = s;
        }
        for (size_t ii = n; ii > 0; ii--) {
            size_t i = ii - 1;
            double s = X[i * m + col];
            for (size_t j = i + 1; j < n; j++) s -= lu[i * n + j] * X[j * m + col];
            X[i * m + col] = s / lu[i * n + i];
        }
    }
    free(lu);
    free(piv);
    return true;
}

WRes w_f64_lu_solve(WVal arg) {
    WRes r0 = w_tuple_get(arg, 0), r1 = w_tuple_get(arg, 1), r2 = w_tuple_get(arg, 2), r3 = w_tuple_get(arg, 3);
    if (!r0.ok) return r0;
    if (!r1.ok) return r1;
    if (!r2.ok) return r2;
    if (!r3.ok) return r3;
    WRes da = w_deref(r0.val), db = w_deref(r1.val), dn = w_deref(r2.val), dm = w_deref(r3.val);
    if (!da.ok || !db.ok || !dn.ok || !dm.ok) return w_fail("f64LuSolve deref failed");
    if (da.val.tag != W_F64ARR || db.val.tag != W_F64ARR || dn.val.tag != W_INT || dm.val.tag != W_INT)
        return w_fail("f64LuSolve type error");
    if (dn.val.as.i < 0 || dm.val.as.i < 0) return w_fail("f64LuSolve negative dim");
    size_t n = (size_t)dn.val.as.i, m = (size_t)dm.val.as.i;
    if (da.val.as.f64arr->len != n * n || db.val.as.f64arr->len != n * m) return w_fail("f64LuSolve size mismatch");
    WVal sol = w_f64arr_alloc(n * m);
    bool ok = w_lu_solve_raw(da.val.as.f64arr->data, db.val.as.f64arr->data, n, m, sol.as.f64arr->data);
    if (!ok) {
        w_rc_dec(sol);
        return w_ok(w_pair(w_bool(false), w_f64arr_alloc(0)));
    }
    return w_ok(w_pair(w_bool(true), sol));
}

WRes w_f64_det(WVal a, WVal n_val) {
    WRes da = w_deref(a), dn = w_deref(n_val);
    if (!da.ok) return da;
    if (!dn.ok) return dn;
    if (da.val.tag != W_F64ARR || dn.val.tag != W_INT || dn.val.as.i < 0) return w_fail("f64Det type error");
    size_t n = (size_t)dn.val.as.i;
    if (da.val.as.f64arr->len != n * n) return w_fail("f64Det size mismatch");
    if (n == 0) return w_ok(w_float(1.0));
    double *lu = (double *)w_xmalloc(n * n * sizeof(double));
    memcpy(lu, da.val.as.f64arr->data, n * n * sizeof(double));
    double det = 1.0;
    for (size_t c = 0; c < n; c++) {
        size_t pr = c;
        double maxv = fabs(lu[c * n + c]);
        for (size_t r = c + 1; r < n; r++) {
            double v = fabs(lu[r * n + c]);
            if (v > maxv) { maxv = v; pr = r; }
        }
        if (maxv < 1e-14) { free(lu); return w_ok(w_float(0.0)); }
        if (pr != c) {
            det = -det;
            for (size_t k = c; k < n; k++) {
                double t = lu[c * n + k]; lu[c * n + k] = lu[pr * n + k]; lu[pr * n + k] = t;
            }
        }
        double diag = lu[c * n + c];
        det *= diag;
        for (size_t r = c + 1; r < n; r++) {
            double fac = lu[r * n + c] / diag;
            for (size_t k = c + 1; k < n; k++) lu[r * n + k] -= fac * lu[c * n + k];
        }
    }
    free(lu);
    return w_ok(w_float(det));
}

WRes w_f64_inv(WVal a, WVal n_val) {
    WRes da = w_deref(a), dn = w_deref(n_val);
    if (!da.ok) return da;
    if (!dn.ok) return dn;
    if (da.val.tag != W_F64ARR || dn.val.tag != W_INT || dn.val.as.i < 0) return w_fail("f64Inv type error");
    size_t n = (size_t)dn.val.as.i;
    if (da.val.as.f64arr->len != n * n) return w_fail("f64Inv size mismatch");
    double *eye = n ? (double *)calloc(n * n, sizeof(double)) : NULL;
    for (size_t i = 0; i < n; i++) eye[i * n + i] = 1.0;
    WVal sol = w_f64arr_alloc(n * n);
    bool ok = w_lu_solve_raw(da.val.as.f64arr->data, eye, n, n, sol.as.f64arr->data);
    free(eye);
    if (!ok) { w_rc_dec(sol); return w_fail("f64Inv: singular matrix"); }
    return w_ok(sol);
}

WRes w_f64_cholesky(WVal a, WVal n_val) {
    WRes da = w_deref(a), dn = w_deref(n_val);
    if (!da.ok) return da;
    if (!dn.ok) return dn;
    if (da.val.tag != W_F64ARR || dn.val.tag != W_INT || dn.val.as.i < 0) return w_fail("f64Cholesky type error");
    size_t n = (size_t)dn.val.as.i;
    if (da.val.as.f64arr->len != n * n) return w_fail("f64Cholesky size mismatch");
    WVal L = w_f64arr_alloc(n * n);
    double *ld = L.as.f64arr->data;
    const double *ad = da.val.as.f64arr->data;
    if (n > 0) memset(ld, 0, n * n * sizeof(double));
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j <= i; j++) {
            double s = ad[i * n + j];
            for (size_t k = 0; k < j; k++) s -= ld[i * n + k] * ld[j * n + k];
            if (i == j) {
                if (s <= 0.0) {
                    w_rc_dec(L);
                    return w_ok(w_pair(w_bool(false), w_f64arr_alloc(0)));
                }
                ld[i * n + i] = sqrt(s);
            } else {
                ld[i * n + j] = s / ld[j * n + j];
            }
        }
    }
    return w_ok(w_pair(w_bool(true), L));
}

/* Reduced Householder QR: A (m x n) = Q (m x k) * R (k x n), k = min(m, n) */
WRes w_f64_qr(WVal a, WVal m_val, WVal n_val) {
    WRes da = w_deref(a), dm = w_deref(m_val), dn = w_deref(n_val);
    if (!da.ok) return da;
    if (!dm.ok) return dm;
    if (!dn.ok) return dn;
    if (da.val.tag != W_F64ARR || dm.val.tag != W_INT || dn.val.tag != W_INT || dm.val.as.i < 0 || dn.val.as.i < 0)
        return w_fail("f64Qr type error");
    size_t m = (size_t)dm.val.as.i, n = (size_t)dn.val.as.i;
    if (da.val.as.f64arr->len != m * n) return w_fail("f64Qr size mismatch");
    size_t k = m < n ? m : n;
    double *Rfull = (m > 0 && n > 0) ? (double *)w_xmalloc(m * n * sizeof(double)) : NULL;
    if (m > 0 && n > 0) memcpy(Rfull, da.val.as.f64arr->data, m * n * sizeof(double));
    double *Qfull = (m > 0) ? (double *)calloc(m * m, sizeof(double)) : NULL;
    for (size_t i = 0; i < m; i++) Qfull[i * m + i] = 1.0;
    double *v = m ? (double *)w_xmalloc(m * sizeof(double)) : NULL;
    for (size_t j = 0; j < k; j++) {
        double norm2 = 0.0;
        for (size_t i = j; i < m; i++) {
            double x = Rfull[i * n + j];
            v[i] = x;
            norm2 += x * x;
        }
        double normx = sqrt(norm2);
        if (normx < 1e-15) continue;
        double sgn = (v[j] >= 0.0) ? 1.0 : -1.0;
        v[j] += sgn * normx;
        double vtv = 0.0;
        for (size_t i = j; i < m; i++) vtv += v[i] * v[i];
        if (vtv < 1e-30) continue;
        double beta = 2.0 / vtv;
        for (size_t col = j; col < n; col++) {
            double dot = 0.0;
            for (size_t i = j; i < m; i++) dot += v[i] * Rfull[i * n + col];
            double fac = beta * dot;
            for (size_t i = j; i < m; i++) Rfull[i * n + col] -= fac * v[i];
        }
        for (size_t row = 0; row < m; row++) {
            double dot = 0.0;
            for (size_t i = j; i < m; i++) dot += Qfull[row * m + i] * v[i];
            double fac = beta * dot;
            for (size_t i = j; i < m; i++) Qfull[row * m + i] -= fac * v[i];
        }
    }
    WVal Qout = w_f64arr_alloc(m * k);
    WVal Rout = w_f64arr_alloc(k * n);
    for (size_t i = 0; i < m; i++) {
        for (size_t c = 0; c < k; c++) Qout.as.f64arr->data[i * k + c] = Qfull[i * m + c];
    }
    for (size_t i = 0; i < k; i++) {
        for (size_t c = 0; c < n; c++) Rout.as.f64arr->data[i * n + c] = (c < i) ? 0.0 : Rfull[i * n + c];
    }
    free(Rfull); free(Qfull); free(v);
    return w_ok(w_pair(Qout, Rout));
}

/* Cyclic Jacobi symmetric eigendecomposition: A (n x n) = V * diag(w) * V^T */
static void w_jacobi_sym_eig_raw(double *A, double *V, size_t n) {
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) V[i * n + j] = (i == j) ? 1.0 : 0.0;
    }
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i + 1; j < n; j++) {
            double avg = 0.5 * (A[i * n + j] + A[j * n + i]);
            A[i * n + j] = avg;
            A[j * n + i] = avg;
        }
    }
    for (int sweep = 0; sweep < 100; sweep++) {
        double off = 0.0;
        for (size_t p = 0; p < n; p++) {
            for (size_t q = p + 1; q < n; q++) off += A[p * n + q] * A[p * n + q];
        }
        if (sqrt(2.0 * off) < 1e-14) break;
        for (size_t p = 0; p < n; p++) {
            for (size_t q = p + 1; q < n; q++) {
                double apq = A[p * n + q];
                if (fabs(apq) < 1e-16) continue;
                double app = A[p * n + p], aqq = A[q * n + q];
                double tau = (aqq - app) / (2.0 * apq);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                A[p * n + p] = app - t * apq;
                A[q * n + q] = aqq + t * apq;
                A[p * n + q] = 0.0;
                A[q * n + p] = 0.0;
                for (size_t r = 0; r < n; r++) {
                    if (r == p || r == q) continue;
                    double arp = A[r * n + p], arq = A[r * n + q];
                    A[r * n + p] = c * arp - s * arq;
                    A[p * n + r] = A[r * n + p];
                    A[r * n + q] = s * arp + c * arq;
                    A[q * n + r] = A[r * n + q];
                }
                for (size_t r = 0; r < n; r++) {
                    double vrp = V[r * n + p], vrq = V[r * n + q];
                    V[r * n + p] = c * vrp - s * vrq;
                    V[r * n + q] = s * vrp + c * vrq;
                }
            }
        }
    }
}

WRes w_f64_sym_eig(WVal a, WVal n_val) {
    WRes da = w_deref(a), dn = w_deref(n_val);
    if (!da.ok) return da;
    if (!dn.ok) return dn;
    if (da.val.tag != W_F64ARR || dn.val.tag != W_INT || dn.val.as.i < 0) return w_fail("f64SymEig type error");
    size_t n = (size_t)dn.val.as.i;
    if (da.val.as.f64arr->len != n * n) return w_fail("f64SymEig size mismatch");
    double *work = (n > 0) ? (double *)w_xmalloc(n * n * sizeof(double)) : NULL;
    if (n > 0) memcpy(work, da.val.as.f64arr->data, n * n * sizeof(double));
    WVal vecs = w_f64arr_alloc(n * n);
    WVal vals = w_f64arr_alloc(n);
    if (n > 0) {
        w_jacobi_sym_eig_raw(work, vecs.as.f64arr->data, n);
        for (size_t i = 0; i < n; i++) vals.as.f64arr->data[i] = work[i * n + i];
        double *wd = vals.as.f64arr->data;
        double *vd = vecs.as.f64arr->data;
        for (size_t i = 0; i < n; i++) {
            size_t mi = i;
            for (size_t j = i + 1; j < n; j++) {
                if (wd[j] < wd[mi]) mi = j;
            }
            if (mi != i) {
                double tw = wd[i]; wd[i] = wd[mi]; wd[mi] = tw;
                for (size_t r = 0; r < n; r++) {
                    double tv = vd[r * n + i]; vd[r * n + i] = vd[r * n + mi]; vd[r * n + mi] = tv;
                }
            }
        }
    }
    free(work);
    return w_ok(w_pair(vals, vecs));
}

/* One-sided Jacobi SVD for m >= n: A (m x n) = U (m x n) * diag(S) * V^T (n x n) */
static void w_svd_tall_raw(const double *A, size_t m, size_t n, double *U, double *S, double *V) {
    memcpy(U, A, m * n * sizeof(double));
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) V[i * n + j] = (i == j) ? 1.0 : 0.0;
    }
    for (int sweep = 0; sweep < 80; sweep++) {
        int rotated = 0;
        for (size_t p = 0; p < n; p++) {
            for (size_t q = p + 1; q < n; q++) {
                double a = 0.0, b = 0.0, g = 0.0;
                for (size_t i = 0; i < m; i++) {
                    double up = U[i * n + p], uq = U[i * n + q];
                    a += up * up;
                    b += uq * uq;
                    g += up * uq;
                }
                double tol = 1e-14 * sqrt(a * b);
                if (fabs(g) <= tol) continue;
                rotated = 1;
                double zeta = (b - a) / (2.0 * g);
                double t = (zeta >= 0.0) ? (1.0 / (zeta + sqrt(1.0 + zeta * zeta)))
                                         : (-1.0 / (-zeta + sqrt(1.0 + zeta * zeta)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = c * t;
                for (size_t i = 0; i < m; i++) {
                    double up = U[i * n + p], uq = U[i * n + q];
                    U[i * n + p] = c * up - s * uq;
                    U[i * n + q] = s * up + c * uq;
                }
                for (size_t i = 0; i < n; i++) {
                    double vp = V[i * n + p], vq = V[i * n + q];
                    V[i * n + p] = c * vp - s * vq;
                    V[i * n + q] = s * vp + c * vq;
                }
            }
        }
        if (!rotated) break;
    }
    for (size_t j = 0; j < n; j++) {
        double nrm = 0.0;
        for (size_t i = 0; i < m; i++) nrm += U[i * n + j] * U[i * n + j];
        nrm = sqrt(nrm);
        S[j] = nrm;
        if (nrm > 1e-15) {
            for (size_t i = 0; i < m; i++) U[i * n + j] /= nrm;
        }
    }
    for (size_t i = 0; i < n; i++) {
        size_t mi = i;
        for (size_t j = i + 1; j < n; j++) {
            if (S[j] > S[mi]) mi = j;
        }
        if (mi != i) {
            double ts = S[i]; S[i] = S[mi]; S[mi] = ts;
            for (size_t r = 0; r < m; r++) {
                double tu = U[r * n + i]; U[r * n + i] = U[r * n + mi]; U[r * n + mi] = tu;
            }
            for (size_t r = 0; r < n; r++) {
                double tv = V[r * n + i]; V[r * n + i] = V[r * n + mi]; V[r * n + mi] = tv;
            }
        }
    }
}

WRes w_f64_svd(WVal a, WVal m_val, WVal n_val) {
    WRes da = w_deref(a), dm = w_deref(m_val), dn = w_deref(n_val);
    if (!da.ok) return da;
    if (!dm.ok) return dm;
    if (!dn.ok) return dn;
    if (da.val.tag != W_F64ARR || dm.val.tag != W_INT || dn.val.tag != W_INT || dm.val.as.i < 0 || dn.val.as.i < 0)
        return w_fail("f64Svd type error");
    size_t m = (size_t)dm.val.as.i, n = (size_t)dn.val.as.i;
    if (da.val.as.f64arr->len != m * n) return w_fail("f64Svd size mismatch");
    size_t k = m < n ? m : n;
    WVal Uout = w_f64arr_alloc(m * k);
    WVal Sout = w_f64arr_alloc(k);
    WVal Vtout = w_f64arr_alloc(k * n);
    if (k > 0) {
        if (m >= n) {
            double *V = (double *)w_xmalloc(n * n * sizeof(double));
            w_svd_tall_raw(da.val.as.f64arr->data, m, n, Uout.as.f64arr->data, Sout.as.f64arr->data, V);
            for (size_t i = 0; i < n; i++) {
                for (size_t j = 0; j < n; j++) Vtout.as.f64arr->data[i * n + j] = V[j * n + i];
            }
            free(V);
        } else {
            double *At = (double *)w_xmalloc(n * m * sizeof(double));
            const double *Ad = da.val.as.f64arr->data;
            for (size_t i = 0; i < m; i++) {
                for (size_t j = 0; j < n; j++) At[j * m + i] = Ad[i * n + j];
            }
            double *VtRaw = (double *)w_xmalloc(n * m * sizeof(double));
            w_svd_tall_raw(At, n, m, VtRaw, Sout.as.f64arr->data, Uout.as.f64arr->data);
            for (size_t i = 0; i < m; i++) {
                for (size_t j = 0; j < n; j++) Vtout.as.f64arr->data[i * n + j] = VtRaw[j * m + i];
            }
            free(At);
            free(VtRaw);
        }
    }
    WVal items[3] = { Uout, Sout, Vtout };
    return w_ok(w_tuple_new(3, items));
}

/* -------------------------------------------------------------------------
 * Complex Dense C99 Linear Algebra Kernels (paired Float64Array re, im)
 * ------------------------------------------------------------------------- */

WRes w_c64_gemm(WVal arg) {
    WRes da = w_deref(arg);
    if (!da.ok) return da;
    if (da.val.tag != W_TUPLE || da.val.as.tup->len != 7) return w_fail("c64Gemm expects 7-tuple");
    WVal *it = da.val.as.tup->items;
    WRes r0 = w_deref(it[0]), r1 = w_deref(it[1]), r2 = w_deref(it[2]), r3 = w_deref(it[3]);
    WRes r4 = w_deref(it[4]), r5 = w_deref(it[5]), r6 = w_deref(it[6]);
    if (!r0.ok || !r1.ok || !r2.ok || !r3.ok || !r4.ok || !r5.ok || !r6.ok) return w_fail("c64Gemm arg error");
    if (r0.val.tag != W_F64ARR || r1.val.tag != W_F64ARR || r2.val.tag != W_F64ARR || r3.val.tag != W_F64ARR ||
        r4.val.tag != W_INT || r5.val.tag != W_INT || r6.val.tag != W_INT ||
        r4.val.as.i < 0 || r5.val.as.i < 0 || r6.val.as.i < 0)
        return w_fail("c64Gemm type error");
    size_t m = (size_t)r4.val.as.i, k = (size_t)r5.val.as.i, n = (size_t)r6.val.as.i;
    if (r0.val.as.f64arr->len != m * k || r1.val.as.f64arr->len != m * k ||
        r2.val.as.f64arr->len != k * n || r3.val.as.f64arr->len != k * n)
        return w_fail("c64Gemm size mismatch");
    const double *ar = r0.val.as.f64arr->data, *ai = r1.val.as.f64arr->data;
    const double *br = r2.val.as.f64arr->data, *bi = r3.val.as.f64arr->data;
    WVal cr = w_f64arr_alloc(m * n), ci = w_f64arr_alloc(m * n);
    double *crd = cr.as.f64arr->data, *cid = ci.as.f64arr->data;
    for (size_t i = 0; i < m; i++) {
        for (size_t j = 0; j < n; j++) {
            double sr = 0.0, si = 0.0;
            for (size_t p = 0; p < k; p++) {
                double a_r = ar[i * k + p], a_i = ai[i * k + p];
                double b_r = br[p * n + j], b_i = bi[p * n + j];
                sr += a_r * b_r - a_i * b_i;
                si += a_r * b_i + a_i * b_r;
            }
            crd[i * n + j] = sr;
            cid[i * n + j] = si;
        }
    }
    return w_ok(w_pair(cr, ci));
}

/* Native complex Hermitian Jacobi eigensolver: H = V * diag(vals) * V^* */
static void w_c64_herm_jacobi_raw(double *Hr, double *Hi, double *Vr, double *Vi, size_t n) {
    for (size_t i = 0; i < n; i++) {
        Hi[i * n + i] = 0.0;
        for (size_t j = i + 1; j < n; j++) {
            double avg_r = 0.5 * (Hr[i * n + j] + Hr[j * n + i]);
            double avg_i = 0.5 * (Hi[i * n + j] - Hi[j * n + i]);
            Hr[i * n + j] = avg_r; Hi[i * n + j] = avg_i;
            Hr[j * n + i] = avg_r; Hi[j * n + i] = -avg_i;
        }
    }
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            Vr[i * n + j] = (i == j) ? 1.0 : 0.0;
            Vi[i * n + j] = 0.0;
        }
    }
    for (int sweep = 0; sweep < 100; sweep++) {
        double max_off = 0.0;
        for (size_t p = 0; p < n; p++) {
            for (size_t q = p + 1; q < n; q++) {
                double mag = hypot(Hr[p * n + q], Hi[p * n + q]);
                if (mag > max_off) max_off = mag;
            }
        }
        if (max_off < 1e-15) break;
        for (size_t p = 0; p < n; p++) {
            for (size_t q = p + 1; q < n; q++) {
                double hpq_r = Hr[p * n + q], hpq_i = Hi[p * n + q];
                double r = hypot(hpq_r, hpq_i);
                if (r < 1e-16) continue;
                double ur = hpq_r / r, ui = hpq_i / r; /* u = H_pq / |H_pq| */
                double hpp = Hr[p * n + p], hqq = Hr[q * n + q];
                double tau = (hqq - hpp) / (2.0 * r);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                Hr[p * n + p] = hpp - t * r;
                Hr[q * n + q] = hqq + t * r;
                Hi[p * n + p] = 0.0;
                Hi[q * n + q] = 0.0;
                Hr[p * n + q] = 0.0; Hi[p * n + q] = 0.0;
                Hr[q * n + p] = 0.0; Hi[q * n + p] = 0.0;
                for (size_t k = 0; k < n; k++) {
                    if (k == p || k == q) continue;
                    double hkp_r = Hr[k * n + p], hkp_i = Hi[k * n + p];
                    double hkq_r = Hr[k * n + q], hkq_i = Hi[k * n + q];
                    /* H'_kp = c * H_kp - s * conj(u) * H_kq */
                    double np_r = c * hkp_r - s * (ur * hkq_r + ui * hkq_i);
                    double np_i = c * hkp_i - s * (ur * hkq_i - ui * hkq_r);
                    /* H'_kq = s * u * H_kp + c * H_kq */
                    double nq_r = s * (ur * hkp_r - ui * hkp_i) + c * hkq_r;
                    double nq_i = s * (ur * hkp_i + ui * hkp_r) + c * hkq_i;
                    Hr[k * n + p] = np_r; Hi[k * n + p] = np_i;
                    Hr[p * n + k] = np_r; Hi[p * n + k] = -np_i;
                    Hr[k * n + q] = nq_r; Hi[k * n + q] = nq_i;
                    Hr[q * n + k] = nq_r; Hi[q * n + k] = -nq_i;
                }
                for (size_t k = 0; k < n; k++) {
                    double vkp_r = Vr[k * n + p], vkp_i = Vi[k * n + p];
                    double vkq_r = Vr[k * n + q], vkq_i = Vi[k * n + q];
                    double np_r = c * vkp_r - s * (ur * vkq_r + ui * vkq_i);
                    double np_i = c * vkp_i - s * (ur * vkq_i - ui * vkq_r);
                    double nq_r = s * (ur * vkp_r - ui * vkp_i) + c * vkq_r;
                    double nq_i = s * (ur * vkp_i + ui * vkp_r) + c * vkq_i;
                    Vr[k * n + p] = np_r; Vi[k * n + p] = np_i;
                    Vr[k * n + q] = nq_r; Vi[k * n + q] = nq_i;
                }
            }
        }
    }
}

WRes w_c64_herm_eig(WVal arg) {
    WRes da = w_deref(arg);
    if (!da.ok) return da;
    if (da.val.tag != W_TUPLE || da.val.as.tup->len != 3) return w_fail("c64HermEig expects 3-tuple");
    WVal *it = da.val.as.tup->items;
    WRes r0 = w_deref(it[0]), r1 = w_deref(it[1]), r2 = w_deref(it[2]);
    if (!r0.ok || !r1.ok || !r2.ok) return w_fail("c64HermEig arg error");
    if (r0.val.tag != W_F64ARR || r1.val.tag != W_F64ARR || r2.val.tag != W_INT || r2.val.as.i < 0)
        return w_fail("c64HermEig type error");
    size_t n = (size_t)r2.val.as.i;
    if (r0.val.as.f64arr->len != n * n || r1.val.as.f64arr->len != n * n)
        return w_fail("c64HermEig size mismatch");
    double *Hr = n ? (double *)w_xmalloc(n * n * sizeof(double)) : NULL;
    double *Hi = n ? (double *)w_xmalloc(n * n * sizeof(double)) : NULL;
    if (n) {
        memcpy(Hr, r0.val.as.f64arr->data, n * n * sizeof(double));
        memcpy(Hi, r1.val.as.f64arr->data, n * n * sizeof(double));
    }
    WVal vals = w_f64arr_alloc(n);
    WVal vr = w_f64arr_alloc(n * n), vi = w_f64arr_alloc(n * n);
    if (n) {
        double *vrd = vr.as.f64arr->data, *vid = vi.as.f64arr->data;
        double *wd = vals.as.f64arr->data;
        w_c64_herm_jacobi_raw(Hr, Hi, vrd, vid, n);
        for (size_t i = 0; i < n; i++) wd[i] = Hr[i * n + i];
        for (size_t i = 0; i < n; i++) {
            size_t mi = i;
            for (size_t j = i + 1; j < n; j++) {
                if (wd[j] < wd[mi]) mi = j;
            }
            if (mi != i) {
                double tw = wd[i]; wd[i] = wd[mi]; wd[mi] = tw;
                for (size_t k = 0; k < n; k++) {
                    double tr = vrd[k * n + i]; vrd[k * n + i] = vrd[k * n + mi]; vrd[k * n + mi] = tr;
                    double ti = vid[k * n + i]; vid[k * n + i] = vid[k * n + mi]; vid[k * n + mi] = ti;
                }
            }
        }
    }
    free(Hr); free(Hi);
    WVal items[3] = { vals, vr, vi };
    return w_ok(w_tuple_new(3, items));
}

/* Complex one-sided Jacobi SVD for m >= n: A = U * diag(S) * V^* */
static void w_c64_svd_tall_raw(const double *Ar, const double *Ai, size_t m, size_t n,
                               double *Ur, double *Ui, double *S, double *Vr, double *Vi) {
    memcpy(Ur, Ar, m * n * sizeof(double));
    memcpy(Ui, Ai, m * n * sizeof(double));
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            Vr[i * n + j] = (i == j) ? 1.0 : 0.0;
            Vi[i * n + j] = 0.0;
        }
    }
    for (int sweep = 0; sweep < 80; sweep++) {
        int rotated = 0;
        for (size_t p = 0; p < n; p++) {
            for (size_t q = p + 1; q < n; q++) {
                double a = 0.0, b = 0.0, gr = 0.0, gi = 0.0;
                for (size_t i = 0; i < m; i++) {
                    double upr = Ur[i * n + p], upi = Ui[i * n + p];
                    double uqr = Ur[i * n + q], uqi = Ui[i * n + q];
                    a += upr * upr + upi * upi;
                    b += uqr * uqr + uqi * uqi;
                    /* conj(u_ip) * u_iq */
                    gr += upr * uqr + upi * uqi;
                    gi += upr * uqi - upi * uqr;
                }
                double r = hypot(gr, gi);
                double tol = 1e-14 * sqrt(a * b);
                if (r <= tol) continue;
                rotated = 1;
                double ur = gr / r, ui = gi / r;
                double tau = (b - a) / (2.0 * r);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = c * t;
                for (size_t i = 0; i < m; i++) {
                    double upr = Ur[i * n + p], upi = Ui[i * n + p];
                    double uqr = Ur[i * n + q], uqi = Ui[i * n + q];
                    Ur[i * n + p] = c * upr - s * (ur * uqr + ui * uqi);
                    Ui[i * n + p] = c * upi - s * (ur * uqi - ui * uqr);
                    Ur[i * n + q] = s * (ur * upr - ui * upi) + c * uqr;
                    Ui[i * n + q] = s * (ur * upi + ui * upr) + c * uqi;
                }
                for (size_t i = 0; i < n; i++) {
                    double vpr = Vr[i * n + p], vpi = Vi[i * n + p];
                    double vqr = Vr[i * n + q], vqi = Vi[i * n + q];
                    Vr[i * n + p] = c * vpr - s * (ur * vqr + ui * vqi);
                    Vi[i * n + p] = c * vpi - s * (ur * vqi - ui * vqr);
                    Vr[i * n + q] = s * (ur * vpr - ui * vpi) + c * vqr;
                    Vi[i * n + q] = s * (ur * vpi + ui * vpr) + c * vqi;
                }
            }
        }
        if (!rotated) break;
    }
    for (size_t j = 0; j < n; j++) {
        double nrm = 0.0;
        for (size_t i = 0; i < m; i++) {
            double r = Ur[i * n + j], im = Ui[i * n + j];
            nrm += r * r + im * im;
        }
        nrm = sqrt(nrm);
        S[j] = nrm;
        if (nrm > 1e-15) {
            for (size_t i = 0; i < m; i++) {
                Ur[i * n + j] /= nrm;
                Ui[i * n + j] /= nrm;
            }
        }
    }
    for (size_t i = 0; i < n; i++) {
        size_t mi = i;
        for (size_t j = i + 1; j < n; j++) {
            if (S[j] > S[mi]) mi = j;
        }
        if (mi != i) {
            double ts = S[i]; S[i] = S[mi]; S[mi] = ts;
            for (size_t r = 0; r < m; r++) {
                double tr = Ur[r * n + i]; Ur[r * n + i] = Ur[r * n + mi]; Ur[r * n + mi] = tr;
                double ti = Ui[r * n + i]; Ui[r * n + i] = Ui[r * n + mi]; Ui[r * n + mi] = ti;
            }
            for (size_t r = 0; r < n; r++) {
                double tr = Vr[r * n + i]; Vr[r * n + i] = Vr[r * n + mi]; Vr[r * n + mi] = tr;
                double ti = Vi[r * n + i]; Vi[r * n + i] = Vi[r * n + mi]; Vi[r * n + mi] = ti;
            }
        }
    }
}

WRes w_c64_svd(WVal arg) {
    WRes da = w_deref(arg);
    if (!da.ok) return da;
    if (da.val.tag != W_TUPLE || da.val.as.tup->len != 4) return w_fail("c64Svd expects 4-tuple");
    WVal *it = da.val.as.tup->items;
    WRes r0 = w_deref(it[0]), r1 = w_deref(it[1]), r2 = w_deref(it[2]), r3 = w_deref(it[3]);
    if (!r0.ok || !r1.ok || !r2.ok || !r3.ok) return w_fail("c64Svd arg error");
    if (r0.val.tag != W_F64ARR || r1.val.tag != W_F64ARR || r2.val.tag != W_INT || r3.val.tag != W_INT ||
        r2.val.as.i < 0 || r3.val.as.i < 0)
        return w_fail("c64Svd type error");
    size_t m = (size_t)r2.val.as.i, n = (size_t)r3.val.as.i;
    if (r0.val.as.f64arr->len != m * n || r1.val.as.f64arr->len != m * n)
        return w_fail("c64Svd size mismatch");
    size_t k = m < n ? m : n;
    WVal Ur = w_f64arr_alloc(m * k), Ui = w_f64arr_alloc(m * k);
    WVal S = w_f64arr_alloc(k);
    WVal Vhr = w_f64arr_alloc(k * n), Vhi = w_f64arr_alloc(k * n);
    if (k > 0) {
        const double *Ar = r0.val.as.f64arr->data, *Ai = r1.val.as.f64arr->data;
        if (m >= n) {
            double *Vr = (double *)w_xmalloc(n * n * sizeof(double));
            double *Vi = (double *)w_xmalloc(n * n * sizeof(double));
            w_c64_svd_tall_raw(Ar, Ai, m, n, Ur.as.f64arr->data, Ui.as.f64arr->data, S.as.f64arr->data, Vr, Vi);
            for (size_t i = 0; i < n; i++) {
                for (size_t j = 0; j < n; j++) {
                    Vhr.as.f64arr->data[i * n + j] = Vr[j * n + i];
                    Vhi.as.f64arr->data[i * n + j] = -Vi[j * n + i];
                }
            }
            free(Vr); free(Vi);
        } else {
            double *Ahr = (double *)w_xmalloc(n * m * sizeof(double));
            double *Ahi = (double *)w_xmalloc(n * m * sizeof(double));
            for (size_t i = 0; i < m; i++) {
                for (size_t j = 0; j < n; j++) {
                    Ahr[j * m + i] = Ar[i * n + j];
                    Ahi[j * m + i] = -Ai[i * n + j];
                }
            }
            double *Tr = (double *)w_xmalloc(n * m * sizeof(double));
            double *Ti = (double *)w_xmalloc(n * m * sizeof(double));
            w_c64_svd_tall_raw(Ahr, Ahi, n, m, Tr, Ti, S.as.f64arr->data, Ur.as.f64arr->data, Ui.as.f64arr->data);
            for (size_t i = 0; i < m; i++) {
                for (size_t j = 0; j < n; j++) {
                    Vhr.as.f64arr->data[i * n + j] = Tr[j * m + i];
                    Vhi.as.f64arr->data[i * n + j] = -Ti[j * m + i];
                }
            }
            free(Ahr); free(Ahi); free(Tr); free(Ti);
        }
    }
    WVal items[5] = { Ur, Ui, S, Vhr, Vhi };
    return w_ok(w_tuple_new(5, items));
}

/* -------------------------------------------------------------------------
 * Pure-C99 Zero-Dependency Arbitrary-Precision BigFloat (`W_BIGFLOAT`)
 *
 * Normalized binary floating point:
 *   value = sign * (sum_{i=0}^{nlimbs-1} limbs[i] * 2^{32*i}) * 2^{exp - 32*nlimbs}
 * with limbs[nlimbs-1] >= 0x80000000U when sign != 0 (so 2^{exp-1} <= |v| < 2^{exp}).
 * ------------------------------------------------------------------------- */

typedef struct {
    int sign;
    int64_t exp;
    uint32_t prec;
    uint32_t nlimbs;
    uint32_t *limbs;
} WBF;

static inline uint32_t w_bf_clamp_prec(int64_t p) {
    if (p < 64) return 64U;
    if (p > 4096) return 4096U;
    return (uint32_t)p;
}

static inline uint32_t w_clz32(uint32_t x) {
    uint32_t n = 0;
    if ((x & 0xFFFF0000U) == 0U) { n += 16; x <<= 16; }
    if ((x & 0xFF000000U) == 0U) { n += 8;  x <<= 8; }
    if ((x & 0xF0000000U) == 0U) { n += 4;  x <<= 4; }
    if ((x & 0xC0000000U) == 0U) { n += 2;  x <<= 2; }
    if ((x & 0x80000000U) == 0U) { n += 1; }
    return n;
}

static WBF w_bf_zero(uint32_t prec) {
    WBF r;
    r.sign = 0;
    r.exp = 0;
    r.prec = prec;
    r.nlimbs = (prec + 31U) / 32U;
    r.limbs = (uint32_t *)w_xmalloc(r.nlimbs * sizeof(uint32_t));
    memset(r.limbs, 0, r.nlimbs * sizeof(uint32_t));
    return r;
}

static void w_bf_free(WBF *a) {
    if (a->limbs) { free(a->limbs); a->limbs = NULL; }
    a->sign = 0; a->exp = 0; a->nlimbs = 0;
}

static WBF w_bf_clone(const WBF *a) {
    WBF r;
    r.sign = a->sign; r.exp = a->exp; r.prec = a->prec; r.nlimbs = a->nlimbs;
    r.limbs = (uint32_t *)w_xmalloc(r.nlimbs * sizeof(uint32_t));
    memcpy(r.limbs, a->limbs, r.nlimbs * sizeof(uint32_t));
    return r;
}

static WBF w_bf_from_wval_ptr(const WBigFloat *src) {
    WBF r;
    r.sign = src->sign; r.exp = src->exp; r.prec = src->prec; r.nlimbs = src->nlimbs;
    r.limbs = (uint32_t *)w_xmalloc(r.nlimbs * sizeof(uint32_t));
    memcpy(r.limbs, src->limbs, r.nlimbs * sizeof(uint32_t));
    return r;
}

static WVal w_bf_box_move(WBF *src) {
    WBigFloat *bf = (WBigFloat *)w_slab_alloc_obj(sizeof(WBigFloat), W_OBJ_BIGFLOAT, false);
    bf->sign = src->sign;
    bf->exp = src->exp;
    bf->prec = src->prec;
    bf->nlimbs = src->nlimbs;
    bf->limbs = src->limbs;
    src->limbs = NULL;
    WVal v;
    v.tag = W_BIGFLOAT;
    v.as.bf = bf;
    return v;
}

static WBF w_bf_resize(const WBF *a, uint32_t prec) {
    if (a->sign == 0) return w_bf_zero(prec);
    WBF r = w_bf_zero(prec);
    r.sign = a->sign;
    r.exp = a->exp;
    uint32_t n = r.nlimbs, na = a->nlimbs;
    uint32_t copy = n < na ? n : na;
    for (uint32_t k = 0; k < copy; k++) {
        r.limbs[n - 1U - k] = a->limbs[na - 1U - k];
    }
    if (na > n && (a->limbs[na - 1U - n] & 0x80000000U)) {
        uint64_t carry = 1ULL;
        for (uint32_t i = 0; i < n && carry; i++) {
            uint64_t s = (uint64_t)r.limbs[i] + carry;
            r.limbs[i] = (uint32_t)s;
            carry = s >> 32;
        }
        if (carry) {
            for (uint32_t i = 0; i + 1U < n; i++) {
                r.limbs[i] = (r.limbs[i] >> 1) | (r.limbs[i + 1U] << 31);
            }
            r.limbs[n - 1U] = 0x80000000U | (r.limbs[n - 1U] >> 1);
            r.exp += 1;
        }
    }
    return r;
}

static WBF w_bf_make_i64(int64_t v, uint32_t prec) {
    WBF r = w_bf_zero(prec);
    if (v == 0) return r;
    uint64_t u;
    if (v < 0) {
        r.sign = -1;
        u = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        r.sign = 1;
        u = (uint64_t)v;
    }
    uint32_t hi = (uint32_t)(u >> 32), lo = (uint32_t)u;
    uint32_t n = r.nlimbs;
    if (hi != 0U) {
        uint32_t lz = w_clz32(hi);
        r.exp = 64 - (int64_t)lz;
        uint64_t sh = u << lz;
        r.limbs[n - 1U] = (uint32_t)(sh >> 32);
        if (n >= 2U) r.limbs[n - 2U] = (uint32_t)sh;
    } else {
        uint32_t lz = w_clz32(lo);
        r.exp = 32 - (int64_t)lz;
        r.limbs[n - 1U] = lo << lz;
    }
    return r;
}

static WBF w_bf_make_f64(double d, uint32_t prec) {
    WBF r = w_bf_zero(prec);
    if (d == 0.0 || isnan(d) || isinf(d)) return r;
    r.sign = (d < 0.0) ? -1 : 1;
    int e = 0;
    double m = frexp(fabs(d), &e);
    r.exp = (int64_t)e;
    m *= 4294967296.0; /* 2^32 */
    uint32_t top = (uint32_t)m;
    m -= (double)top;
    m *= 4294967296.0;
    uint32_t nxt = (uint32_t)m;
    uint32_t n = r.nlimbs;
    r.limbs[n - 1U] = top;
    if (n >= 2U) r.limbs[n - 2U] = nxt;
    return r;
}

static double w_bf_as_f64(const WBF *a) {
    if (a->sign == 0) return 0.0;
    if (a->exp > 1024) return (a->sign < 0) ? -HUGE_VAL : HUGE_VAL;
    if (a->exp < -1075) return 0.0;
    uint32_t n = a->nlimbs;
    double m = (double)a->limbs[n - 1U] * ldexp(1.0, -32);
    if (n >= 2U) m += (double)a->limbs[n - 2U] * ldexp(1.0, -64);
    if (n >= 3U) m += (double)a->limbs[n - 3U] * ldexp(1.0, -96);
    double v = ldexp(m, (int)a->exp);
    return (a->sign < 0) ? -v : v;
}

static int w_bf_cmp_abs_limbs(int sa, int64_t ea, const uint32_t *la, uint32_t na,
                              int sb, int64_t eb, const uint32_t *lb, uint32_t nb) {
    if (sa == 0 && sb == 0) return 0;
    if (sa == 0) return -1;
    if (sb == 0) return 1;
    if (ea != eb) return (ea < eb) ? -1 : 1;
    uint32_t mx = na > nb ? na : nb;
    for (uint32_t k = 0; k < mx; k++) {
        uint32_t va = (k < na) ? la[na - 1U - k] : 0U;
        uint32_t vb = (k < nb) ? lb[nb - 1U - k] : 0U;
        if (va != vb) return (va < vb) ? -1 : 1;
    }
    return 0;
}

static int w_bf_cmp_abs(const WBF *a, const WBF *b) {
    return w_bf_cmp_abs_limbs(a->sign, a->exp, a->limbs, a->nlimbs,
                              b->sign, b->exp, b->limbs, b->nlimbs);
}

static int w_bf_cmp_bf(const WBF *a, const WBF *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = w_bf_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static int w_bf_cmp_raw_ptr(const WBigFloat *a, const WBigFloat *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = w_bf_cmp_abs_limbs(a->sign, a->exp, a->limbs, a->nlimbs,
                               b->sign, b->exp, b->limbs, b->nlimbs);
    return (a->sign > 0) ? c : -c;
}

/* Helper: copy top-aligned shifted right by `shift_bits` into `dst[0..wlen-1]` (dst zero-initialized) */
static void w_bf_copy_shifted(uint32_t *dst, uint32_t wlen, const uint32_t *src, uint32_t slen, uint64_t shift_bits) {
    uint64_t total_bits = (uint64_t)wlen * 32ULL;
    if (shift_bits >= total_bits) return;
    uint32_t wsh = (uint32_t)(shift_bits / 32ULL);
    uint32_t bsh = (uint32_t)(shift_bits % 32ULL);
    for (uint32_t k = 0; k < slen; k++) {
        uint32_t v = src[slen - 1U - k];
        if (k + wsh >= wlen) break;
        uint32_t di = wlen - 1U - (k + wsh);
        if (bsh == 0U) {
            dst[di] |= v;
        } else {
            dst[di] |= (v >> bsh);
            if (di > 0U) dst[di - 1U] |= (v << (32U - bsh));
        }
    }
}

static WBF w_bf_add_abs(const WBF *a, const WBF *b, uint32_t prec, int out_sign) {
    /* Requires |a| >= |b| > 0 */
    uint32_t n = (prec + 31U) / 32U;
    int64_t diff = a->exp - b->exp;
    uint32_t wlen = n + 2U;
    if (diff >= (int64_t)wlen * 32LL) {
        WBF r = w_bf_resize(a, prec);
        r.sign = out_sign;
        return r;
    }
    uint32_t *wa = (uint32_t *)w_xmalloc(wlen * sizeof(uint32_t));
    uint32_t *wb = (uint32_t *)w_xmalloc(wlen * sizeof(uint32_t));
    memset(wa, 0, wlen * sizeof(uint32_t));
    memset(wb, 0, wlen * sizeof(uint32_t));
    w_bf_copy_shifted(wa, wlen, a->limbs, a->nlimbs, 0ULL);
    w_bf_copy_shifted(wb, wlen, b->limbs, b->nlimbs, (uint64_t)diff);
    uint64_t carry = 0ULL;
    for (uint32_t i = 0; i < wlen; i++) {
        uint64_t s = (uint64_t)wa[i] + (uint64_t)wb[i] + carry;
        wa[i] = (uint32_t)s;
        carry = s >> 32;
    }
    int64_t exp = a->exp;
    if (carry) {
        for (uint32_t i = 0; i + 1U < wlen; i++) {
            wa[i] = (wa[i] >> 1) | (wa[i + 1U] << 31);
        }
        wa[wlen - 1U] = 0x80000000U | (wa[wlen - 1U] >> 1);
        exp += 1;
    }
    WBF r = w_bf_zero(prec);
    r.sign = out_sign;
    r.exp = exp;
    for (uint32_t k = 0; k < n; k++) r.limbs[n - 1U - k] = wa[wlen - 1U - k];
    if (wa[wlen - 1U - n] & 0x80000000U) {
        uint64_t rc = 1ULL;
        for (uint32_t i = 0; i < n && rc; i++) {
            uint64_t s = (uint64_t)r.limbs[i] + rc;
            r.limbs[i] = (uint32_t)s;
            rc = s >> 32;
        }
        if (rc) {
            for (uint32_t i = 0; i + 1U < n; i++) r.limbs[i] = (r.limbs[i] >> 1) | (r.limbs[i + 1U] << 31);
            r.limbs[n - 1U] = 0x80000000U | (r.limbs[n - 1U] >> 1);
            r.exp += 1;
        }
    }
    free(wa); free(wb);
    return r;
}

static WBF w_bf_sub_abs(const WBF *a, const WBF *b, uint32_t prec, int out_sign) {
    /* Requires |a| > |b| > 0 */
    uint32_t n = (prec + 31U) / 32U;
    int64_t diff = a->exp - b->exp;
    uint32_t mx = a->nlimbs > b->nlimbs ? a->nlimbs : b->nlimbs;
    if (n > mx) mx = n;
    uint32_t wlen = (diff < 64) ? (mx + 3U) : (n + 2U);
    if (diff >= (int64_t)wlen * 32LL) {
        WBF r = w_bf_resize(a, prec);
        r.sign = out_sign;
        return r;
    }
    uint32_t *wa = (uint32_t *)w_xmalloc(wlen * sizeof(uint32_t));
    uint32_t *wb = (uint32_t *)w_xmalloc(wlen * sizeof(uint32_t));
    memset(wa, 0, wlen * sizeof(uint32_t));
    memset(wb, 0, wlen * sizeof(uint32_t));
    w_bf_copy_shifted(wa, wlen, a->limbs, a->nlimbs, 0ULL);
    w_bf_copy_shifted(wb, wlen, b->limbs, b->nlimbs, (uint64_t)diff);
    int64_t borrow = 0;
    for (uint32_t i = 0; i < wlen; i++) {
        int64_t d = (int64_t)(uint64_t)wa[i] - (int64_t)(uint64_t)wb[i] - borrow;
        if (d < 0) {
            d += (int64_t)(1ULL << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        wa[i] = (uint32_t)(uint64_t)d;
    }
    int64_t hi = (int64_t)wlen - 1;
    while (hi >= 0 && wa[hi] == 0U) hi--;
    if (hi < 0) {
        free(wa); free(wb);
        return w_bf_zero(prec);
    }
    uint32_t lz = w_clz32(wa[hi]);
    uint32_t wsh = (uint32_t)((int64_t)(wlen - 1U) - hi);
    uint64_t total_sh = (uint64_t)wsh * 32ULL + (uint64_t)lz;
    /* Left-shift wa by wsh limbs then lz bits */
    if (wsh > 0U) {
        for (int64_t i = (int64_t)wlen - 1; i >= (int64_t)wsh; i--) wa[i] = wa[i - (int64_t)wsh];
        for (uint32_t i = 0; i < wsh; i++) wa[i] = 0U;
    }
    if (lz > 0U) {
        for (uint32_t i = wlen - 1U; i > 0U; i--) {
            wa[i] = (wa[i] << lz) | (wa[i - 1U] >> (32U - lz));
        }
        wa[0] <<= lz;
    }
    WBF r = w_bf_zero(prec);
    r.sign = out_sign;
    r.exp = a->exp - (int64_t)total_sh;
    for (uint32_t k = 0; k < n; k++) r.limbs[n - 1U - k] = wa[wlen - 1U - k];
    if (wlen > n && (wa[wlen - 1U - n] & 0x80000000U)) {
        uint64_t rc = 1ULL;
        for (uint32_t i = 0; i < n && rc; i++) {
            uint64_t s = (uint64_t)r.limbs[i] + rc;
            r.limbs[i] = (uint32_t)s;
            rc = s >> 32;
        }
        if (rc) {
            for (uint32_t i = 0; i + 1U < n; i++) r.limbs[i] = (r.limbs[i] >> 1) | (r.limbs[i + 1U] << 31);
            r.limbs[n - 1U] = 0x80000000U | (r.limbs[n - 1U] >> 1);
            r.exp += 1;
        }
    }
    free(wa); free(wb);
    return r;
}

static WBF w_bf_add_raw(const WBF *a, const WBF *b, uint32_t prec) {
    if (a->sign == 0) return w_bf_resize(b, prec);
    if (b->sign == 0) return w_bf_resize(a, prec);
    int c = w_bf_cmp_abs(a, b);
    if (a->sign == b->sign) {
        return (c >= 0) ? w_bf_add_abs(a, b, prec, a->sign) : w_bf_add_abs(b, a, prec, a->sign);
    } else {
        if (c == 0) return w_bf_zero(prec);
        return (c > 0) ? w_bf_sub_abs(a, b, prec, a->sign) : w_bf_sub_abs(b, a, prec, b->sign);
    }
}

static WBF w_bf_sub_raw(const WBF *a, const WBF *b, uint32_t prec) {
    WBF nb = *b;
    nb.sign = -b->sign;
    return w_bf_add_raw(a, &nb, prec);
}

static WBF w_bf_mul_raw(const WBF *a, const WBF *b, uint32_t prec) {
    if (a->sign == 0 || b->sign == 0) return w_bf_zero(prec);
    uint32_t na = a->nlimbs, nb = b->nlimbs, plen = na + nb;
    uint32_t *prod = (uint32_t *)w_xmalloc(plen * sizeof(uint32_t));
    memset(prod, 0, plen * sizeof(uint32_t));
    for (uint32_t i = 0; i < na; i++) {
        uint64_t ai = (uint64_t)a->limbs[i];
        uint64_t carry = 0ULL;
        for (uint32_t j = 0; j < nb; j++) {
            uint64_t t = ai * (uint64_t)b->limbs[j] + (uint64_t)prod[i + j] + carry;
            prod[i + j] = (uint32_t)t;
            carry = t >> 32;
        }
        prod[i + nb] = (uint32_t)carry;
    }
    int64_t exp = a->exp + b->exp;
    if ((prod[plen - 1U] & 0x80000000U) == 0U) {
        for (uint32_t i = plen - 1U; i > 0U; i--) {
            prod[i] = (prod[i] << 1) | (prod[i - 1U] >> 31);
        }
        prod[0] <<= 1;
        exp -= 1;
    }
    WBF r = w_bf_zero(prec);
    r.sign = a->sign * b->sign;
    r.exp = exp;
    uint32_t n = r.nlimbs;
    uint32_t copy = n < plen ? n : plen;
    for (uint32_t k = 0; k < copy; k++) r.limbs[n - 1U - k] = prod[plen - 1U - k];
    if (plen > n && (prod[plen - 1U - n] & 0x80000000U)) {
        uint64_t rc = 1ULL;
        for (uint32_t i = 0; i < n && rc; i++) {
            uint64_t s = (uint64_t)r.limbs[i] + rc;
            r.limbs[i] = (uint32_t)s;
            rc = s >> 32;
        }
        if (rc) {
            for (uint32_t i = 0; i + 1U < n; i++) r.limbs[i] = (r.limbs[i] >> 1) | (r.limbs[i + 1U] << 31);
            r.limbs[n - 1U] = 0x80000000U | (r.limbs[n - 1U] >> 1);
            r.exp += 1;
        }
    }
    free(prod);
    return r;
}

static WBF w_bf_mul_u32(const WBF *a, uint32_t m, uint32_t prec) {
    if (a->sign == 0 || m == 0U) return w_bf_zero(prec);
    WBF bm = w_bf_make_i64((int64_t)m, 64U);
    WBF r = w_bf_mul_raw(a, &bm, prec);
    w_bf_free(&bm);
    return r;
}

static WBF w_bf_div_raw(const WBF *a, const WBF *b, uint32_t prec) {
    if (a->sign == 0) return w_bf_zero(prec);
    uint32_t wprec = prec + 64U;
    /* Normalize |b| to mb in [0.5, 1.0) so Newton seed never overflows/underflows double */
    WBF mb = w_bf_resize(b, wprec);
    mb.sign = 1;
    int64_t bexp = mb.exp;
    mb.exp = 0;
    double mb_d = w_bf_as_f64(&mb);
    WBF x = w_bf_make_f64(1.0 / mb_d, wprec);
    WBF two = w_bf_make_i64(2, wprec);
    uint32_t cur = 48U;
    while (cur < wprec) {
        WBF bx = w_bf_mul_raw(&mb, &x, wprec);
        WBF diff = w_bf_sub_raw(&two, &bx, wprec);
        WBF nx = w_bf_mul_raw(&x, &diff, wprec);
        w_bf_free(&bx); w_bf_free(&diff); w_bf_free(&x);
        x = nx;
        cur *= 2U;
    }
    x.exp -= bexp;
    x.sign = b->sign;
    WBF q = w_bf_mul_raw(a, &x, prec);
    w_bf_free(&mb); w_bf_free(&x); w_bf_free(&two);
    return q;
}

static WBF w_bf_div_u32(const WBF *a, uint32_t d, uint32_t prec) {
    if (a->sign == 0) return w_bf_zero(prec);
    WBF bd = w_bf_make_i64((int64_t)d, 64U);
    WBF r = w_bf_div_raw(a, &bd, prec);
    w_bf_free(&bd);
    return r;
}

static WBF w_bf_sqrt_raw(const WBF *a, uint32_t prec) {
    if (a->sign == 0) return w_bf_zero(prec);
    uint32_t wprec = prec + 64U;
    /* Write a = m * 2^{2k} with m in [0.5, 2.0) */
    WBF m = w_bf_resize(a, wprec);
    m.sign = 1;
    int64_t k = (a->exp >= 0) ? (a->exp / 2) : ((a->exp - 1) / 2);
    m.exp = a->exp - 2 * k;
    double md = w_bf_as_f64(&m);
    WBF x = w_bf_make_f64(1.0 / sqrt(md), wprec); /* x approx 1/sqrt(m) */
    WBF three = w_bf_make_i64(3, wprec);
    uint32_t cur = 48U;
    while (cur < wprec) {
        WBF x2 = w_bf_mul_raw(&x, &x, wprec);
        WBF mx2 = w_bf_mul_raw(&m, &x2, wprec);
        WBF d = w_bf_sub_raw(&three, &mx2, wprec);
        WBF nx = w_bf_mul_raw(&x, &d, wprec);
        nx.exp -= 1; /* divide by 2 */
        w_bf_free(&x2); w_bf_free(&mx2); w_bf_free(&d); w_bf_free(&x);
        x = nx;
        cur *= 2U;
    }
    WBF r = w_bf_mul_raw(&m, &x, prec);
    r.exp += k;
    w_bf_free(&m); w_bf_free(&x); w_bf_free(&three);
    return r;
}

static WBF w_bf_atan_inv_u32(uint32_t q, uint32_t wprec) {
    /* arctan(1/q) = sum_{k=0} (-1)^k / ((2k+1) * q^{2k+1}) */
    WBF one = w_bf_make_i64(1, wprec);
    WBF q2 = w_bf_make_i64((int64_t)q * (int64_t)q, wprec);
    WBF inv_q2 = w_bf_div_raw(&one, &q2, wprec);
    WBF pwr = w_bf_div_u32(&one, q, wprec);
    WBF sum = w_bf_clone(&pwr);
    uint32_t k = 1U;
    while (pwr.sign != 0 && pwr.exp > -(int64_t)wprec - 16) {
        WBF np = w_bf_mul_raw(&pwr, &inv_q2, wprec);
        w_bf_free(&pwr);
        pwr = np;
        WBF term = w_bf_div_u32(&pwr, 2U * k + 1U, wprec);
        if (k & 1U) term.sign = -term.sign;
        WBF ns = w_bf_add_raw(&sum, &term, wprec);
        w_bf_free(&term); w_bf_free(&sum);
        sum = ns;
        k++;
    }
    w_bf_free(&one); w_bf_free(&q2); w_bf_free(&inv_q2); w_bf_free(&pwr);
    return sum;
}

static WBF w_bf_pi_raw(uint32_t prec) {
    uint32_t wprec = prec + 64U;
    WBF a5 = w_bf_atan_inv_u32(5U, wprec);
    WBF a239 = w_bf_atan_inv_u32(239U, wprec);
    a5.exp += 4;   /* * 16 */
    a239.exp += 2; /* * 4 */
    WBF pi = w_bf_sub_raw(&a5, &a239, prec);
    w_bf_free(&a5); w_bf_free(&a239);
    return pi;
}

static WBF w_bf_ln2_raw(uint32_t wprec) {
    /* ln(2) = 2 * atanh(1/3) = 2 * sum_{k=0} 1 / ((2k+1) * 3 * 9^k) */
    WBF one = w_bf_make_i64(1, wprec);
    WBF inv9 = w_bf_div_u32(&one, 9U, wprec);
    WBF pwr = w_bf_div_u32(&one, 3U, wprec);
    WBF sum = w_bf_clone(&pwr);
    uint32_t k = 1U;
    while (pwr.sign != 0 && pwr.exp > -(int64_t)wprec - 16) {
        WBF np = w_bf_mul_raw(&pwr, &inv9, wprec);
        w_bf_free(&pwr);
        pwr = np;
        WBF term = w_bf_div_u32(&pwr, 2U * k + 1U, wprec);
        WBF ns = w_bf_add_raw(&sum, &term, wprec);
        w_bf_free(&term); w_bf_free(&sum);
        sum = ns;
        k++;
    }
    sum.exp += 1;
    w_bf_free(&one); w_bf_free(&inv9); w_bf_free(&pwr);
    return sum;
}

static WBF w_bf_exp_raw(const WBF *x, uint32_t prec) {
    if (x->sign == 0) return w_bf_make_i64(1, prec);
    uint32_t wprec = prec + 64U;
    WBF ln2 = w_bf_ln2_raw(wprec);
    double xd = w_bf_as_f64(x);
    int64_t k = (int64_t)llround(xd / 0.69314718055994530942);
    WBF bk = w_bf_make_i64(k, wprec);
    WBF kln2 = w_bf_mul_raw(&bk, &ln2, wprec);
    WBF r = w_bf_sub_raw(x, &kln2, wprec);
    w_bf_free(&ln2); w_bf_free(&bk); w_bf_free(&kln2);
    const int s = 10;
    if (r.sign != 0) r.exp -= s;
    WBF sum = w_bf_make_i64(1, wprec);
    WBF term = w_bf_make_i64(1, wprec);
    uint32_t m = 1U;
    while (term.sign != 0 && term.exp > -(int64_t)wprec - 16) {
        WBF t1 = w_bf_mul_raw(&term, &r, wprec);
        WBF t2 = w_bf_div_u32(&t1, m, wprec);
        w_bf_free(&t1); w_bf_free(&term);
        term = t2;
        WBF ns = w_bf_add_raw(&sum, &term, wprec);
        w_bf_free(&sum);
        sum = ns;
        m++;
    }
    w_bf_free(&term); w_bf_free(&r);
    for (int i = 0; i < s; i++) {
        WBF sq = w_bf_mul_raw(&sum, &sum, wprec);
        w_bf_free(&sum);
        sum = sq;
    }
    sum.exp += k;
    WBF out = w_bf_resize(&sum, prec);
    w_bf_free(&sum);
    return out;
}

static WBF w_bf_log_raw(const WBF *x, uint32_t prec) {
    /* Requires x > 0 */
    uint32_t wprec = prec + 64U;
    WBF m = w_bf_resize(x, wprec);
    int64_t e = m.exp;
    m.exp = 0; /* m in [0.5, 1.0) */
    for (int i = 0; i < 4; i++) {
        WBF sm = w_bf_sqrt_raw(&m, wprec);
        w_bf_free(&m);
        m = sm;
    }
    WBF one = w_bf_make_i64(1, wprec);
    WBF num = w_bf_sub_raw(&m, &one, wprec);
    WBF den = w_bf_add_raw(&m, &one, wprec);
    WBF u = w_bf_div_raw(&num, &den, wprec);
    WBF u2 = w_bf_mul_raw(&u, &u, wprec);
    WBF pwr = w_bf_clone(&u);
    WBF sum = w_bf_clone(&u);
    uint32_t k = 1U;
    while (pwr.sign != 0 && pwr.exp > -(int64_t)wprec - 16) {
        WBF np = w_bf_mul_raw(&pwr, &u2, wprec);
        w_bf_free(&pwr);
        pwr = np;
        WBF term = w_bf_div_u32(&pwr, 2U * k + 1U, wprec);
        WBF ns = w_bf_add_raw(&sum, &term, wprec);
        w_bf_free(&term); w_bf_free(&sum);
        sum = ns;
        k++;
    }
    if (sum.sign != 0) sum.exp += 5; /* * 2 * 16 */
    WBF ln2 = w_bf_ln2_raw(wprec);
    WBF be = w_bf_make_i64(e, wprec);
    WBF eln2 = w_bf_mul_raw(&be, &ln2, wprec);
    WBF res = w_bf_add_raw(&sum, &eln2, prec);
    w_bf_free(&m); w_bf_free(&one); w_bf_free(&num); w_bf_free(&den);
    w_bf_free(&u); w_bf_free(&u2); w_bf_free(&pwr); w_bf_free(&sum);
    w_bf_free(&ln2); w_bf_free(&be); w_bf_free(&eln2);
    return res;
}

static void w_bf_sincos_raw(const WBF *x, uint32_t prec, WBF *out_s, WBF *out_c) {
    uint32_t wprec = prec + 64U;
    WBF pi = w_bf_pi_raw(wprec);
    WBF twopi = w_bf_clone(&pi);
    twopi.exp += 1;
    WBF qf = w_bf_div_raw(x, &twopi, wprec);
    double qd = w_bf_as_f64(&qf);
    int64_t k = (int64_t)llround(qd);
    WBF bk = w_bf_make_i64(k, wprec);
    WBF k2pi = w_bf_mul_raw(&bk, &twopi, wprec);
    WBF r = w_bf_sub_raw(x, &k2pi, wprec);
    w_bf_free(&pi); w_bf_free(&twopi); w_bf_free(&qf); w_bf_free(&bk); w_bf_free(&k2pi);
    const int halvings = 10;
    if (r.sign != 0) r.exp -= halvings;
    WBF r2 = w_bf_mul_raw(&r, &r, wprec);
    /* sin(r) = sum (-1)^m r^{2m+1}/(2m+1)! ; cos(r) = sum (-1)^m r^{2m}/(2m)! */
    WBF sv = w_bf_clone(&r), st = w_bf_clone(&r);
    WBF cv = w_bf_make_i64(1, wprec), ct = w_bf_make_i64(1, wprec);
    uint32_t m = 1U;
    while ((st.sign != 0 && st.exp > -(int64_t)wprec - 16) ||
           (ct.sign != 0 && ct.exp > -(int64_t)wprec - 16)) {
        WBF t1 = w_bf_mul_raw(&st, &r2, wprec);
        WBF t2 = w_bf_div_u32(&t1, (2U * m) * (2U * m + 1U), wprec);
        t2.sign = -t2.sign;
        w_bf_free(&t1); w_bf_free(&st);
        st = t2;
        WBF ns = w_bf_add_raw(&sv, &st, wprec);
        w_bf_free(&sv); sv = ns;

        WBF c1 = w_bf_mul_raw(&ct, &r2, wprec);
        WBF c2 = w_bf_div_u32(&c1, (2U * m - 1U) * (2U * m), wprec);
        c2.sign = -c2.sign;
        w_bf_free(&c1); w_bf_free(&ct);
        ct = c2;
        WBF nc = w_bf_add_raw(&cv, &ct, wprec);
        w_bf_free(&cv); cv = nc;
        m++;
    }
    w_bf_free(&r); w_bf_free(&r2); w_bf_free(&st); w_bf_free(&ct);
    WBF one = w_bf_make_i64(1, wprec);
    for (int i = 0; i < halvings; i++) {
        WBF s2 = w_bf_mul_raw(&sv, &cv, wprec);
        if (s2.sign != 0) s2.exp += 1;
        WBF c2a = w_bf_mul_raw(&cv, &cv, wprec);
        if (c2a.sign != 0) c2a.exp += 1;
        WBF c2 = w_bf_sub_raw(&c2a, &one, wprec);
        w_bf_free(&c2a); w_bf_free(&sv); w_bf_free(&cv);
        sv = s2; cv = c2;
    }
    w_bf_free(&one);
    if (out_s) *out_s = w_bf_resize(&sv, prec);
    if (out_c) *out_c = w_bf_resize(&cv, prec);
    w_bf_free(&sv); w_bf_free(&cv);
}

static WBF w_bf_pow10(int64_t e10, uint32_t wprec) {
    WBF res = w_bf_make_i64(1, wprec);
    int neg = e10 < 0;
    uint64_t k = neg ? (uint64_t)(-e10) : (uint64_t)e10;
    WBF base = w_bf_make_i64(10, wprec);
    while (k > 0ULL) {
        if (k & 1ULL) {
            WBF nr = w_bf_mul_raw(&res, &base, wprec);
            w_bf_free(&res); res = nr;
        }
        k >>= 1;
        if (k > 0ULL) {
            WBF nb = w_bf_mul_raw(&base, &base, wprec);
            w_bf_free(&base); base = nb;
        }
    }
    w_bf_free(&base);
    if (neg) {
        WBF one = w_bf_make_i64(1, wprec);
        WBF inv = w_bf_div_raw(&one, &res, wprec);
        w_bf_free(&one); w_bf_free(&res);
        return inv;
    }
    return res;
}

static WBF w_bf_parse_cstr(const char *s, uint32_t prec, bool *ok_out) {
    *ok_out = false;
    while (*s && isspace((unsigned char)*s)) s++;
    int sign = 1;
    if (*s == '-') { sign = -1; s++; }
    else if (*s == '+') { s++; }
    uint32_t wprec = prec + 64U;
    WBF acc = w_bf_zero(wprec);
    int64_t frac_digits = 0;
    bool seen_dot = false, seen_digit = false;
    uint32_t chunk = 0U, chunk_pow = 1U;
    while (*s) {
        if (*s >= '0' && *s <= '9') {
            seen_digit = true;
            chunk = chunk * 10U + (uint32_t)(*s - '0');
            chunk_pow *= 10U;
            if (seen_dot) frac_digits++;
            if (chunk_pow == 1000000000U) {
                WBF t = w_bf_mul_u32(&acc, chunk_pow, wprec);
                WBF c = w_bf_make_i64((int64_t)chunk, wprec);
                WBF ns = w_bf_add_raw(&t, &c, wprec);
                w_bf_free(&t); w_bf_free(&c); w_bf_free(&acc);
                acc = ns;
                chunk = 0U; chunk_pow = 1U;
            }
            s++;
        } else if (*s == '.' && !seen_dot) {
            seen_dot = true; s++;
        } else {
            break;
        }
    }
    if (!seen_digit) { w_bf_free(&acc); return w_bf_zero(prec); }
    if (chunk_pow > 1U) {
        WBF t = w_bf_mul_u32(&acc, chunk_pow, wprec);
        WBF c = w_bf_make_i64((int64_t)chunk, wprec);
        WBF ns = w_bf_add_raw(&t, &c, wprec);
        w_bf_free(&t); w_bf_free(&c); w_bf_free(&acc);
        acc = ns;
    }
    int64_t exp10 = 0;
    if (*s == 'e' || *s == 'E') {
        s++;
        int esign = 1;
        if (*s == '-') { esign = -1; s++; }
        else if (*s == '+') { s++; }
        while (*s >= '0' && *s <= '9') {
            exp10 = exp10 * 10 + (int64_t)(*s - '0');
            s++;
        }
        exp10 *= esign;
    }
    exp10 -= frac_digits;
    if (acc.sign != 0 && exp10 != 0) {
        WBF p10 = w_bf_pow10(exp10, wprec);
        WBF scaled = w_bf_mul_raw(&acc, &p10, wprec);
        w_bf_free(&p10); w_bf_free(&acc);
        acc = scaled;
    }
    if (acc.sign != 0) acc.sign = sign;
    WBF out = w_bf_resize(&acc, prec);
    w_bf_free(&acc);
    *ok_out = true;
    return out;
}

static char *w_bf_format_cstr(const WBigFloat *a, int digits) {
    if (digits < 1) digits = 1;
    if (digits > 1200) digits = 1200;
    if (a->sign == 0) {
        char *z = (char *)w_xmalloc(2);
        z[0] = '0'; z[1] = '\0';
        return z;
    }
    uint32_t wprec = a->prec + 96U;
    WBF x = w_bf_from_wval_ptr(a);
    int neg = x.sign < 0;
    x.sign = 1;
    int64_t e10 = (int64_t)floor((double)(x.exp - 1) * 0.30102999566398119521);
    WBF scale = w_bf_pow10(-e10, wprec);
    WBF y = w_bf_mul_raw(&x, &scale, wprec);
    w_bf_free(&x); w_bf_free(&scale);
    WBF one = w_bf_make_i64(1, wprec);
    WBF ten = w_bf_make_i64(10, wprec);
    while (w_bf_cmp_bf(&y, &ten) >= 0) {
        WBF ny = w_bf_div_u32(&y, 10U, wprec);
        w_bf_free(&y); y = ny; e10++;
    }
    while (y.sign != 0 && w_bf_cmp_bf(&y, &one) < 0) {
        WBF ny = w_bf_mul_u32(&y, 10U, wprec);
        w_bf_free(&y); y = ny; e10--;
    }
    char *digs = (char *)w_xmalloc((size_t)digits + 4U);
    for (int i = 0; i <= digits; i++) {
        int d = (int)floor(w_bf_as_f64(&y));
        if (d < 0) d = 0;
        if (d > 9) d = 9;
        digs[i] = (char)('0' + d);
        WBF bd = w_bf_make_i64(d, wprec);
        WBF rem = w_bf_sub_raw(&y, &bd, wprec);
        w_bf_free(&bd); w_bf_free(&y);
        y = w_bf_mul_u32(&rem, 10U, wprec);
        w_bf_free(&rem);
    }
    w_bf_free(&y); w_bf_free(&one); w_bf_free(&ten);
    /* Round last digit */
    if (digs[digits] >= '5') {
        int i = digits - 1;
        while (i >= 0 && digs[i] == '9') { digs[i] = '0'; i--; }
        if (i >= 0) digs[i]++;
        else {
            memmove(digs + 1, digs, (size_t)digits);
            digs[0] = '1';
            e10++;
        }
    }
    digs[digits] = '\0';
    int len = digits;
    while (len > 1 && digs[len - 1] == '0') len--;
    digs[len] = '\0';
    char *out = (char *)w_xmalloc((size_t)digits + 64U);
    char *p = out;
    if (neg) *p++ = '-';
    if (e10 >= -4 && e10 < 12 && e10 < digits) {
        if (e10 >= 0) {
            int ip = (int)e10 + 1;
            for (int i = 0; i < ip; i++) *p++ = (i < len) ? digs[i] : '0';
            if (len > ip) {
                *p++ = '.';
                for (int i = ip; i < len; i++) *p++ = digs[i];
            }
        } else {
            *p++ = '0'; *p++ = '.';
            for (int i = 0; i < (int)(-e10 - 1); i++) *p++ = '0';
            for (int i = 0; i < len; i++) *p++ = digs[i];
        }
        *p = '\0';
    } else {
        *p++ = digs[0];
        if (len > 1) {
            *p++ = '.';
            for (int i = 1; i < len; i++) *p++ = digs[i];
        }
        snprintf(p, 32, "e%lld", (long long)e10);
    }
    free(digs);
    return out;
}

static bool w_val_to_bf(WVal v, uint32_t prec, WBF *out) {
    if (v.tag == W_BIGFLOAT) {
        WBF tmp = w_bf_from_wval_ptr(v.as.bf);
        *out = (tmp.prec == prec) ? tmp : w_bf_resize(&tmp, prec);
        if (tmp.prec != prec) w_bf_free(&tmp);
        return true;
    }
    if (v.tag == W_INT) { *out = w_bf_make_i64(v.as.i, prec); return true; }
    if (v.tag == W_FLOAT) { *out = w_bf_make_f64(v.as.f, prec); return true; }
    return false;
}

static uint32_t w_bf_pair_prec(WVal a, WVal b) {
    uint32_t pa = (a.tag == W_BIGFLOAT) ? a.as.bf->prec : 256U;
    uint32_t pb = (b.tag == W_BIGFLOAT) ? b.as.bf->prec : 256U;
    return pa > pb ? pa : pb;
}

WRes w_bf_from_int(WVal x, WVal prec) {
    WRes dx = w_deref(x), dp = w_deref(prec);
    if (!dx.ok) return dx;
    if (!dp.ok) return dp;
    if (dx.val.tag != W_INT || dp.val.tag != W_INT) return w_fail("bfFromInt type error");
    WBF r = w_bf_make_i64(dx.val.as.i, w_bf_clamp_prec(dp.val.as.i));
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_from_float(WVal x, WVal prec) {
    WRes dx = w_deref(x), dp = w_deref(prec);
    if (!dx.ok) return dx;
    if (!dp.ok) return dp;
    if (dp.val.tag != W_INT) return w_fail("bfFromFloat prec error");
    uint32_t p = w_bf_clamp_prec(dp.val.as.i);
    if (dx.val.tag == W_FLOAT) {
        WBF r = w_bf_make_f64(dx.val.as.f, p);
        return w_ok(w_bf_box_move(&r));
    }
    if (dx.val.tag == W_INT) {
        WBF r = w_bf_make_i64(dx.val.as.i, p);
        return w_ok(w_bf_box_move(&r));
    }
    if (dx.val.tag == W_BIGFLOAT) {
        WBF tmp = w_bf_from_wval_ptr(dx.val.as.bf);
        WBF r = w_bf_resize(&tmp, p);
        w_bf_free(&tmp);
        return w_ok(w_bf_box_move(&r));
    }
    return w_fail("bfFromFloat type error");
}

WRes w_bf_from_str(WVal s, WVal prec) {
    WRes ds = w_deref(s), dp = w_deref(prec);
    if (!ds.ok) return ds;
    if (!dp.ok) return dp;
    if (ds.val.tag != W_STR || dp.val.tag != W_INT) return w_fail("bfFromStr type error");
    bool ok = false;
    WBF r = w_bf_parse_cstr(ds.val.as.str->data, w_bf_clamp_prec(dp.val.as.i), &ok);
    if (!ok) { w_bf_free(&r); return w_fail("bfFromStr parse error"); }
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_to_float(WVal x) {
    WRes dx = w_deref(x);
    if (!dx.ok) return dx;
    if (dx.val.tag == W_FLOAT) return w_ok(dx.val);
    if (dx.val.tag == W_INT) return w_ok(w_float((double)dx.val.as.i));
    if (dx.val.tag != W_BIGFLOAT) return w_fail("bfToFloat type error");
    WBF b = w_bf_from_wval_ptr(dx.val.as.bf);
    double d = w_bf_as_f64(&b);
    w_bf_free(&b);
    return w_ok(w_float(d));
}

WRes w_bf_to_str(WVal x, WVal digits) {
    WRes dx = w_deref(x), dd = w_deref(digits);
    if (!dx.ok) return dx;
    if (!dd.ok) return dd;
    if (dx.val.tag != W_BIGFLOAT || dd.val.tag != W_INT) return w_fail("bfToStr type error");
    char *s = w_bf_format_cstr(dx.val.as.bf, (int)dd.val.as.i);
    WVal out = w_str_cstr(s);
    free(s);
    return w_ok(out);
}

WRes w_bf_prec(WVal x) {
    WRes dx = w_deref(x);
    if (!dx.ok) return dx;
    if (dx.val.tag != W_BIGFLOAT) return w_fail("bfPrec type error");
    return w_ok(w_int((int64_t)dx.val.as.bf->prec));
}

WRes w_bf_add(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    uint32_t p = w_bf_pair_prec(da.val, db.val);
    WBF ba, bb;
    if (!w_val_to_bf(da.val, p, &ba)) return w_fail("bfAdd type error");
    if (!w_val_to_bf(db.val, p, &bb)) { w_bf_free(&ba); return w_fail("bfAdd type error"); }
    WBF r = w_bf_add_raw(&ba, &bb, p);
    w_bf_free(&ba); w_bf_free(&bb);
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_sub(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    uint32_t p = w_bf_pair_prec(da.val, db.val);
    WBF ba, bb;
    if (!w_val_to_bf(da.val, p, &ba)) return w_fail("bfSub type error");
    if (!w_val_to_bf(db.val, p, &bb)) { w_bf_free(&ba); return w_fail("bfSub type error"); }
    WBF r = w_bf_sub_raw(&ba, &bb, p);
    w_bf_free(&ba); w_bf_free(&bb);
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_mul(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    uint32_t p = w_bf_pair_prec(da.val, db.val);
    WBF ba, bb;
    if (!w_val_to_bf(da.val, p, &ba)) return w_fail("bfMul type error");
    if (!w_val_to_bf(db.val, p, &bb)) { w_bf_free(&ba); return w_fail("bfMul type error"); }
    WBF r = w_bf_mul_raw(&ba, &bb, p);
    w_bf_free(&ba); w_bf_free(&bb);
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_div(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    uint32_t p = w_bf_pair_prec(da.val, db.val);
    WBF ba, bb;
    if (!w_val_to_bf(da.val, p, &ba)) return w_fail("bfDiv type error");
    if (!w_val_to_bf(db.val, p, &bb)) { w_bf_free(&ba); return w_fail("bfDiv type error"); }
    if (bb.sign == 0) { w_bf_free(&ba); w_bf_free(&bb); return w_fail("bfDiv division by zero"); }
    WBF r = w_bf_div_raw(&ba, &bb, p);
    w_bf_free(&ba); w_bf_free(&bb);
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_neg(WVal a) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    if (da.val.tag != W_BIGFLOAT) return w_fail("bfNeg type error");
    WBF r = w_bf_from_wval_ptr(da.val.as.bf);
    r.sign = -r.sign;
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_abs(WVal a) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    if (da.val.tag != W_BIGFLOAT) return w_fail("bfAbs type error");
    WBF r = w_bf_from_wval_ptr(da.val.as.bf);
    if (r.sign < 0) r.sign = 1;
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_cmp(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    uint32_t p = w_bf_pair_prec(da.val, db.val);
    WBF ba, bb;
    if (!w_val_to_bf(da.val, p, &ba)) return w_fail("bfCmp type error");
    if (!w_val_to_bf(db.val, p, &bb)) { w_bf_free(&ba); return w_fail("bfCmp type error"); }
    int c = w_bf_cmp_bf(&ba, &bb);
    w_bf_free(&ba); w_bf_free(&bb);
    return w_ok(w_int((int64_t)c));
}

WRes w_bf_sqrt(WVal a) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    if (da.val.tag != W_BIGFLOAT) return w_fail("bfSqrt type error");
    WBF ba = w_bf_from_wval_ptr(da.val.as.bf);
    if (ba.sign < 0) { w_bf_free(&ba); return w_fail("bfSqrt domain error"); }
    WBF r = w_bf_sqrt_raw(&ba, ba.prec);
    w_bf_free(&ba);
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_exp(WVal a) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    if (da.val.tag != W_BIGFLOAT) return w_fail("bfExp type error");
    WBF ba = w_bf_from_wval_ptr(da.val.as.bf);
    WBF r = w_bf_exp_raw(&ba, ba.prec);
    w_bf_free(&ba);
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_log(WVal a) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    if (da.val.tag != W_BIGFLOAT) return w_fail("bfLog type error");
    WBF ba = w_bf_from_wval_ptr(da.val.as.bf);
    if (ba.sign <= 0) { w_bf_free(&ba); return w_fail("bfLog domain error"); }
    WBF r = w_bf_log_raw(&ba, ba.prec);
    w_bf_free(&ba);
    return w_ok(w_bf_box_move(&r));
}

WRes w_bf_sin(WVal a) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    if (da.val.tag != W_BIGFLOAT) return w_fail("bfSin type error");
    WBF ba = w_bf_from_wval_ptr(da.val.as.bf);
    WBF sv;
    w_bf_sincos_raw(&ba, ba.prec, &sv, NULL);
    w_bf_free(&ba);
    return w_ok(w_bf_box_move(&sv));
}

WRes w_bf_cos(WVal a) {
    WRes da = w_deref(a);
    if (!da.ok) return da;
    if (da.val.tag != W_BIGFLOAT) return w_fail("bfCos type error");
    WBF ba = w_bf_from_wval_ptr(da.val.as.bf);
    WBF cv;
    w_bf_sincos_raw(&ba, ba.prec, NULL, &cv);
    w_bf_free(&ba);
    return w_ok(w_bf_box_move(&cv));
}

WRes w_bf_pow(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    uint32_t p = w_bf_pair_prec(da.val, db.val);
    WBF ba, bb;
    if (!w_val_to_bf(da.val, p, &ba)) return w_fail("bfPow type error");
    if (!w_val_to_bf(db.val, p, &bb)) { w_bf_free(&ba); return w_fail("bfPow type error"); }
    if (db.val.tag == W_INT) {
        int64_t k = db.val.as.i;
        int neg = k < 0;
        uint64_t uk = neg ? (uint64_t)(-k) : (uint64_t)k;
        uint32_t wp = p + 32U;
        WBF res = w_bf_make_i64(1, wp);
        WBF base = w_bf_resize(&ba, wp);
        while (uk > 0ULL) {
            if (uk & 1ULL) { WBF nr = w_bf_mul_raw(&res, &base, wp); w_bf_free(&res); res = nr; }
            uk >>= 1;
            if (uk > 0ULL) { WBF nb = w_bf_mul_raw(&base, &base, wp); w_bf_free(&base); base = nb; }
        }
        w_bf_free(&base);
        if (neg) {
            WBF one = w_bf_make_i64(1, wp);
            WBF inv = w_bf_div_raw(&one, &res, wp);
            w_bf_free(&one); w_bf_free(&res); res = inv;
        }
        WBF out = w_bf_resize(&res, p);
        w_bf_free(&res); w_bf_free(&ba); w_bf_free(&bb);
        return w_ok(w_bf_box_move(&out));
    }
    if (ba.sign <= 0) { w_bf_free(&ba); w_bf_free(&bb); return w_fail("bfPow domain error"); }
    uint32_t wp = p + 64U;
    WBF la = w_bf_log_raw(&ba, wp);
    WBF prod = w_bf_mul_raw(&bb, &la, wp);
    WBF out = w_bf_exp_raw(&prod, p);
    w_bf_free(&la); w_bf_free(&prod); w_bf_free(&ba); w_bf_free(&bb);
    return w_ok(w_bf_box_move(&out));
}

WRes w_bf_pi(WVal prec) {
    WRes dp = w_deref(prec);
    if (!dp.ok) return dp;
    if (dp.val.tag != W_INT) return w_fail("bfPi type error");
    WBF r = w_bf_pi_raw(w_bf_clamp_prec(dp.val.as.i));
    return w_ok(w_bf_box_move(&r));
}

/* Arbitrary-precision symmetric Jacobi eigensolver (with relative threshold for tiny eigenvalues!) */
WRes w_bf_sym_eig(WVal a_list, WVal n_val, WVal prec_val) {
    WRes da = w_deref(a_list), dn = w_deref(n_val), dp = w_deref(prec_val);
    if (!da.ok) return da;
    if (!dn.ok) return dn;
    if (!dp.ok) return dp;
    if (da.val.tag != W_LIST || dn.val.tag != W_INT || dp.val.tag != W_INT || dn.val.as.i < 0)
        return w_fail("bfSymEig type error");
    size_t n = (size_t)dn.val.as.i;
    uint32_t prec = w_bf_clamp_prec(dp.val.as.i);
    uint32_t wp = prec + 32U;
    if (da.val.as.list->len != n * n) return w_fail("bfSymEig size mismatch");
    WBF *A = n ? (WBF *)w_xmalloc(n * n * sizeof(WBF)) : NULL;
    WBF *V = n ? (WBF *)w_xmalloc(n * n * sizeof(WBF)) : NULL;
    for (size_t i = 0; i < n * n; i++) {
        WVal item = w_list_get_unchecked(da.val.as.list, i);
        WRes di = w_deref(item);
        if (!di.ok || !w_val_to_bf(di.val, wp, &A[i])) {
            for (size_t k = 0; k < i; k++) w_bf_free(&A[k]);
            free(A); free(V);
            return w_fail("bfSymEig element type error");
        }
    }
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i + 1; j < n; j++) {
            WBF s = w_bf_add_raw(&A[i * n + j], &A[j * n + i], wp);
            if (s.sign != 0) s.exp -= 1;
            w_bf_free(&A[i * n + j]); w_bf_free(&A[j * n + i]);
            A[i * n + j] = s;
            A[j * n + i] = w_bf_clone(&s);
        }
        for (size_t j = 0; j < n; j++) {
            V[i * n + j] = (i == j) ? w_bf_make_i64(1, wp) : w_bf_zero(wp);
        }
    }
    WBF one = w_bf_make_i64(1, wp);
    int64_t rel_bits = (int64_t)prec - 16;
    for (int sweep = 0; sweep < 120; sweep++) {
        int rotated = 0;
        for (size_t p = 0; p < n; p++) {
            for (size_t q = p + 1; q < n; q++) {
                WBF *apq = &A[p * n + q];
                if (apq->sign == 0) continue;
                int64_t diag_exp = A[p * n + p].sign ? A[p * n + p].exp : -(int64_t)wp;
                int64_t q_exp = A[q * n + q].sign ? A[q * n + q].exp : -(int64_t)wp;
                if (q_exp > diag_exp) diag_exp = q_exp;
                if (apq->exp < diag_exp - rel_bits) continue;
                rotated = 1;
                /* tau = (Aqq - App) / (2 * Apq) */
                WBF diff = w_bf_sub_raw(&A[q * n + q], &A[p * n + p], wp);
                WBF two_apq = w_bf_clone(apq);
                two_apq.exp += 1;
                WBF tau = w_bf_div_raw(&diff, &two_apq, wp);
                w_bf_free(&diff); w_bf_free(&two_apq);
                WBF tau2 = w_bf_mul_raw(&tau, &tau, wp);
                WBF one_t2 = w_bf_add_raw(&one, &tau2, wp);
                WBF root = w_bf_sqrt_raw(&one_t2, wp);
                w_bf_free(&tau2); w_bf_free(&one_t2);
                WBF abs_tau = w_bf_clone(&tau);
                if (abs_tau.sign < 0) abs_tau.sign = 1;
                WBF denom = w_bf_add_raw(&abs_tau, &root, wp);
                WBF t = w_bf_div_raw(&one, &denom, wp);
                if (tau.sign < 0) t.sign = -t.sign;
                w_bf_free(&tau); w_bf_free(&abs_tau); w_bf_free(&root); w_bf_free(&denom);
                WBF t2 = w_bf_mul_raw(&t, &t, wp);
                WBF one_pt2 = w_bf_add_raw(&one, &t2, wp);
                WBF sq = w_bf_sqrt_raw(&one_pt2, wp);
                WBF c = w_bf_div_raw(&one, &sq, wp);
                WBF s = w_bf_mul_raw(&t, &c, wp);
                w_bf_free(&t2); w_bf_free(&one_pt2); w_bf_free(&sq);
                /* Update diagonal & zero (p,q) */
                WBF tapq = w_bf_mul_raw(&t, apq, wp);
                WBF npp = w_bf_sub_raw(&A[p * n + p], &tapq, wp);
                WBF nqq = w_bf_add_raw(&A[q * n + q], &tapq, wp);
                w_bf_free(&tapq); w_bf_free(&t);
                w_bf_free(&A[p * n + p]); A[p * n + p] = npp;
                w_bf_free(&A[q * n + q]); A[q * n + q] = nqq;
                w_bf_free(&A[p * n + q]); A[p * n + q] = w_bf_zero(wp);
                w_bf_free(&A[q * n + p]); A[q * n + p] = w_bf_zero(wp);
                for (size_t r = 0; r < n; r++) {
                    if (r == p || r == q) continue;
                    WBF carp = w_bf_mul_raw(&c, &A[r * n + p], wp);
                    WBF sarq = w_bf_mul_raw(&s, &A[r * n + q], wp);
                    WBF sarp = w_bf_mul_raw(&s, &A[r * n + p], wp);
                    WBF carq = w_bf_mul_raw(&c, &A[r * n + q], wp);
                    WBF np = w_bf_sub_raw(&carp, &sarq, wp);
                    WBF nq = w_bf_add_raw(&sarp, &carq, wp);
                    w_bf_free(&carp); w_bf_free(&sarq); w_bf_free(&sarp); w_bf_free(&carq);
                    w_bf_free(&A[r * n + p]); w_bf_free(&A[p * n + r]);
                    w_bf_free(&A[r * n + q]); w_bf_free(&A[q * n + r]);
                    A[r * n + p] = np; A[p * n + r] = w_bf_clone(&np);
                    A[r * n + q] = nq; A[q * n + r] = w_bf_clone(&nq);
                }
                for (size_t r = 0; r < n; r++) {
                    WBF cvp = w_bf_mul_raw(&c, &V[r * n + p], wp);
                    WBF svq = w_bf_mul_raw(&s, &V[r * n + q], wp);
                    WBF svp = w_bf_mul_raw(&s, &V[r * n + p], wp);
                    WBF cvq = w_bf_mul_raw(&c, &V[r * n + q], wp);
                    WBF np = w_bf_sub_raw(&cvp, &svq, wp);
                    WBF nq = w_bf_add_raw(&svp, &cvq, wp);
                    w_bf_free(&cvp); w_bf_free(&svq); w_bf_free(&svp); w_bf_free(&cvq);
                    w_bf_free(&V[r * n + p]); V[r * n + p] = np;
                    w_bf_free(&V[r * n + q]); V[r * n + q] = nq;
                }
                w_bf_free(&c); w_bf_free(&s);
            }
        }
        if (!rotated) break;
    }
    w_bf_free(&one);
    /* Extract and sort eigenvalues ascending */
    WBF *W = n ? (WBF *)w_xmalloc(n * sizeof(WBF)) : NULL;
    for (size_t i = 0; i < n; i++) W[i] = w_bf_resize(&A[i * n + i], prec);
    for (size_t i = 0; i < n; i++) {
        size_t mi = i;
        for (size_t j = i + 1; j < n; j++) {
            if (w_bf_cmp_bf(&W[j], &W[mi]) < 0) mi = j;
        }
        if (mi != i) {
            WBF tw = W[i]; W[i] = W[mi]; W[mi] = tw;
            for (size_t r = 0; r < n; r++) {
                WBF tv = V[r * n + i]; V[r * n + i] = V[r * n + mi]; V[r * n + mi] = tv;
            }
        }
    }
    WVal *w_items = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    WVal *v_items = n ? (WVal *)w_xmalloc(n * n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) w_items[i] = w_bf_box_move(&W[i]);
    for (size_t i = 0; i < n * n; i++) {
        WBF rv = w_bf_resize(&V[i], prec);
        v_items[i] = w_bf_box_move(&rv);
        w_bf_free(&V[i]);
        w_bf_free(&A[i]);
    }
    WVal vals_list = w_list_new(n, w_items);
    WVal vecs_list = w_list_new(n * n, v_items);
    free(w_items); free(v_items); free(W); free(A); free(V);
    return w_ok(w_pair(vals_list, vecs_list));
}

WRes w_bf_solve(WVal arg) {
    WRes da = w_deref(arg);
    if (!da.ok) return da;
    if (da.val.tag != W_TUPLE || da.val.as.tup->len != 4) return w_fail("bfSolve expects 4-tuple");
    WVal *it = da.val.as.tup->items;
    WRes r0 = w_deref(it[0]), r1 = w_deref(it[1]), r2 = w_deref(it[2]), r3 = w_deref(it[3]);
    if (!r0.ok || !r1.ok || !r2.ok || !r3.ok) return w_fail("bfSolve arg error");
    if (r0.val.tag != W_LIST || r1.val.tag != W_LIST || r2.val.tag != W_INT || r3.val.tag != W_INT || r2.val.as.i < 0)
        return w_fail("bfSolve type error");
    size_t n = (size_t)r2.val.as.i;
    uint32_t prec = w_bf_clamp_prec(r3.val.as.i);
    uint32_t wp = prec + 32U;
    if (r0.val.as.list->len != n * n || r1.val.as.list->len != n) return w_fail("bfSolve size mismatch");
    WBF *A = n ? (WBF *)w_xmalloc(n * n * sizeof(WBF)) : NULL;
    WBF *B = n ? (WBF *)w_xmalloc(n * sizeof(WBF)) : NULL;
    for (size_t i = 0; i < n * n; i++) {
        WRes di = w_deref(w_list_get_unchecked(r0.val.as.list, i));
        if (!di.ok || !w_val_to_bf(di.val, wp, &A[i])) return w_fail("bfSolve A elem error");
    }
    for (size_t i = 0; i < n; i++) {
        WRes di = w_deref(w_list_get_unchecked(r1.val.as.list, i));
        if (!di.ok || !w_val_to_bf(di.val, wp, &B[i])) return w_fail("bfSolve b elem error");
    }
    bool ok = true;
    for (size_t k = 0; k < n; k++) {
        size_t piv = k;
        for (size_t i = k + 1; i < n; i++) {
            if (w_bf_cmp_abs(&A[i * n + k], &A[piv * n + k]) > 0) piv = i;
        }
        if (A[piv * n + k].sign == 0) { ok = false; break; }
        if (piv != k) {
            for (size_t j = k; j < n; j++) {
                WBF t = A[k * n + j]; A[k * n + j] = A[piv * n + j]; A[piv * n + j] = t;
            }
            WBF tb = B[k]; B[k] = B[piv]; B[piv] = tb;
        }
        for (size_t i = k + 1; i < n; i++) {
            WBF fac = w_bf_div_raw(&A[i * n + k], &A[k * n + k], wp);
            for (size_t j = k + 1; j < n; j++) {
                WBF p = w_bf_mul_raw(&fac, &A[k * n + j], wp);
                WBF d = w_bf_sub_raw(&A[i * n + j], &p, wp);
                w_bf_free(&p); w_bf_free(&A[i * n + j]);
                A[i * n + j] = d;
            }
            WBF pb = w_bf_mul_raw(&fac, &B[k], wp);
            WBF db = w_bf_sub_raw(&B[i], &pb, wp);
            w_bf_free(&pb); w_bf_free(&B[i]); B[i] = db;
            w_bf_free(&fac);
        }
    }
    WVal sol_list = w_list_new(0, NULL);
    if (ok && n > 0) {
        WBF *X = (WBF *)w_xmalloc(n * sizeof(WBF));
        for (size_t ii = 0; ii < n; ii++) {
            size_t i = n - 1 - ii;
            WBF s = w_bf_clone(&B[i]);
            for (size_t j = i + 1; j < n; j++) {
                WBF p = w_bf_mul_raw(&A[i * n + j], &X[j], wp);
                WBF ns = w_bf_sub_raw(&s, &p, wp);
                w_bf_free(&p); w_bf_free(&s); s = ns;
            }
            X[i] = w_bf_div_raw(&s, &A[i * n + i], wp);
            w_bf_free(&s);
        }
        WVal *items = (WVal *)w_xmalloc(n * sizeof(WVal));
        for (size_t i = 0; i < n; i++) {
            WBF rx = w_bf_resize(&X[i], prec);
            items[i] = w_bf_box_move(&rx);
            w_bf_free(&X[i]);
        }
        sol_list = w_list_new(n, items);
        free(items); free(X);
    }
    for (size_t i = 0; i < n * n; i++) w_bf_free(&A[i]);
    for (size_t i = 0; i < n; i++) w_bf_free(&B[i]);
    free(A); free(B);
    return w_ok(w_pair(w_bool(ok), sol_list));
}

/* -------------------------------------------------------------------------
 * Stage B5: Structured, Contention-Free Binary Fork-Join Parallelism
 *
 * Inspired by Bend 2's structured binary fork-join machine (no work-stealing
 * lock contention): splits balanced work across up to 2^depth POSIX threads,
 * where each thread owns a private `WThreadHeap` slab allocator and private
 * `W_TLS` frame/slot/transaction state (safe for pure `=>>` AND locally-
 * encapsulated `~>>` -> `=>>` closures).
 * ------------------------------------------------------------------------- */

static int w_par_max_depth(void) {
    long ncpu = 0;
    const char *env_t = getenv("WOMBAT_THREADS");
    if (env_t && env_t[0]) {
        ncpu = strtol(env_t, NULL, 10);
    } else {
#if defined(_SC_NPROCESSORS_ONLN)
        ncpu = sysconf(_SC_NPROCESSORS_ONLN);
#else
        ncpu = 4;
#endif
    }
    if (ncpu < 1) ncpu = 1;
    if (ncpu > 16) ncpu = 16;
    int depth = 0;
    long p = 1;
    while (p * 2 <= ncpu) {
        p *= 2;
        depth++;
    }
    return depth;
}

static int w_pthread_spawn(pthread_t *th, void *(*fn)(void *), void *arg) {
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0) {
        return pthread_create(th, NULL, fn, arg);
    }
    /* macOS defaults worker pthreads to 512 KB; request 8 MB so pure recursion matches main thread */
    (void)pthread_attr_setstacksize(&attr, (size_t)(8U * 1024U * 1024U));
    int rc = pthread_create(th, &attr, fn, arg);
    (void)pthread_attr_destroy(&attr);
    return rc;
}

typedef struct {
    WVal fn;
    const WList *list; /* NULL => range mode (pass index as W_INT) */
    WVal *outs;
    const char **errs;
    size_t lo;
    size_t hi;
    int depth;
} WParMapTask;

static void *w_par_map_worker(void *arg) {
    WParMapTask *t = (WParMapTask *)arg;
    size_t lo = t->lo, hi = t->hi;
    if (t->depth <= 0 || (hi - lo) <= 1) {
        for (size_t i = lo; i < hi; i++) {
            WVal elem = t->list ? w_list_get_unchecked(t->list, i) : w_int((int64_t)i);
            WRes r = w_call(t->fn, elem);
            if (!r.ok) {
                t->errs[i] = r.err ? r.err : "parMap failure";
                t->outs[i] = w_unit();
            } else {
                t->outs[i] = r.val;
            }
        }
        return NULL;
    }
    size_t mid = lo + (hi - lo) / 2;
    WParMapTask left_t = *t;
    left_t.lo = lo;
    left_t.hi = mid;
    left_t.depth = t->depth - 1;

    WParMapTask right_t = *t;
    right_t.lo = mid;
    right_t.hi = hi;
    right_t.depth = t->depth - 1;

    pthread_t th;
    if (w_pthread_spawn(&th, w_par_map_worker, &left_t) == 0) {
        w_par_map_worker(&right_t);
        (void)pthread_join(th, NULL);
    } else {
        w_par_map_worker(&left_t);
        w_par_map_worker(&right_t);
    }
    return NULL;
}

WRes w_par_map(WVal fn, WVal xs) {
    WRes df = w_deref(fn), dx = w_deref(xs);
    if (!df.ok) return df;
    if (!dx.ok) return dx;
    if (df.val.tag != W_CLOSURE) return w_fail("parMap expects a pure procedure");
    if (dx.val.tag != W_LIST) return w_fail("parMap expects a List");
    size_t n = dx.val.as.list->len;
    if (n == 0) return w_ok(w_list_empty());
    WVal *outs = (WVal *)w_xmalloc(n * sizeof(WVal));
    const char **errs = (const char **)calloc(n, sizeof(const char *));
    if (!errs) { fprintf(stderr, "wombat_rt: out of memory\n"); abort(); }

    WParMapTask root;
    root.fn = df.val;
    root.list = dx.val.as.list;
    root.outs = outs;
    root.errs = errs;
    root.lo = 0;
    root.hi = n;
    root.depth = w_par_max_depth();
    w_par_map_worker(&root);

    const char *first_err = NULL;
    for (size_t i = 0; i < n; i++) {
        if (errs[i]) { first_err = errs[i]; break; }
    }
    if (first_err) {
        free(outs);
        free(errs);
        return w_fail(first_err);
    }
    WVal res = w_list_new(n, outs);
    free(outs);
    free(errs);
    return w_ok(res);
}

WRes w_par_range_map(WVal fn, WVal n_val) {
    WRes df = w_deref(fn), dn = w_deref(n_val);
    if (!df.ok) return df;
    if (!dn.ok) return dn;
    if (df.val.tag != W_CLOSURE) return w_fail("parRangeMap expects a pure procedure");
    if (dn.val.tag != W_INT) return w_fail("parRangeMap expects Nat");
    int64_t ni = dn.val.as.i;
    if (ni <= 0) return w_ok(w_list_empty());
    size_t n = (size_t)ni;
    WVal *outs = (WVal *)w_xmalloc(n * sizeof(WVal));
    const char **errs = (const char **)calloc(n, sizeof(const char *));
    if (!errs) { fprintf(stderr, "wombat_rt: out of memory\n"); abort(); }

    WParMapTask root;
    root.fn = df.val;
    root.list = NULL;
    root.outs = outs;
    root.errs = errs;
    root.lo = 0;
    root.hi = n;
    root.depth = w_par_max_depth();
    w_par_map_worker(&root);

    const char *first_err = NULL;
    for (size_t i = 0; i < n; i++) {
        if (errs[i]) { first_err = errs[i]; break; }
    }
    if (first_err) {
        free(outs);
        free(errs);
        return w_fail(first_err);
    }
    WVal res = w_list_new(n, outs);
    free(outs);
    free(errs);
    return w_ok(res);
}

typedef struct {
    WVal op;
    const WList *list;
    size_t lo;
    size_t hi;
    int depth;
    WRes res;
} WParFoldTask;

static void *w_par_fold_worker(void *arg) {
    WParFoldTask *t = (WParFoldTask *)arg;
    size_t lo = t->lo, hi = t->hi;
    if (t->depth <= 0 || (hi - lo) <= 2) {
        WVal acc = w_list_get_unchecked(t->list, lo);
        for (size_t i = lo + 1; i < hi; i++) {
            WRes r = w_call(t->op, w_pair(acc, w_list_get_unchecked(t->list, i)));
            if (!r.ok) { t->res = r; return NULL; }
            acc = r.val;
        }
        t->res = w_ok(acc);
        return NULL;
    }
    size_t mid = lo + (hi - lo) / 2;
    WParFoldTask left_t = *t;
    left_t.lo = lo;
    left_t.hi = mid;
    left_t.depth = t->depth - 1;

    WParFoldTask right_t = *t;
    right_t.lo = mid;
    right_t.hi = hi;
    right_t.depth = t->depth - 1;

    pthread_t th;
    if (w_pthread_spawn(&th, w_par_fold_worker, &left_t) == 0) {
        w_par_fold_worker(&right_t);
        (void)pthread_join(th, NULL);
    } else {
        w_par_fold_worker(&left_t);
        w_par_fold_worker(&right_t);
    }
    if (!left_t.res.ok) { t->res = left_t.res; return NULL; }
    if (!right_t.res.ok) { t->res = right_t.res; return NULL; }
    t->res = w_call(t->op, w_pair(left_t.res.val, right_t.res.val));
    return NULL;
}

WRes w_par_fold(WVal op, WVal init, WVal xs) {
    WRes dop = w_deref(op), di = w_deref(init), dx = w_deref(xs);
    if (!dop.ok) return dop;
    if (!di.ok) return di;
    if (!dx.ok) return dx;
    if (dop.val.tag != W_CLOSURE) return w_fail("parFold expects an associative pure binary procedure");
    if (dx.val.tag != W_LIST) return w_fail("parFold expects a List");
    size_t n = dx.val.as.list->len;
    if (n == 0) return w_ok(di.val);
    WParFoldTask root;
    root.op = dop.val;
    root.list = dx.val.as.list;
    root.lo = 0;
    root.hi = n;
    root.depth = w_par_max_depth();
    root.res = w_ok(w_unit());
    w_par_fold_worker(&root);
    if (!root.res.ok) return root.res;
    return w_call(dop.val, w_pair(di.val, root.res.val));
}

typedef struct {
    WVal fn;
    WRes res;
} WParBothTask;

static void *w_par_both_worker(void *arg) {
    WParBothTask *t = (WParBothTask *)arg;
    t->res = w_call(t->fn, w_unit());
    return NULL;
}

WRes w_par_both(WVal f, WVal g) {
    WRes df = w_deref(f), dg = w_deref(g);
    if (!df.ok) return df;
    if (!dg.ok) return dg;
    if (df.val.tag != W_CLOSURE || dg.val.tag != W_CLOSURE) return w_fail("parBoth expects two pure thunks");
    WParBothTask lt;
    lt.fn = df.val;
    lt.res = w_ok(w_unit());
    WRes rg;
    if (w_par_max_depth() > 0) {
        pthread_t th;
        if (w_pthread_spawn(&th, w_par_both_worker, &lt) == 0) {
            rg = w_call(dg.val, w_unit());
            (void)pthread_join(th, NULL);
        } else {
            lt.res = w_call(df.val, w_unit());
            rg = w_call(dg.val, w_unit());
        }
    } else {
        lt.res = w_call(df.val, w_unit());
        rg = w_call(dg.val, w_unit());
    }
    if (!lt.res.ok) return lt.res;
    if (!rg.ok) return rg;
    return w_ok(w_pair(lt.res.val, rg.val));
}
