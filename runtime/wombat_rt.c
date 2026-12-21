/* runtime/wombat_rt.c -- Minimal Zero-UB C99 Runtime for Self-Hosted Wombat4 */

#define _XOPEN_SOURCE 700

#include "wombat_rt.h"

#include <ctype.h>
#include <limits.h>
#include <math.h>
#include <regex.h>
#include <stdlib.h>
#include <string.h>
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
 * Global CLI Args, Owner Tree, Generational Slot Table & Undo Log
 * ------------------------------------------------------------------------- */

static int g_argc = 0;
static char **g_argv = NULL;

typedef struct {
    uint32_t parent;
    uint32_t first_child;
    uint32_t next_sibling;
    bool is_region;
    uint32_t *slots;
    size_t slot_len;
    size_t slot_cap;
} WOwner;

static WOwner *g_owners = NULL;
static size_t g_owner_len = 0;
static size_t g_owner_cap = 0;

typedef struct {
    WVal val;
    bool initialized;
    uint32_t gen;
    uint8_t lifetime;
    uint32_t owner_id;
} WSlot;

static WSlot *g_slots = NULL;
static size_t g_slot_len = 0;
static size_t g_slot_cap = 0;

typedef struct {
    uint32_t slot_id;
    WVal prev_val;
    bool prev_init;
    uint32_t prev_gen;
} WUndoEntry;

static WUndoEntry *g_undo = NULL;
static size_t g_undo_len = 0;
static size_t g_undo_cap = 0;
static int g_tx_depth = 0;

void w_rt_init(int argc, char **argv) {
    g_argc = argc;
    g_argv = argv;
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

void w_rt_set_cli_args(int argc, char **argv) {
    g_argc = argc;
    g_argv = argv;
}

static void w_undo_record(uint32_t slot_id) {
    if (g_tx_depth <= 0) return;
    if (g_undo_len >= g_undo_cap) {
        g_undo_cap = g_undo_cap ? g_undo_cap * 2 : 64;
        g_undo = (WUndoEntry *)w_xrealloc(g_undo, g_undo_cap * sizeof(WUndoEntry));
    }
    WSlot *s = &g_slots[slot_id];
    WUndoEntry e;
    e.slot_id = slot_id;
    e.prev_val = s->val;
    e.prev_init = s->initialized;
    e.prev_gen = s->gen;
    g_undo[g_undo_len++] = e;
}

size_t w_tx_begin(void) {
    g_tx_depth++;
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
    for (size_t i = 0; i < ow->slot_len; i++) {
        uint32_t sid = ow->slots[i];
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
        if (ow->slot_len >= ow->slot_cap) {
            ow->slot_cap = ow->slot_cap ? ow->slot_cap * 2 : 16;
            ow->slots = (uint32_t *)w_xrealloc(ow->slots, ow->slot_cap * sizeof(uint32_t));
        }
        ow->slots[ow->slot_len++] = sid;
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
    WStr *ws = (WStr *)w_xmalloc(sizeof(WStr));
    ws->len = len;
    ws->data = (char *)w_xmalloc(len + 1);
    if (len > 0) memcpy(ws->data, s, len);
    ws->data[len] = '\0';
    WVal v;
    v.tag = W_STR;
    v.as.str = ws;
    return v;
}

WVal w_str_cstr(const char *s) {
    return w_str_new(s ? s : "", s ? strlen(s) : 0);
}

WVal w_tuple_new(size_t n, const WVal *items) {
    if (n == 0) return w_unit();
    WTuple *t = (WTuple *)w_xmalloc(sizeof(WTuple));
    t->len = n;
    t->items = (WVal *)w_xmalloc(n * sizeof(WVal));
    memcpy(t->items, items, n * sizeof(WVal));
    bool hr = false;
    for (size_t i = 0; i < n; i++) {
        if (w_val_has_ref(items[i])) { hr = true; break; }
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

WVal w_list_new(size_t n, const WVal *items) {
    WListBuf *b = (WListBuf *)w_xmalloc(sizeof(WListBuf));
    b->used = n;
    b->cap = n < 8 ? 8 : n;
    b->items = (WVal *)w_xmalloc(b->cap * sizeof(WVal));
    bool hr = false;
    if (n > 0 && items) {
        memcpy(b->items, items, n * sizeof(WVal));
        for (size_t i = 0; i < n; i++) {
            if (w_val_has_ref(items[i])) { hr = true; break; }
        }
    }
    WList *l = (WList *)w_xmalloc(sizeof(WList));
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
    return w_list_new(0, NULL);
}

WVal w_struct_new(const char *type_name, size_t n, const char **names, const WVal *vals) {
    WStruct *st = (WStruct *)w_xmalloc(sizeof(WStruct));
    st->type_name = type_name;
    st->len = n;
    st->fields = n ? (WField *)w_xmalloc(n * sizeof(WField)) : NULL;
    bool hr = false;
    for (size_t i = 0; i < n; i++) {
        st->fields[i].name = names[i];
        st->fields[i].val = vals[i];
        if (w_val_has_ref(vals[i])) hr = true;
    }
    st->has_ref = hr;
    WVal v;
    v.tag = W_STRUCT;
    v.as.st = st;
    return v;
}

WVal w_variant_new(const char *union_name, const char *tag, WVal payload) {
    WVariant *vr = (WVariant *)w_xmalloc(sizeof(WVariant));
    vr->union_name = union_name;
    vr->tag = tag;
    vr->payload = payload;
    vr->has_ref = w_val_has_ref(payload);
    WVal v;
    v.tag = W_VARIANT;
    v.as.var = vr;
    return v;
}

WVal w_closure_new(WFnPtr fn, size_t env_len, const WVal *env, const char *name) {
    WClosure *cl = (WClosure *)w_xmalloc(sizeof(WClosure));
    cl->fn = fn;
    cl->env_len = env_len;
    cl->env = env_len ? (WVal *)w_xmalloc(env_len * sizeof(WVal)) : NULL;
    if (env_len > 0 && env) memcpy(cl->env, env, env_len * sizeof(WVal));
    cl->name = name;
    WVal v;
    v.tag = W_CLOSURE;
    v.as.cl = cl;
    return v;
}

WVal w_closure_new_empty(WFnPtr fn, size_t env_len, const char *name) {
    WClosure *cl = (WClosure *)w_xmalloc(sizeof(WClosure));
    cl->fn = fn;
    cl->env_len = env_len;
    cl->env = env_len ? (WVal *)calloc(env_len, sizeof(WVal)) : NULL;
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

bool w_eq(WVal a, WVal b) {
    if (a.tag == W_INT && b.tag == W_FLOAT) return (double)a.as.i == b.as.f;
    if (a.tag == W_FLOAT && b.tag == W_INT) return a.as.f == (double)b.as.i;
    if (a.tag != b.tag) return false;
    switch (a.tag) {
        case W_UNIT: return true;
        case W_BOOL: return a.as.b == b.as.b;
        case W_INT: return a.as.i == b.as.i;
        case W_FLOAT: return a.as.f == b.as.f;
        case W_ATOM: return strcmp(a.as.atom, b.as.atom) == 0;
        case W_STR:
            return a.as.str->len == b.as.str->len &&
                   memcmp(a.as.str->data, b.as.str->data, a.as.str->len) == 0;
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
            if (a.as.map->len != b.as.map->len) return false;
            for (size_t i = 0; i < a.as.map->len; i++) {
                WRes gv = w_map_get(b, a.as.map->entries[i].key);
                if (!gv.ok || !w_eq(a.as.map->entries[i].val, gv.val)) return false;
            }
            return true;
        case W_FINSET:
            if (a.as.finset->len != b.as.finset->len) return false;
            for (size_t i = 0; i < a.as.finset->len; i++) {
                WRes hv = w_finset_has(b, a.as.finset->items[i]);
                if (!hv.ok || !hv.val.as.b) return false;
            }
            return true;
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
    WList *tl = (WList *)w_xmalloc(sizeof(WList));
    tl->offset = ol->offset + 1;
    tl->len = ol->len - 1;
    tl->buf = ol->buf;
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
    WListStreamState *ns = (WListStreamState *)w_xmalloc(sizeof(WListStreamState));
    ns->list_val = ls->list_val;
    ns->idx = ls->idx + 1;
    WStream *nxt = (WStream *)w_xmalloc(sizeof(WStream));
    nxt->is_action = false;
    nxt->step_fn = w_list_stream_step;
    nxt->state = ns;
    *out_next = nxt;
    return 1;
}

WVal w_stream_from_list(WVal list_val) {
    WListStreamState *st = (WListStreamState *)w_xmalloc(sizeof(WListStreamState));
    st->list_val = list_val;
    st->idx = 0;
    WStream *s = (WStream *)w_xmalloc(sizeof(WStream));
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
    WTakeStreamState *ns = (WTakeStreamState *)w_xmalloc(sizeof(WTakeStreamState));
    ns->rem = ts->rem - 1;
    ns->inner = inner_next;
    WStream *nxt = (WStream *)w_xmalloc(sizeof(WStream));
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
    WTakeStreamState *ts = (WTakeStreamState *)w_xmalloc(sizeof(WTakeStreamState));
    ts->rem = (n_val.tag == W_INT && n_val.as.i > 0) ? n_val.as.i : 0;
    ts->inner = s_val.as.stream;
    WStream *s = (WStream *)w_xmalloc(sizeof(WStream));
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
    if (dn.val.tag != W_INT || dn.val.as.i < 0 || dn.val.as.i > 127) return w_fail("fromCharCode out of ASCII range");
    char c = (char)dn.val.as.i;
    return w_ok(w_str_new(&c, 1));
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
        WList *nl = (WList *)w_xmalloc(sizeof(WList));
        nl->offset = ol->offset;
        nl->len = ol->len + 1;
        nl->buf = b;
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
    WList *sl = (WList *)w_xmalloc(sizeof(WList));
    sl->offset = dx.val.as.list->offset + (size_t)i;
    sl->len = (size_t)(j - i);
    sl->buf = dx.val.as.list->buf;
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

WRes w_list_at(WVal xs, WVal idx) {
    WRes dx = w_deref(xs), di = w_deref(idx);
    if (!dx.ok) return dx;
    if (!di.ok) return di;
    if (dx.val.tag != W_LIST || di.val.tag != W_INT) return w_fail("list.at type error");
    int64_t i = di.val.as.i;
    if (i < 0 || (size_t)i >= dx.val.as.list->len) return w_fail("list.at index out of bounds");
    return w_ok(w_list_get_unchecked(dx.val.as.list, (size_t)i));
}

WRes w_list_length(WVal xs) {
    WRes dx = w_deref(xs);
    if (!dx.ok) return dx;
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
 * Phase 0 Stdlib: Persistent Map & FinSet
 * ------------------------------------------------------------------------- */

WVal w_map_empty(void) {
    WMap *m = (WMap *)w_xmalloc(sizeof(WMap));
    m->len = 0;
    m->entries = NULL;
    WVal v;
    v.tag = W_MAP;
    v.as.map = m;
    return v;
}

WRes w_map_put(WVal m, WVal k, WVal v) {
    WRes dm = w_deref(m), dk = w_deref(k), dv = w_deref(v);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (!dv.ok) return dv;
    if (dm.val.tag != W_MAP) return w_fail("map.put on non-Map");
    WMap *old = dm.val.as.map;
    size_t n = old->len;
    WMapEntry *ents = (WMapEntry *)w_xmalloc((n + 1) * sizeof(WMapEntry));
    bool found = false;
    for (size_t i = 0; i < n; i++) {
        if (w_eq(old->entries[i].key, dk.val)) {
            ents[i].key = dk.val;
            ents[i].val = dv.val;
            found = true;
        } else {
            ents[i] = old->entries[i];
        }
    }
    size_t new_len = n;
    if (!found) {
        ents[new_len].key = dk.val;
        ents[new_len].val = dv.val;
        new_len++;
    }
    WMap *nm = (WMap *)w_xmalloc(sizeof(WMap));
    nm->len = new_len;
    nm->entries = ents;
    WVal res;
    res.tag = W_MAP;
    res.as.map = nm;
    return w_ok(res);
}

WRes w_map_get(WVal m, WVal k) {
    WRes dm = w_deref(m), dk = w_deref(k);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (dm.val.tag != W_MAP) return w_fail("map.get on non-Map");
    for (size_t i = 0; i < dm.val.as.map->len; i++) {
        if (w_eq(dm.val.as.map->entries[i].key, dk.val)) return w_ok(dm.val.as.map->entries[i].val);
    }
    return w_fail("map key not found");
}

WRes w_map_get_or(WVal m, WVal k, WVal def) {
    WRes dm = w_deref(m), dk = w_deref(k), dd = w_deref(def);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (!dd.ok) return dd;
    if (dm.val.tag != W_MAP) return w_fail("map.getOr on non-Map");
    for (size_t i = 0; i < dm.val.as.map->len; i++) {
        if (w_eq(dm.val.as.map->entries[i].key, dk.val)) return w_ok(dm.val.as.map->entries[i].val);
    }
    return w_ok(dd.val);
}

WRes w_map_has(WVal m, WVal k) {
    WRes dm = w_deref(m), dk = w_deref(k);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (dm.val.tag != W_MAP) return w_fail("map.has on non-Map");
    for (size_t i = 0; i < dm.val.as.map->len; i++) {
        if (w_eq(dm.val.as.map->entries[i].key, dk.val)) return w_ok(w_bool(true));
    }
    return w_ok(w_bool(false));
}

WRes w_map_remove(WVal m, WVal k) {
    WRes dm = w_deref(m), dk = w_deref(k);
    if (!dm.ok) return dm;
    if (!dk.ok) return dk;
    if (dm.val.tag != W_MAP) return w_fail("map.remove on non-Map");
    WMap *old = dm.val.as.map;
    WMapEntry *ents = old->len ? (WMapEntry *)w_xmalloc(old->len * sizeof(WMapEntry)) : NULL;
    size_t len = 0;
    for (size_t i = 0; i < old->len; i++) {
        if (!w_eq(old->entries[i].key, dk.val)) ents[len++] = old->entries[i];
    }
    WMap *nm = (WMap *)w_xmalloc(sizeof(WMap));
    nm->len = len;
    nm->entries = ents;
    WVal res;
    res.tag = W_MAP;
    res.as.map = nm;
    return w_ok(res);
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
    size_t n = dm.val.as.map->len;
    WVal *ks = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) ks[i] = dm.val.as.map->entries[i].key;
    WVal r = w_list_new(n, ks);
    free(ks);
    return w_ok(r);
}

WRes w_map_values(WVal m) {
    WRes dm = w_deref(m);
    if (!dm.ok) return dm;
    if (dm.val.tag != W_MAP) return w_fail("map.values on non-Map");
    size_t n = dm.val.as.map->len;
    WVal *vs = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) vs[i] = dm.val.as.map->entries[i].val;
    WVal r = w_list_new(n, vs);
    free(vs);
    return w_ok(r);
}

WRes w_map_entries(WVal m) {
    WRes dm = w_deref(m);
    if (!dm.ok) return dm;
    if (dm.val.tag != W_MAP) return w_fail("map.entries on non-Map");
    size_t n = dm.val.as.map->len;
    WVal *ps = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) ps[i] = w_pair(dm.val.as.map->entries[i].key, dm.val.as.map->entries[i].val);
    WVal r = w_list_new(n, ps);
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
    WFinSet *s = (WFinSet *)w_xmalloc(sizeof(WFinSet));
    s->len = 0;
    s->items = NULL;
    WVal v;
    v.tag = W_FINSET;
    v.as.finset = s;
    return v;
}

WRes w_finset_has(WVal s, WVal x) {
    WRes ds = w_deref(s), dx = w_deref(x);
    if (!ds.ok) return ds;
    if (!dx.ok) return dx;
    if (ds.val.tag != W_FINSET) return w_fail("finset.has on non-FinSet");
    for (size_t i = 0; i < ds.val.as.finset->len; i++) {
        if (w_eq(ds.val.as.finset->items[i], dx.val)) return w_ok(w_bool(true));
    }
    return w_ok(w_bool(false));
}

WRes w_finset_add(WVal s, WVal x) {
    WRes ds = w_deref(s), dx = w_deref(x);
    if (!ds.ok) return ds;
    if (!dx.ok) return dx;
    if (ds.val.tag != W_FINSET) return w_fail("finset.add on non-FinSet");
    if (w_finset_has(ds.val, dx.val).val.as.b) return w_ok(ds.val);
    size_t n = ds.val.as.finset->len;
    WVal *buf = (WVal *)w_xmalloc((n + 1) * sizeof(WVal));
    if (n > 0) memcpy(buf, ds.val.as.finset->items, n * sizeof(WVal));
    buf[n] = dx.val;
    WFinSet *ns = (WFinSet *)w_xmalloc(sizeof(WFinSet));
    ns->len = n + 1;
    ns->items = buf;
    WVal v;
    v.tag = W_FINSET;
    v.as.finset = ns;
    return w_ok(v);
}

WRes w_finset_remove(WVal s, WVal x) {
    WRes ds = w_deref(s), dx = w_deref(x);
    if (!ds.ok) return ds;
    if (!dx.ok) return dx;
    if (ds.val.tag != W_FINSET) return w_fail("finset.remove on non-FinSet");
    size_t n = ds.val.as.finset->len, len = 0;
    WVal *buf = n ? (WVal *)w_xmalloc(n * sizeof(WVal)) : NULL;
    for (size_t i = 0; i < n; i++) {
        if (!w_eq(ds.val.as.finset->items[i], dx.val)) buf[len++] = ds.val.as.finset->items[i];
    }
    WFinSet *ns = (WFinSet *)w_xmalloc(sizeof(WFinSet));
    ns->len = len;
    ns->items = buf;
    WVal v;
    v.tag = W_FINSET;
    v.as.finset = ns;
    return w_ok(v);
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
    return w_ok(w_list_new(ds.val.as.finset->len, ds.val.as.finset->items));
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
    WVal s = da.val;
    for (size_t i = 0; i < db.val.as.finset->len; i++) {
        s = w_finset_add(s, db.val.as.finset->items[i]).val;
    }
    return w_ok(s);
}

WRes w_finset_inter(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_FINSET || db.val.tag != W_FINSET) return w_fail("finset.inter expects FinSets");
    WVal s = w_finset_empty();
    for (size_t i = 0; i < da.val.as.finset->len; i++) {
        if (w_finset_has(db.val, da.val.as.finset->items[i]).val.as.b) {
            s = w_finset_add(s, da.val.as.finset->items[i]).val;
        }
    }
    return w_ok(s);
}

WRes w_finset_diff(WVal a, WVal b) {
    WRes da = w_deref(a), db = w_deref(b);
    if (!da.ok) return da;
    if (!db.ok) return db;
    if (da.val.tag != W_FINSET || db.val.tag != W_FINSET) return w_fail("finset.diff expects FinSets");
    WVal s = w_finset_empty();
    for (size_t i = 0; i < da.val.as.finset->len; i++) {
        if (!w_finset_has(db.val, da.val.as.finset->items[i]).val.as.b) {
            s = w_finset_add(s, da.val.as.finset->items[i]).val;
        }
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
        case W_MAP:
            fputc('{', fp);
            for (size_t i = 0; i < v.as.map->len; i++) {
                if (i > 0) fputs(", ", fp);
                w_fprint_val(fp, v.as.map->entries[i].key);
                fputs(" -> ", fp);
                w_fprint_val(fp, v.as.map->entries[i].val);
            }
            fputc('}', fp);
            break;
        case W_FINSET:
            fputc('{', fp);
            for (size_t i = 0; i < v.as.finset->len; i++) {
                if (i > 0) fputs(", ", fp);
                w_fprint_val(fp, v.as.finset->items[i]);
            }
            fputc('}', fp);
            break;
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
    }
}
