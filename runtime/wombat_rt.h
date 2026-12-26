/* runtime/wombat_rt.h -- Minimal Zero-UB C99 Runtime for Self-Hosted Wombat4
 *
 * Implements Wombat4's runtime value representation (`WVal`), `semidet` succeed/fail
 * results (`WRes`), generational heap/local/static/region reference table with lexical
 * non-escape checks, transactional undo log for `~` / `+` branching, persistent
 * String/List/Map/FinSet/Struct/Variant/Closure/Stream types, and thin OS I/O actions.
 */

#ifndef WOMBAT_RT_H
#define WOMBAT_RT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef enum {
    W_UNIT = 0,
    W_BOOL,
    W_INT,
    W_FLOAT,
    W_ATOM,
    W_STR,
    W_TUPLE,
    W_LIST,
    W_MAP,
    W_FINSET,
    W_STRUCT,
    W_VARIANT,
    W_CLOSURE,
    W_REF,
    W_REGION,
    W_STREAM,
    W_TYPE,
    W_F64ARR,
    W_BIGFLOAT
} WTag;

typedef enum {
    W_LT_HEAP = 0,
    W_LT_LOCAL = 1,
    W_LT_STATIC = 2,
    W_LT_REGION = 3
} WLifetime;

typedef struct WVal WVal;
typedef struct WRes WRes;
typedef struct WStr WStr;
typedef struct WTuple WTuple;
typedef struct WList WList;
typedef struct WMap WMap;
typedef struct WFinSet WFinSet;
typedef struct WStruct WStruct;
typedef struct WVariant WVariant;
typedef struct WClosure WClosure;
typedef struct WStream WStream;
typedef struct WF64Arr WF64Arr;
typedef struct WBigFloat WBigFloat;

typedef struct {
    uint32_t slot_id;
    uint32_t gen;
    uint32_t owner_id;
    uint8_t lifetime;
    uint8_t is_ptr;
} WRef;

struct WVal {
    WTag tag;
    union {
        bool b;
        int64_t i;
        double f;
        const char *atom;
        WStr *str;
        WTuple *tup;
        WList *list;
        WMap *map;
        WFinSet *finset;
        WStruct *st;
        WVariant *var;
        WClosure *cl;
        WRef ref;
        uint32_t region_id;
        WStream *stream;
        const char *type_name;
        WF64Arr *f64arr;
        WBigFloat *bf;
    } as;
};

struct WRes {
    bool ok;
    WVal val;
    const char *err;
};

typedef WRes (*WFnPtr)(WVal *env, WVal arg);

struct WStr {
    size_t len;
    char *data;
    uint64_t hash;
    bool has_hash;
};

struct WTuple {
    size_t len;
    WVal *items;
    bool has_ref;
};

typedef struct {
    size_t used;
    size_t cap;
    WVal *items;
} WListBuf;

struct WList {
    size_t offset;
    size_t len;
    WListBuf *buf;
    bool has_ref;
};

static inline WVal w_list_get_unchecked(const WList *l, size_t idx) {
    return l->buf->items[l->offset + idx];
}

typedef struct {
    WVal key;
    WVal val;
} WMapEntry;

typedef struct WHamtNode WHamtNode;

struct WMap {
    size_t len;
    WHamtNode *root;
};

struct WFinSet {
    size_t len;
    WHamtNode *root;
};

typedef struct {
    const char *name;
    WVal val;
} WField;

struct WStruct {
    const char *type_name;
    size_t len;
    WField *fields;
    bool has_ref;
};

struct WVariant {
    const char *union_name;
    const char *tag;
    WVal payload;
    bool has_ref;
};

struct WClosure {
    WFnPtr fn;
    size_t env_len;
    WVal *env;
    const char *name;
};

/* Lazy stream: step_fn(state, &out_item, &out_next) -> 1 yield, 0 done, -1 error */
typedef int (*WStreamStepFn)(void *state, WVal *out_item, WStream **out_next, const char **out_err);

struct WStream {
    bool is_action;
    WStreamStepFn step_fn;
    void *state;
};

struct WF64Arr {
    size_t len;
    double *data;
};

struct WBigFloat {
    int sign;
    int64_t exp;
    uint32_t prec;
    uint32_t nlimbs;
    uint32_t *limbs;
};

/* --- Result Helpers --- */
static inline WRes w_ok(WVal v) {
    WRes r;
    r.ok = true;
    r.val = v;
    r.err = NULL;
    return r;
}

static inline WRes w_fail(const char *msg) {
    WRes r;
    r.ok = false;
    r.val.tag = W_UNIT;
    r.val.as.i = 0;
    r.err = msg ? msg : "failure";
    return r;
}

static inline WVal w_unit(void) {
    WVal v;
    v.tag = W_UNIT;
    v.as.i = 0;
    return v;
}

static inline WVal w_bool(bool b) {
    WVal v;
    v.tag = W_BOOL;
    v.as.b = b;
    return v;
}

static inline WVal w_int(int64_t i) {
    WVal v;
    v.tag = W_INT;
    v.as.i = i;
    return v;
}

static inline WVal w_float(double f) {
    WVal v;
    v.tag = W_FLOAT;
    v.as.f = f;
    return v;
}

static inline WVal w_atom(const char *a) {
    WVal v;
    v.tag = W_ATOM;
    v.as.atom = a;
    return v;
}

static inline WVal w_type(const char *name) {
    WVal v;
    v.tag = W_TYPE;
    v.as.type_name = name;
    return v;
}

/* --- Stage B3: Thread-Local Slab + Freelist Arena & Compact 24-bit RC Headers --- */
typedef enum {
    W_OBJ_RAW = 0,
    W_OBJ_STR = 1,
    W_OBJ_TUPLE = 2,
    W_OBJ_LIST = 3,
    W_OBJ_LISTBUF = 4,
    W_OBJ_MAP = 5,
    W_OBJ_FINSET = 6,
    W_OBJ_HAMT = 7,
    W_OBJ_STRUCT = 8,
    W_OBJ_VARIANT = 9,
    W_OBJ_CLOSURE = 10,
    W_OBJ_STREAM = 11,
    W_OBJ_F64ARR = 12,
    W_OBJ_BIGFLOAT = 13
} WObjKind;

#define W_RC_MASK            ((uint64_t)0x00FFFFFFULL)
#define W_RC_IMMORTAL        ((uint32_t)0x00FFFFFFU)
#define W_HDR_FLAGS_SHIFT    24U
#define W_HDR_CLASS_SHIFT    32U
#define W_HDR_KIND_SHIFT     40U
#define W_HDR_TID_SHIFT      48U

#define W_HDR_HOT            ((uint8_t)(1U << 0))
#define W_HDR_SLAB           ((uint8_t)(1U << 1))
#define W_HDR_FREED          ((uint8_t)(1U << 2))
#define W_HDR_PINNED         ((uint8_t)(1U << 3))
#define W_HDR_BORROWED_DATA  ((uint8_t)(1U << 4))
#define W_SLAB_CLASS_LARGE   ((uint8_t)0xFFU)

typedef struct {
    uint64_t meta;
} WObjHdr;

static inline uint64_t w_hdr_pack(uint32_t rc, uint8_t flags, uint8_t size_cls, uint8_t kind, uint16_t tid) {
    return ((uint64_t)(rc & 0x00FFFFFFU))
         | ((uint64_t)flags << W_HDR_FLAGS_SHIFT)
         | ((uint64_t)size_cls << W_HDR_CLASS_SHIFT)
         | ((uint64_t)kind << W_HDR_KIND_SHIFT)
         | ((uint64_t)tid << W_HDR_TID_SHIFT);
}

static inline WObjHdr *w_obj_hdr(void *p) {
    return ((WObjHdr *)p) - 1;
}

static inline const WObjHdr *w_obj_hdr_const(const void *p) {
    return ((const WObjHdr *)p) - 1;
}

static inline uint32_t w_obj_rc(const void *p) {
    return (uint32_t)(w_obj_hdr_const(p)->meta & W_RC_MASK);
}

static inline uint8_t w_obj_flags(const void *p) {
    return (uint8_t)((w_obj_hdr_const(p)->meta >> W_HDR_FLAGS_SHIFT) & 0xFFU);
}

static inline uint8_t w_obj_size_class(const void *p) {
    return (uint8_t)((w_obj_hdr_const(p)->meta >> W_HDR_CLASS_SHIFT) & 0xFFU);
}

static inline WObjKind w_obj_kind(const void *p) {
    return (WObjKind)((w_obj_hdr_const(p)->meta >> W_HDR_KIND_SHIFT) & 0xFFU);
}

static inline uint16_t w_obj_owner_tid(const void *p) {
    return (uint16_t)((w_obj_hdr_const(p)->meta >> W_HDR_TID_SHIFT) & 0xFFFFU);
}

static inline bool w_obj_is_unique(const void *p) {
    if (!p) return false;
    uint64_t m = w_obj_hdr_const(p)->meta;
    uint32_t rc = (uint32_t)(m & W_RC_MASK);
    uint8_t fl = (uint8_t)((m >> W_HDR_FLAGS_SHIFT) & 0xFFU);
    return rc == 1U && ((fl & (W_HDR_PINNED | W_HDR_FREED)) == 0U);
}

static inline bool w_obj_is_hot(const void *p) {
    return p != NULL && ((w_obj_flags(p) & W_HDR_HOT) != 0U);
}

static inline void w_obj_set_hot(void *p) {
    if (!p) return;
    w_obj_hdr(p)->meta |= ((uint64_t)W_HDR_HOT << W_HDR_FLAGS_SHIFT);
}

typedef struct {
    uint64_t slab_allocs;
    uint64_t slab_reuses;
    uint64_t slab_frees;
    uint64_t large_allocs;
    uint64_t large_frees;
    uint64_t slab_pages;
    uint64_t live_objs;
    uint64_t inplace_reuses;
} WHeapStats;

uint16_t w_heap_thread_id(void);
WHeapStats w_heap_get_stats(void);
void w_heap_reset_stats(void);
WRes w_heap_inplace_reuses(WVal unit_arg);
void *w_slab_alloc_obj(size_t payload_size, WObjKind kind, bool hot);
void *w_slab_alloc_raw(size_t n);
void *w_slab_calloc_raw(size_t n);
void w_slab_free_raw(void *p);
void w_rc_inc(WVal v);
void w_rc_dec(WVal v);
bool w_val_is_unique(WVal v);
void *w_slab_try_reuse(WVal v, WObjKind want_kind);
WVal w_variant_new_reuse(WVal dead_var, const char *union_name, const char *tag, WVal payload);

/* --- Runtime Lifecycle --- */
void w_rt_init(int argc, char **argv);
void w_rt_set_cli_args(int argc, char **argv);

/* --- Constructors --- */
WVal w_str_new(const char *s, size_t len);
WVal w_str_cstr(const char *s);
WVal w_tuple_new(size_t n, const WVal *items);
WVal w_pair(WVal a, WVal b);
WVal w_list_new(size_t n, const WVal *items);
WVal w_list_empty(void);
WVal w_struct_new(const char *type_name, size_t n, const char **names, const WVal *vals);
WVal w_variant_new(const char *union_name, const char *tag, WVal payload);
WVal w_closure_new(WFnPtr fn, size_t env_len, const WVal *env, const char *name);
WVal w_closure_new_empty(WFnPtr fn, size_t env_len, const char *name);

/* --- Deref, Equality, Comparison, Arithmetic, Dispatch --- */
WRes w_deref(WVal v);
bool w_eq(WVal a, WVal b);
WRes w_eq_or_fail(WVal a, WVal b);
WRes w_cmp_op(const char *op, WVal a, WVal b, bool as_bool);
WRes w_add(WVal a, WVal b);
WRes w_sub(WVal a, WVal b);
WRes w_neg(WVal a);
WRes w_sub_nat(WVal a, WVal b);
WRes w_assert_nat(WVal v);
WRes w_mul(WVal a, WVal b);
WRes w_div(WVal a, WVal b);
WRes w_pow(WVal a, WVal b);
WRes w_call(WVal fn, WVal arg);
WRes w_fallback(WVal f, WVal g, WVal arg);
WRes w_combine_plus(WVal f, WVal g, WVal arg);
WRes w_field_get(WVal obj, const char *atom);
WRes w_tuple_get(WVal tup, size_t idx);
WRes w_list_cons(WVal head, WVal tail);
WRes w_list_uncons(WVal xs, WVal *out_head, WVal *out_tail);

/* --- Generational Memory Safety, Lifetimes, Regions & Transactions --- */
uint32_t w_new_owner(uint32_t parent_owner, bool is_region);
bool w_owner_outlives(uint32_t outer_owner, uint32_t inner_owner);
WRes w_check_no_escape_from_owner(WVal val, uint32_t closed_owner);
void w_close_owner(uint32_t owner_id);
WRes w_alloc(uint8_t lifetime, uint32_t owner_id, bool has_init, WVal init_val, bool is_ptr);
WRes w_read_ref(WVal ref_val);
WRes w_write_ref(WVal ref_val, WVal val);
WRes w_compound_assign(const char *op, WVal ref_val, WVal rhs);
WRes w_delete_ref(WVal ref_val);
WVal w_is_alive(WVal ref_val);
WVal w_ref_lifetime(WVal ref_val);
WRes w_as_pointer(WVal ref_val);
WRes w_as_assignable(WVal ref_val);
WRes w_with_region(WVal fn, uint32_t parent_owner);
WRes w_region_new(WVal reg_val, bool has_init, WVal init_val, bool is_ptr);

size_t w_tx_begin(void);
void w_tx_commit(size_t mark);
void w_tx_rollback(size_t mark);

/* --- Streams & Iteration --- */
WVal w_stream_from_list(WVal list_val);
WVal w_stream_take_lazy(WVal n_val, WVal src);
WRes w_stream_next(WVal stream_val);
WRes w_stream_is_empty(WVal stream_val);
WRes w_stream_to_list(WVal stream_val);
WRes w_stream_take(WVal n_val, WVal src);
WRes w_for_each(WVal iterable, WVal body_closure);

/* --- Phase 0 Stdlib: String, List, Map, FinSet, IO --- */
WRes w_str_len(WVal s);
WRes w_str_char_at(WVal s, WVal idx);
WRes w_str_slice(WVal s, WVal a, WVal b);
WRes w_str_starts_with(WVal s, WVal pre);
WRes w_str_ends_with(WVal s, WVal suf);
WRes w_str_contains(WVal s, WVal sub);
WRes w_str_index_of(WVal s, WVal sub, WVal start);
WRes w_str_split(WVal s, WVal sep);
WRes w_str_join(WVal sep, WVal xs);
WRes w_str_replace(WVal s, WVal old_s, WVal new_s);
WRes w_str_trim(WVal s);
WRes w_str_char_code(WVal s);
WRes w_str_from_char_code(WVal n);
WRes w_to_string(WVal v);
WRes w_parse_nat(WVal s);
WRes w_parse_int(WVal s);
WRes w_regex_match_at(WVal pat, WVal txt, WVal pos);
WRes w_regex_match_full(WVal pat, WVal txt, WVal pos);

WRes w_list_append(WVal xs, WVal item);
WRes w_list_append_uniq(WVal xs, WVal item);
WRes w_list_concat(WVal a, WVal b);
WRes w_list_reverse(WVal xs);
WRes w_list_slice(WVal xs, WVal a, WVal b);
WRes w_list_zip(WVal a, WVal b);
WRes w_list_contains(WVal xs, WVal item);
WRes w_list_set_at(WVal xs, WVal idx, WVal val);
WRes w_list_set_at_uniq(WVal xs, WVal idx, WVal val);
WRes w_sort_int_pairs(WVal xs);
WRes w_list_at(WVal xs, WVal idx);
WRes w_list_length(WVal xs);
WRes w_list_range(WVal n);
WRes w_list_map(WVal fn, WVal xs);
WRes w_list_filter(WVal fn, WVal xs);
WRes w_list_sum(WVal xs);
WRes w_list_all_true(WVal xs);

/* --- Stage B5: Structured, Contention-Free Binary Fork-Join Parallelism --- */
WRes w_par_map(WVal fn, WVal xs);
WRes w_par_fold(WVal op, WVal init, WVal xs);
WRes w_par_both(WVal f, WVal g);
WRes w_par_range_map(WVal fn, WVal n_val);

WVal w_map_empty(void);
WRes w_map_from_list(WVal xs);
WRes w_map_put(WVal m, WVal k, WVal v);
WRes w_map_put_uniq(WVal m, WVal k, WVal v);
WRes w_map_get(WVal m, WVal k);
WRes w_map_get_or(WVal m, WVal k, WVal def);
WRes w_map_has(WVal m, WVal k);
WRes w_method_has(WVal obj, WVal k);
WRes w_method_remove_uniq(WVal obj, WVal k);
WRes w_map_remove(WVal m, WVal k);
WRes w_map_remove_uniq(WVal m, WVal k);
WRes w_map_size(WVal m);
WRes w_map_keys(WVal m);
WRes w_map_values(WVal m);
WRes w_map_entries(WVal m);

WVal w_finset_empty(void);
WRes w_finset_from_list(WVal xs);
WRes w_finset_add(WVal s, WVal x);
WRes w_finset_add_uniq(WVal s, WVal x);
WRes w_finset_remove(WVal s, WVal x);
WRes w_finset_remove_uniq(WVal s, WVal x);
WRes w_finset_has(WVal s, WVal x);
WRes w_finset_size(WVal s);
WRes w_finset_to_list(WVal s);
WRes w_finset_union(WVal a, WVal b);
WRes w_finset_inter(WVal a, WVal b);
WRes w_finset_diff(WVal a, WVal b);

WRes w_io_path_dirname(WVal p);
WRes w_io_path_join(WVal a, WVal b);
WRes w_io_read_file(WVal p);
WRes w_io_write_file(WVal p, WVal content);
WRes w_io_file_exists(WVal p);
WRes w_io_path_abs(WVal p);
WRes w_io_print(WVal v);
WRes w_io_eprint(WVal v);
WRes w_io_cli_args(WVal unit_arg);
WRes w_io_run_cmd(WVal argv_list);
WRes w_io_read_stdin_line(WVal unit_arg);
WRes w_io_read_stdin_bytes(WVal n_val);
WRes w_io_write_stdout(WVal s_val);
WRes w_io_make_dir(WVal p);
WRes w_io_remove_file(WVal p);
WRes w_io_get_pid(WVal unit_arg);
WRes w_io_which(WVal name);

/* --- Pure Math, Bitwise & Introspection Primitives (for sciw & lit) --- */
WRes w_math_sqrt(WVal x);
WRes w_math_sin(WVal x);
WRes w_math_cos(WVal x);
WRes w_math_tan(WVal x);
WRes w_math_asin(WVal x);
WRes w_math_acos(WVal x);
WRes w_math_atan(WVal x);
WRes w_math_sinh(WVal x);
WRes w_math_cosh(WVal x);
WRes w_math_tanh(WVal x);
WRes w_math_exp(WVal x);
WRes w_math_log(WVal x);
WRes w_math_abs(WVal x);
WRes w_math_atan2(WVal y, WVal x);
WRes w_math_pow(WVal a, WVal b);
WRes w_math_floor(WVal x);
WRes w_math_round(WVal x);
WRes w_math_next_down(WVal x);
WRes w_math_next_up(WVal x);
WRes w_math_is_nan(WVal x);
WRes w_math_is_inf(WVal x);
WRes w_int_to_float(WVal x);
WRes w_float_to_int(WVal x);
WRes w_float_div(WVal a, WVal b);
WRes w_float_format(WVal x);
WRes w_int_mod(WVal a, WVal b);

/* --- Unboxed Contiguous Float64Array & Dense C99 Linear Algebra Kernels --- */
WVal w_f64arr_alloc(size_t n);
WRes w_f64_new(WVal n_val, WVal fill_val);
WRes w_f64_from_list(WVal xs);
WRes w_f64_to_list(WVal arr);
WRes w_f64_len(WVal arr);
WRes w_f64_get(WVal arr, WVal idx);
WRes w_f64_set(WVal arr, WVal idx, WVal val);
WRes w_f64_set_uniq(WVal arr, WVal idx, WVal val);
WRes w_f64_slice(WVal arr, WVal a, WVal b);
WRes w_f64_concat(WVal a, WVal b);
WRes w_f64_sum(WVal xs);
WRes w_f64_add(WVal a, WVal b);
WRes w_f64_sub(WVal a, WVal b);
WRes w_f64_scale(WVal a, WVal s);
WRes w_f64_dot(WVal a, WVal b);
WRes w_f64_norm(WVal a);
WRes w_f64_axpy(WVal alpha, WVal x, WVal y);
WRes w_f64_transpose(WVal a, WVal nr, WVal nc);
WRes w_f64_gemm(WVal arg);
WRes w_f64_gemv(WVal arg);
WRes w_f64_lu_solve(WVal arg);
WRes w_f64_det(WVal a, WVal n_val);
WRes w_f64_inv(WVal a, WVal n_val);
WRes w_f64_cholesky(WVal a, WVal n_val);
WRes w_f64_qr(WVal a, WVal m_val, WVal n_val);
WRes w_f64_sym_eig(WVal a, WVal n_val);
WRes w_f64_svd(WVal a, WVal m_val, WVal n_val);

/* --- Complex Dense C99 Linear Algebra Kernels (paired Float64Arrays re, im) --- */
WRes w_c64_gemm(WVal arg);
WRes w_c64_herm_eig(WVal arg);
WRes w_c64_svd(WVal arg);

/* --- Pure-C99 Arbitrary-Precision BigFloat Arithmetic & Eigensolver --- */
WRes w_bf_from_int(WVal x, WVal prec);
WRes w_bf_from_float(WVal x, WVal prec);
WRes w_bf_from_str(WVal s, WVal prec);
WRes w_bf_to_float(WVal x);
WRes w_bf_to_str(WVal x, WVal digits);
WRes w_bf_prec(WVal x);
WRes w_bf_add(WVal a, WVal b);
WRes w_bf_sub(WVal a, WVal b);
WRes w_bf_mul(WVal a, WVal b);
WRes w_bf_div(WVal a, WVal b);
WRes w_bf_neg(WVal a);
WRes w_bf_abs(WVal a);
WRes w_bf_cmp(WVal a, WVal b);
WRes w_bf_sqrt(WVal a);
WRes w_bf_exp(WVal a);
WRes w_bf_log(WVal a);
WRes w_bf_sin(WVal a);
WRes w_bf_cos(WVal a);
WRes w_bf_pow(WVal a, WVal b);
WRes w_bf_pi(WVal prec);
WRes w_bf_sym_eig(WVal a_list, WVal n_val, WVal prec_val);
WRes w_bf_solve(WVal arg);

WRes w_bit_and(WVal a, WVal b);
WRes w_bit_or(WVal a, WVal b);
WRes w_bit_xor(WVal a, WVal b);
WRes w_bit_shl(WVal a, WVal b);
WRes w_bit_shr(WVal a, WVal b);
WRes w_bit_popcount(WVal a);

WRes w_val_tag(WVal x);
WRes w_tuple_to_list(WVal x);
WRes w_struct_fields(WVal x);
WRes w_combine_closures(WVal f, WVal g);

/* --- Display --- */
void w_fprint_val(FILE *fp, WVal v);

#ifdef __cplusplus
}
#endif

#endif /* WOMBAT_RT_H */
