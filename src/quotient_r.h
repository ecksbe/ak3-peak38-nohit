/* Exact append-only bucket-address quotient set. Immutable published entries
 * permit read-only duplicate checks. New insertions lock the home bucket,
 * then use atomic full-key overflow insertion. No deletions/fingerprints. */
typedef struct {
    unsigned char *b; u64 *overflow; u64 nb, oslots, omask, mask, count, ocount;
    int bits, width, cap, batched; size_t stride;
    uint8_t *dm; u64 dmslots;   /* opusx ox14r: 2-bit (depth mod 3) + 1 per entry slot, 0 = unset; slot = bucket*cap + position, then nb*cap + overflow index */
} qdict;
static void qfatal(const char *s) { fprintf(stderr, "FATAL quotient: %s; NO CLAIM\n", s); fflush(stderr); _exit(6); }
static inline u64 hmix(u64 k) { k ^= k >> 33; k *= 0xff51afd7ed558ccdULL; k ^= k >> 33; k *= 0xc4ceb9fe1a85ec53ULL; k ^= k >> 33; return k; }
static inline u64 qperm(const qdict *d, u64 x) {
    x ^= x >> 33; x = (x * 0xff51afd7ed558ccdULL) & d->mask;
    x ^= x >> 33; x = (x * 0xc4ceb9fe1a85ec53ULL) & d->mask;
    return (x ^ (x >> 33)) & d->mask;
}
static inline u64 qunperm(const qdict *d, u64 x) {
    x ^= x >> 33; x = (x * 0x9cb4b2f8129337dbULL) & d->mask;
    x ^= x >> 33; x = (x * 0x4f74430c22a54005ULL) & d->mask;
    return (x ^ (x >> 33)) & d->mask;
}
static void *qalloc(size_t bytes) {
    void *p = mmap(NULL, bytes, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) qfatal("allocation failed");
    madvise(p, bytes, MADV_HUGEPAGE); return p;
}
static void qinit(qdict *d, int bits, int cap, int olg) {
    if (bits < 0 || bits > 32 || (cap != 1 && cap != 31 && cap != 63) || olg < 2 || olg > 38) qfatal("invalid layout");
    memset(d, 0, sizeof *d); d->bits = bits; d->width = bits + 32; d->cap = cap;
    d->mask = d->width == 64 ? UINT64_MAX : (1ULL << d->width)-1;
    d->nb = 1ULL << bits; d->stride = (size_t)(cap+1)*4;
    d->oslots = 1ULL << olg; d->omask = d->oslots-1;
    d->b = qalloc(d->nb*d->stride); d->overflow = qalloc(d->oslots*8);
}
/* opusx P15p: --prefault writes one byte per 2 MiB of the bucket array before the search, so the kernel backs it with transparent
   huge pages. Without it the first touch of a region is often a read, which maps the huge zero page, and the later write splits that
   into 4 KiB pages (kernel 5.15). Each write stores 0 into a bucket header that is already 0, so the table is unchanged. */
typedef struct { unsigned char *p; size_t bytes; int t, n; } qpfarg;
static void *qprefault_w(void *v) { qpfarg *a = v; for (size_t o = (size_t)a->t << 21; o < a->bytes; o += (size_t)a->n << 21) ((volatile unsigned char *)a->p)[o] = 0; return NULL; }
static void qprefault(qdict *d, int nth) {
    if (nth < 1) nth = 1;
    if (nth > 256) nth = 256;
    pthread_t th[256]; qpfarg a[256]; size_t bytes = d->nb*d->stride;
    for (int i = 0; i < nth; i++) { a[i] = (qpfarg){d->b, bytes, i, nth}; if (pthread_create(&th[i], NULL, qprefault_w, &a[i])) qfatal("prefault thread"); }
    for (int i = 0; i < nth; i++) if (pthread_join(th[i], NULL)) qfatal("prefault join");
}
/* opusx P15p: --prefetch D issues a read prefetch for the home bucket of the neighbour D places ahead (a hint only). */
static inline void qprefetch(const qdict *d, u64 key) { if (key && key <= d->mask) { u64 h = qperm(d, key); __builtin_prefetch(d->b + (h >> 32)*d->stride, 0, 3); } }
/* opusx ox14r: the dm side array (zeroed anonymous pages on demand; entries never move, so a slot index is fixed at insertion) */
static void qdm_init(qdict *d) {
    d->dmslots = d->nb*(u64)d->cap + d->oslots;
    size_t bytes = (size_t)((d->dmslots + 3) / 4);
    void *p = mmap(NULL, bytes, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) qfatal("dm allocation failed");
    madvise(p, bytes, MADV_HUGEPAGE); d->dm = p;
}
static inline void qdm_set(qdict *d, u64 slot, int code) {
    if (slot >= d->dmslots) qfatal("dm slot outside the array");
    __atomic_fetch_or(&d->dm[slot >> 2], (uint8_t)(code << (2 * (slot & 3))), __ATOMIC_RELAXED);
}
static inline int qdm_slot_get(const qdict *d, u64 slot) { return (d->dm[slot >> 2] >> (2 * (slot & 3))) & 3; }
static void qfree(qdict *d) { munmap(d->b, d->nb*d->stride); munmap(d->overflow, d->oslots*8); if (d->dm) munmap(d->dm, (size_t)((d->dmslots + 3) / 4)); memset(d,0,sizeof *d); }
static inline unsigned qlock(u32 *p) {
    for (;;) {
        u32 v = __atomic_load_n(p, __ATOMIC_RELAXED);
        if (!(v & 0x80000000U) && __atomic_compare_exchange_n(p, &v, v|0x80000000U, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return v;
        _mm_pause();
    }
}
static inline int qoverflow_s(qdict *d, u64 key, int insert, u64 *slot) {   /* opusx ox14r: *slot = overflow index when found or inserted */
    u64 i = hmix(key)&d->omask;
    for (u64 probes=0; probes<d->oslots; probes++, i=(i+1)&d->omask) {
        u64 cur = __atomic_load_n(&d->overflow[i], __ATOMIC_ACQUIRE);
        if (cur == key) { *slot = i; return 0; }
        if (!cur) {
            if (!insert) return -1;
            if (__atomic_load_n(&d->ocount,__ATOMIC_RELAXED) >= d->oslots*4/5) qfatal("overflow load limit");
            if (__atomic_compare_exchange_n(&d->overflow[i], &cur, key, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
                if (__atomic_add_fetch(&d->ocount,1,__ATOMIC_RELAXED) > d->oslots*4/5) qfatal("overflow load limit race");
                *slot = i; return 1;
            }
            if (cur == key) { *slot = i; return 0; }
        }
    }
    qfatal("overflow exhausted bounded probes"); return -1;
}
static inline int qcontains(const u32 *p, u32 rem, unsigned n) {
    unsigned j=0;
#ifdef __AVX2__
    __m256i needle=_mm256_set1_epi32((int)rem);
    for(;j+8<=n;j+=8) {
        __m256i values=_mm256_loadu_si256((const __m256i *)(p+j+1));
        if(_mm256_movemask_epi8(_mm256_cmpeq_epi32(needle,values))) return 1;
    }
#endif
    for (;j<n;j++) if (p[j+1] == rem) return 1;
    return 0;
}
/* 1 new, 0 existing, -1 absent (lookup only). The acquire count exposes only
 * immutable entries published by an earlier release. A locked header carries
 * the previous count, so it cannot expose the entry currently being appended.
 * An optimistic miss is always rechecked after acquiring the insertion lock. */
static inline int qoverflow(qdict *d, u64 key, int insert) { u64 s; return qoverflow_s(d, key, insert, &s); }
/* opusx ox14r: dmc = 0 (no dm write) or the (depth mod 3) + 1 code stored for a new key; qop = qop_dm with dmc 0 (Sol's behaviour) */
static inline int qop_dm(qdict *d, u64 key, int insert, int dmc) {
    if (!key || key > d->mask) qfatal("key outside checked permutation domain");
    u64 h=qperm(d,key); u32 rem=(u32)h;
    u32 *p=(u32 *)(d->b+(h>>32)*d->stride);
    unsigned n=__atomic_load_n(p,__ATOMIC_ACQUIRE)&0x7fffffffU;
    if (n > (unsigned)d->cap) qfatal("corrupt bucket count");
    if(qcontains(p,rem,n)) return 0;
    if(n==(unsigned)d->cap && qoverflow(d,key,0)==0) return 0;
    if(!insert) return -1;
    n=qlock(p);
    if (n > (unsigned)d->cap) qfatal("corrupt locked bucket count");
    if(qcontains(p,rem,n)) { __atomic_store_n(p,n,__ATOMIC_RELEASE); return 0; }
    int r=-1;
    if (n < (unsigned)d->cap) { if (insert) { p[++n]=rem; r=1; if (dmc) qdm_set(d, (h>>32)*(u64)d->cap + (n-1), dmc); } }
    else { u64 s=0; r=qoverflow_s(d,key,insert,&s); if (r==1 && dmc) qdm_set(d, d->nb*(u64)d->cap + s, dmc); }
    if (r==1 && !d->batched) __atomic_add_fetch(&d->count,1,__ATOMIC_RELAXED);
    __atomic_store_n(p,n,__ATOMIC_RELEASE); return r;
}
static inline int qop(qdict *d, u64 key, int insert) { return qop_dm(d, key, insert, 0); }
/* opusx ox14r: the dm code of key (1..3), 0 = present without a code, -1 = absent. Independent of the insert path's slot arithmetic
   except for the layout itself: a fresh scalar scan of the home bucket, then the overflow probe. Quiescent or read-only use. */
static int qdm_get(const qdict *d, u64 key) {
    if (!key || key > d->mask) return -1;
    u64 h=qperm(d,key); u32 rem=(u32)h; u64 bk=h>>32;
    const u32 *p=(const u32 *)(d->b+bk*d->stride);
    unsigned n=__atomic_load_n(p,__ATOMIC_ACQUIRE)&0x7fffffffU;
    if (n > (unsigned)d->cap) qfatal("corrupt bucket count (dm lookup)");
    for (unsigned j=0;j<n;j++) if (p[j+1]==rem) return d->dm ? qdm_slot_get(d, bk*(u64)d->cap + j) : 0;
    if (n < (unsigned)d->cap) return -1;
    u64 i = hmix(key)&d->omask;
    for (u64 probes=0; probes<d->oslots; probes++, i=(i+1)&d->omask) {
        u64 cur = __atomic_load_n(&d->overflow[i], __ATOMIC_ACQUIRE);
        if (cur == key) return d->dm ? qdm_slot_get(d, d->nb*(u64)d->cap + i) : 0;
        if (!cur) return -1;
    }
    return -1;
}
typedef void (*qvisit)(u64 key, void *ctx);
/* Quiescent enumeration only; frontiers retain full keys while workers run. */
static void qeach(const qdict *d, qvisit f, void *ctx) {
    u64 got=0;
    for (u64 i=0;i<d->nb;i++) {
        u32 *p=(u32 *)(d->b+i*d->stride); unsigned n=*p;
        if (n > (unsigned)d->cap) qfatal("enumeration while locked/corrupt");
        for (unsigned j=0;j<n;j++) { u64 k=qunperm(d,(i<<32)|p[j+1]); if (!k) qfatal("zero reconstructed key"); f(k,ctx); got++; }
    }
    for (u64 i=0;i<d->oslots;i++) if (d->overflow[i]) { f(d->overflow[i],ctx); got++; }
    if (got != d->count) qfatal("enumeration count mismatch");
}
