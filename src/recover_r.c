/* opusx ox14r: route rebuild for ox14 from the dm side array, plus the literal stitcher (ported from opusx ox13r / P13r; words are the
   engine's 128-bit `word`, totals <= MAXH = 38). Chain: target class back to the start class through neighbours whose dm code is one
   level closer (the class graph is symmetric, BFS neighbours of a depth-d class lie at d-1, d, d+1, and those residues mod 3 differ).
   Stitch: each class edge K -> Knext is realised from the current literal state by literal atoms (reductions, inversion, rotations,
   extensions, then the one product), every step checked by exact words and then by the canonical key; intermediate totals stay
   <= max(start total, bound). The end state (class of (x, y)) is fixed to the literal target (x, y) by a small literal BFS. The engine
   replays its own atoms; the claim still needs the independent verifier_core replay. */
typedef struct { int *a; size_t n, cap; } ivec;
static void ipush(ivec *v, int x) { if (v->n == v->cap) { v->cap = v->cap ? v->cap * 2 : 256; v->a = xrealloc(v->a, v->cap * sizeof(int)); } v->a[v->n++] = x; }
static inline int wred_n(word a, int na, word b, int nb) { int k = 0; while (k < na && k < nb && (int)((a >> (2 * k)) & 3) == 3 - (int)((b >> (2 * (nb - 1 - k))) & 3)) k++; return na + nb - 2 * k; }
/* real-state atoms (verifier core apply_move, ac-r2-v1): 0/1 invert r0/r1; 2: r0 r1, 3: r0 r1^-1, 4: r1 r0, 5: r1 r0^-1; 6..9 / 10..13: g r g^-1 */
static const int GENC[4] = {2, 1, 3, 0};   /* conjugator letters 1,-1,2,-2 as codes */
static inline int gen_index(int code) { for (int i = 0; i < 4; i++) if (GENC[i] == code) return i; return -1; }
static void apply_atom(word *w0, int *n0, word *w1, int *n1, int m) {
    int nr;
    switch (m) {
    case 0: *w0 = winv(*w0, *n0); break;
    case 1: *w1 = winv(*w1, *n1); break;
    /* a product with > MAXW letters is over-bound (w = 0, n = its length); callers skip n > MAXW */
    case 2: { word b = *w1; int r = wred_n(*w0, *n0, b, *n1); if (r > MAXW) { *w0 = 0; *n0 = r; break; } *w0 = wreduce(*w0, *n0, b, *n1, &nr); *n0 = nr; break; }
    case 3: { word b = winv(*w1, *n1); int r = wred_n(*w0, *n0, b, *n1); if (r > MAXW) { *w0 = 0; *n0 = r; break; } *w0 = wreduce(*w0, *n0, b, *n1, &nr); *n0 = nr; break; }
    case 4: { word b = *w0; int r = wred_n(*w1, *n1, b, *n0); if (r > MAXW) { *w1 = 0; *n1 = r; break; } *w1 = wreduce(*w1, *n1, b, *n0, &nr); *n1 = nr; break; }
    case 5: { word b = winv(*w0, *n0); int r = wred_n(*w1, *n1, b, *n0); if (r > MAXW) { *w1 = 0; *n1 = r; break; } *w1 = wreduce(*w1, *n1, b, *n0, &nr); *n1 = nr; break; }
    default: {
        int g = GENC[(m - 6) % 4];
        word *w = m < 10 ? w0 : w1; int *n = m < 10 ? n0 : n1;
        if (*n + 2 > MAXW) {   /* never form a transient of > MAXW letters */
            int lc = *n && wfirst(*w, *n) == 3 - g, rc = *n && wlast(*w) == g;
            if (!lc && !rc) { *w = 0; *n += 2; break; }   /* g w g^-1 is reduced and over-bound: callers skip n > MAXW */
            if (!lc) { word t = wreduce(*w, *n, (word)(3 - g), 1, &nr); int n2; *w = wreduce((word)g, 1, t, nr, &n2); *n = n2; break; }
        }
        word t = wreduce((word)g, 1, *w, *n, &nr); int n2;
        t = wreduce(t, nr, (word)(3 - g), 1, &n2);
        *w = t; *n = n2;
    }
    }
}
typedef struct { word w[2]; int n[2]; } lstate;
static void ls_apply(lstate *s, int m, ivec *path, int *peak) {
    apply_atom(&s->w[0], &s->n[0], &s->w[1], &s->n[1], m);
    if (s->n[0] > MAXW || s->n[1] > MAXW) die_overflow("lit-over-MAXW", s->n[0], s->n[1]);
    if (path) ipush(path, m);
    if (peak && s->n[0] + s->n[1] > *peak) *peak = s->n[0] + s->n[1];
}
static inline int conj_atom(int rel, int g) { return (rel ? 10 : 6) + gen_index(g); }   /* w -> g w g^-1 */
static inline word w_rotl(word w, int n, int k) { if (!n || !k) return w; return ((w << (2 * k)) | (w >> (2 * (n - k)))) & M2(n); }
static void lit_reduce(lstate *s, int rel, ivec *path, int *peak) {
    for (;;) {
        word w = s->w[rel]; int n = s->n[rel];
        if (n < 2 || wfirst(w, n) != 3 - wlast(w)) break;
        ls_apply(s, conj_atom(rel, 3 - wfirst(w, n)), path, peak);   /* g = first^-1 = last: both ends cancel */
    }
}
static int lit_align(lstate *s, int rel, word core, int cn, ivec *path, int *peak) {   /* cyclically reduced -> exactly core; 0 ok */
    int n = s->n[rel];
    if (n != cn) return -1;
    if (n <= 1) { if (s->w[rel] != core) ls_apply(s, rel, path, peak); return s->w[rel] == core ? 0 : -2; }
    int k = -1;
    for (int t = 0; t < n && k < 0; t++) if (w_rotl(s->w[rel], n, t) == core) k = t;
    if (k < 0) { ls_apply(s, rel, path, peak); for (int t = 0; t < n && k < 0; t++) if (w_rotl(s->w[rel], n, t) == core) k = t; }
    if (k < 0) return -2;
    if (k <= n - k) for (int t = 0; t < k; t++) ls_apply(s, conj_atom(rel, 3 - wfirst(s->w[rel], n)), path, peak);   /* rotate left */
    else for (int t = 0; t < n - k; t++) ls_apply(s, conj_atom(rel, wlast(s->w[rel])), path, peak);                 /* rotate right */
    return s->w[rel] == core ? 0 : -3;
}
static void lit_extend(lstate *s, int rel, word c, int nc, int vl, ivec *path, int *peak) {   /* core -> v core v^-1 (|v| = vl) */
    for (int t = vl - 1; t >= 0; t--) ls_apply(s, conj_atom(rel, (int)((c >> (2 * (nc - 1 - t))) & 3)), path, peak);
}
/* the member pair whose product has key Knext, by definition (wred_n / wreduce), in rows [i0,i1) and first-row columns [j0, j1) */
static int lit_find_slow(exctx *x, scratch *sc, u64 Knext, size_t i0, size_t i1, u64 j0, u64 j1, size_t *ia, size_t *jb, int *typ) {
    int h = x->h;
    cc_reset(sc);
    for (size_t i = i0; i < i1; i++) {
        int la = x->CA.n[i]; if (la > h) break;
        word a = x->CA.w[i];
        u64 jl = x->cble[h - la]; if (jl > j1) jl = j1;
        for (u64 j = i == i0 ? j0 : 0; j < jl; j++) {
            word b = x->CB.w[j]; int lb = x->CB.n[j];
            for (int t = 1; t <= 2; t++) {
                int lc = t == 1 ? wred_n(a, la, b, lb) : wred_n(b, lb, a, la);
                if ((t == 1 ? lc + lb : la + lc) > h || lc > MAXW) continue;
                word c = t == 1 ? wreduce(a, la, b, lb, &lc) : wreduce(b, lb, a, la, &lc);
                c = wcyc(c, &lc);
                int fresh; cce *e = cc_get(sc, cm_id(c, lc), &fresh);
                u64 *slot = t == 1 ? &e->e1 : &e->e2;
                if (!*slot) { cw cn[8]; cm_all(c, lc, cn); *slot = t == 1 ? pairkey(cn, x->cb) : pairkey(x->ca, cn); }
                if (*slot == Knext) { *ia = i; *jb = j; *typ = t; return 0; }
            }
        }
    }
    return -8;
}
static int lit_find(exctx *x, scratch *sc, u64 Knext, size_t *ia, size_t *jb, int *typ) {
    int h = x->h; const u64 W = 1ULL << 16;
    size_t i = 0, n = x->CA.len;
    while (i < n && x->CA.n[i] <= h) {
        u64 p = x->cble[h - x->CA.n[i]];
        if (p > W) {
            for (u64 j = 0; j < p; j += W) {
                u64 je = j + W < p ? j + W : p;
                emit_reset(sc); expand_range(x, i, i + 1, j, je, sc, NULL);
                for (size_t q = 0; q < sc->out.n; q++) if (sc->out.a[q] == Knext) return lit_find_slow(x, sc, Knext, i, i + 1, j, je, ia, jb, typ);
            }
            i++; continue;
        }
        size_t i0 = i; u64 acc = 0;
        while (i < n && x->CA.n[i] <= h && acc + x->cble[h - x->CA.n[i]] <= W) { acc += x->cble[h - x->CA.n[i]]; i++; }
        emit_reset(sc); expand_range(x, i0, i, 0, UINT64_MAX, sc, NULL);
        for (size_t q = 0; q < sc->out.n; q++) if (sc->out.a[q] == Knext) return lit_find_slow(x, sc, Knext, i0, i, 0, UINT64_MAX, ia, jb, typ);
    }
    return -3;
}
static void ex_prep_w(exctx *x, int h);
static int lit_step(lstate *s, u64 K, u64 Knext, int h, exctx *x, scratch *sc, ivec *path, int *peak) {
    int n0 = s->n[0], n1 = s->n[1];
    word X0 = wcyc(s->w[0], &n0), X1 = wcyc(s->w[1], &n1);
    if (canon_state(X0, n0, X1, n1) != K) return -1;
    if (n0 + n1 > h) return -2;
    x->A = X0; x->na = n0; x->B = X1; x->nb = n1; ex_prep_w(x, h);
    size_t i, j; int typ;
    { int rc = lit_find(x, sc, Knext, &i, &j, &typ); if (rc) return rc; }
    word a = x->CA.w[i], b = x->CB.w[j]; int la = x->CA.n[i], lb = x->CB.n[j];
    int ka = la, kb = lb; word ca = wcyc(a, &ka), cb = wcyc(b, &kb);
    lit_reduce(s, 0, path, peak); lit_reduce(s, 1, path, peak);
    if (lit_align(s, 0, ca, ka, path, peak) || lit_align(s, 1, cb, kb, path, peak)) return -4;
    lit_extend(s, 0, a, la, (la - ka) / 2, path, peak); lit_extend(s, 1, b, lb, (lb - kb) / 2, path, peak);
    if (s->w[0] != a || s->n[0] != la || s->w[1] != b || s->n[1] != lb) return -5;
    ls_apply(s, typ == 1 ? 2 : 4, path, peak);
    if (s->n[0] + s->n[1] > h) return -6;
    if (canon_state(s->w[0], s->n[0], s->w[1], s->n[1]) != Knext) return -7;
    return 0;
}
static int replay_lit(word w0, int n0, word w1, int n1, const ivec *p, word t0, int m0, word t1, int m1, int *peak) {
    lstate s = {{w0, w1}, {n0, n1}}; int pk = n0 + n1;
    for (size_t i = 0; i < p->n; i++) {
        if (p->a[i] < 0 || p->a[i] > 13) return -2;
        apply_atom(&s.w[0], &s.n[0], &s.w[1], &s.n[1], p->a[i]);
        if (s.n[0] > MAXW || s.n[1] > MAXW) return -3;
        if (s.n[0] + s.n[1] > pk) pk = s.n[0] + s.n[1];
    }
    *peak = pk;
    return (s.w[0] == t0 && s.n[0] == m0 && s.w[1] == t1 && s.n[1] == m1) ? 0 : -1;
}
/* key chain K -> K0 by dm codes, streamed in chunks of <= 2^16 member pairs, stopping at the first neighbour one level closer */
static int key_chain_dm(const qdict *d, int h, u64 K, u64 K0, vec *chain, exctx *ex, scratch *sc, u64 maxlen) {
    chain->n = 0; vpush(chain, K);
    while (K != K0) {
        int c = qdm_get(d, K); if (c <= 0) return -1;
        int want = (c + 1) % 3 + 1;   /* code of depth - 1 */
        ex_prep(ex, K, h);
        u64 P = 0; int ok = 0; const u64 W = 1ULL << 16;
        size_t i = 0, n = ex->CA.len;
        while (!ok && i < n && ex->CA.n[i] <= h) {
            u64 p = ex->cble[h - ex->CA.n[i]];
            if (p > W) {
                for (u64 j = 0; j < p && !ok; j += W) {
                    emit_reset(sc); expand_range(ex, i, i + 1, j, j + W < p ? j + W : p, sc, NULL);
                    for (size_t q = 0; q < sc->out.n; q++) if (qdm_get(d, sc->out.a[q]) == want) { P = sc->out.a[q]; ok = 1; break; }
                }
                i++; continue;
            }
            size_t i0 = i; u64 acc = 0;
            while (i < n && ex->CA.n[i] <= h && acc + ex->cble[h - ex->CA.n[i]] <= W) { acc += ex->cble[h - ex->CA.n[i]]; i++; }
            emit_reset(sc); expand_range(ex, i0, i, 0, UINT64_MAX, sc, NULL);
            for (size_t q = 0; q < sc->out.n; q++) if (qdm_get(d, sc->out.a[q]) == want) { P = sc->out.a[q]; ok = 1; break; }
        }
        if (!ok) return -2;
        K = P; vpush(chain, K);
        if (chain->n > maxlen) return -3;
    }
    return 0;
}
/* small literal BFS (totals <= B, no empty relator) from s to exactly (x, y); appends atoms. 0 ok */
static inline u64 fx_code(const lstate *s) { return (1ULL << 63) | ((u64)s->n[0] << 40) | ((u64)s->n[1] << 36) | ((u64)s->w[0] << 18) | (u64)s->w[1]; }
static int final_fix(lstate *s, int B, ivec *path, int *peak) {
    if (B > 8) return -1;
    const u64 HS = 1ULL << 21; u64 *hk = xcalloc(HS, 8); u32 *hv = xcalloc(HS, 4);
    size_t cap = 1 << 20, n = 0, head = 0; lstate *q = xmalloc(cap * sizeof *q); u32 *par = xmalloc(cap * 4); uint8_t *mv = xmalloc(cap);
    #define FX_ADD(st, pp, mm) do { u64 c_ = fx_code(&(st)), j_ = hmix(c_) & (HS - 1); int dup_ = 0; \
        while (hk[j_]) { if (hk[j_] == c_) { dup_ = 1; break; } j_ = (j_ + 1) & (HS - 1); } \
        if (!dup_) { if (n == cap) { free(hk); free(hv); free(q); free(par); free(mv); return -2; } hk[j_] = c_; hv[j_] = (u32)n; q[n] = (st); par[n] = (pp); mv[n] = (uint8_t)(mm); n++; } } while (0)
    FX_ADD(*s, 0, 255);
    long found = -1;
    while (head < n && found < 0) {
        lstate u = q[head];
        if (u.n[0] == 1 && u.w[0] == 2 && u.n[1] == 1 && u.w[1] == 3) { found = (long)head; break; }
        for (int m = 0; m < 14; m++) {
            lstate v = u; apply_atom(&v.w[0], &v.n[0], &v.w[1], &v.n[1], m);
            if (v.n[0] > 8 || v.n[1] > 8 || v.n[0] + v.n[1] > B || !v.n[0] || !v.n[1]) continue;
            FX_ADD(v, (u32)head, m);
        }
        head++;
    }
    #undef FX_ADD
    int rc = -3;
    if (found >= 0) {
        int tmp[64]; int k = 0; long i = found;
        while (i != 0 && k < 64) { tmp[k++] = mv[i]; i = par[i]; }
        if (i == 0) { for (int t = k - 1; t >= 0; t--) ls_apply(s, tmp[t], path, peak); rc = 0; }
    }
    free(hk); free(hv); free(q); free(par); free(mv);
    return rc;
}
static double REC_SECONDS;
/* start literal (x, y words), K0 its class, KT the target class (depth D). On success: path (atoms) and *pk (own replay peak). */
static int recover_route(const qdict *d, word x, int nx, word y, int ny, int h, u64 K0, u64 KT, int D, ivec *path, int *pk, char *err, size_t errn) {
    double t0 = now_s();
    exctx ex; memset(&ex, 0, sizeof ex); scratch sc; scratch_init(&sc); vec ch = {0};
    int rc = key_chain_dm(d, h, KT, K0, &ch, &ex, &sc, (u64)D + 1);
    if (rc) { snprintf(err, errn, "dm key chain failed (%d) after %zu keys", rc, ch.n); goto out; }
    if (ch.n != (size_t)D + 1) { snprintf(err, errn, "dm key chain has %zu keys, expected %d", ch.n, D + 1); rc = -10; goto out; }
    lstate s = {{x, y}, {nx, ny}}; path->n = 0; *pk = nx + ny;
    for (size_t i = ch.n - 1; i > 0; i--) {
        rc = lit_step(&s, ch.a[i], ch.a[i - 1], h, &ex, &sc, path, pk);
        if (rc) { snprintf(err, errn, "literal step %zu/%zu failed (%d)", ch.n - 1 - i, ch.n - 1, rc); goto out; }
    }
    lit_reduce(&s, 0, path, pk); lit_reduce(&s, 1, path, pk);
    if (s.n[0] + s.n[1] != 2) { snprintf(err, errn, "end state total %d (target class expected)", s.n[0] + s.n[1]); rc = -11; goto out; }
    rc = -12;
    for (int B = 4; B <= 8 && rc; B += 2) { size_t p0 = path->n; lstate s2 = s; int pk2 = *pk; rc = final_fix(&s2, B, path, &pk2); if (!rc) { s = s2; *pk = pk2; } else path->n = p0; }
    if (rc) { snprintf(err, errn, "final fix to (x,y) failed"); goto out; }
    int p2;
    if (replay_lit(x, nx, y, ny, path, 2, 1, 3, 1, &p2)) { snprintf(err, errn, "own literal replay does not end at (x,y)"); rc = -13; goto out; }
    if (p2 != *pk || p2 > (nx + ny > h ? nx + ny : h)) { snprintf(err, errn, "own replay peak %d (stitch %d, bound %d)", p2, *pk, h); rc = -14; goto out; }
    snprintf(err, errn, "chain %zu edges", ch.n - 1); rc = 0;
out:
    free(ch.a); scratch_free(&sc); ex_free(&ex); REC_SECONDS = now_s() - t0;
    return rc;
}
/* --lit-test N H SEED [SPREAD]: random class edges at bound H stitched from random relabeled / swapped / conjugated literal members */
static int LT_SPREAD = 14;
static inline u64 lt_rnd(u64 *x) { *x ^= *x << 13; *x ^= *x >> 7; *x ^= *x << 17; return *x; }
static word lt_word(u64 *rs, int n) { word w = 0; int prev = -1; for (int i = 0; i < n; i++) { int c; do c = (int)(lt_rnd(rs) & 3); while (prev >= 0 && c == 3 - prev); w = (w << 2) | (word)c; prev = c; } return w; }
static word lt_relabel(word w, int n, int m) {
    word r = 0;
    for (int i = n - 1; i >= 0; i--) {
        int c = (int)((w >> (2 * i)) & 3), gx = (c == 1 || c == 2), pos = (c == 2 || c == 3);
        if (gx ? (m & 2) : (m & 4)) pos = !pos;
        if (m & 1) gx = !gx;
        r = (r << 2) | (word)(gx ? (pos ? 2 : 1) : (pos ? 3 : 0));
    }
    return r;
}
static void lt_shuffle(lstate *s, u64 *rs, int h, int steps) {
    for (int k = 0; k < steps; k++) {
        int m = (int)(lt_rnd(rs) % 10); m = m < 2 ? m : m + 4;
        lstate t = *s; apply_atom(&t.w[0], &t.n[0], &t.w[1], &t.n[1], m);
        if (t.n[0] + t.n[1] <= h && t.n[0] <= MAXW && t.n[1] <= MAXW) *s = t;
    }
}
static int lit_test(long n, int h, u64 seed) {
    if (h < 4 || h > MAXH) { fprintf(stderr, "lit-test: H in 4..%d\n", MAXH); return 2; }
    u64 rs = seed | 1; exctx ex; memset(&ex, 0, sizeof ex); scratch sc; scratch_init(&sc);
    long pass = 0, fail = 0, skip = 0; int maxpk = 0, maxw = 0; size_t maxpath = 0; double t0 = now_s(), maxcs = 0;
    for (long t = 0; t < n; t++) {
        int tot = h - (int)(lt_rnd(&rs) % (u64)LT_SPREAD); if (tot < 2) tot = 2;
        int n0 = 1 + (int)(lt_rnd(&rs) % (u64)(tot - 1)), n1 = tot - n0;
        lstate u = {{lt_word(&rs, n0), lt_word(&rs, n1)}, {n0, n1}};
        u64 K = canon_state(u.w[0], u.n[0], u.w[1], u.n[1]);
        u64 Kn = 0; int got = 0;
        for (int tr = 0; tr < 64 && !got; tr++) {
            lstate m = u; lt_shuffle(&m, &rs, h, (int)(lt_rnd(&rs) % 24));
            int a = 2 + (int)(lt_rnd(&rs) % 4);
            int r = a < 4 ? wred_n(m.w[0], m.n[0], a == 2 ? m.w[1] : winv(m.w[1], m.n[1]), m.n[1]) + m.n[1]
                          : wred_n(m.w[1], m.n[1], a == 4 ? m.w[0] : winv(m.w[0], m.n[0]), m.n[0]) + m.n[0];
            if (r > h) continue;
            apply_atom(&m.w[0], &m.n[0], &m.w[1], &m.n[1], a);
            if (!m.n[0] || !m.n[1]) continue;
            Kn = canon_state(m.w[0], m.n[0], m.w[1], m.n[1]);
            if (Kn != K) got = 1;
        }
        if (!got) { skip++; continue; }
        int rl = (int)(lt_rnd(&rs) & 7), sw = (int)(lt_rnd(&rs) & 1);
        lstate s = {{lt_relabel(u.w[sw], u.n[sw], rl), lt_relabel(u.w[!sw], u.n[!sw], rl)}, {u.n[sw], u.n[!sw]}};
        lt_shuffle(&s, &rs, h, (int)(lt_rnd(&rs) % 24));
        lstate s0 = s; int st = s.n[0] + s.n[1], pk = st; ivec path = {0};
        double tc = now_s();
        int rc = lit_step(&s, K, Kn, h, &ex, &sc, &path, &pk);
        tc = now_s() - tc; if (tc > maxcs) maxcs = tc;
        int ok = rc == 0;
        if (ok) {
            lstate q = s0; int p2 = st;
            for (size_t i = 0; i < path.n; i++) { apply_atom(&q.w[0], &q.n[0], &q.w[1], &q.n[1], path.a[i]); if (q.n[0] + q.n[1] > p2) p2 = q.n[0] + q.n[1]; if (q.n[0] > maxw) maxw = q.n[0]; if (q.n[1] > maxw) maxw = q.n[1]; }
            if (canon_state(q.w[0], q.n[0], q.w[1], q.n[1]) != Kn || p2 > (st > h ? st : h) || p2 != pk) ok = 0;
            if (p2 > maxpk) maxpk = p2;
            if (path.n > maxpath) maxpath = path.n;
        }
        if (ok) pass++;
        else { fail++; if (fail <= 5) { char a0[90], a1[90]; fmt_word(s0.w[0], s0.n[0], a0); fmt_word(s0.w[1], s0.n[1], a1); printf("lit-test FAIL case %ld rc %d start %s %s\n", t, rc, a0, a1); } }
        free(path.a);
    }
    printf("lit-test: h %d cases %ld pass %ld fail %ld skip %ld max_peak %d max_word %d max_path %zu max_case %.2fs %.1fs (%s)\n", h, n, pass, fail, skip, maxpk, maxw, maxpath, maxcs, now_s() - t0, fail ? "FAIL" : "PASS");
    scratch_free(&sc); ex_free(&ex);
    return fail ? 1 : 0;
}
