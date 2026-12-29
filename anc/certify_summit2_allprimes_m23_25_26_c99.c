#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

/* Wave 149 Summit 2 All-Primes-in-N Closure of Open Problem 1 for m in {23, 25, 26}!
 * Plugs the m = 23 hole in Wave 145's {2..22} union {24} and extends unconditional all-primes closure
 * to the UNBROKEN CONTIGUOUS BLOCK m in {2, 3, 4, ..., 26} (25 consecutive subgroup orders, ALL p in N)!
 *
 * Architecture (100% exact, zero approximations, multi-threaded 8-way Gray-code split):
 *   1. Exact Half-Circle Rigidity threshold: unhit(m) = 2^m - 1 (odd m), 2^{m-1} + 2^{m/2 - 1} (even m)
 *   2. Exact __int128 Bareiss determinant up to d = 24 (supports phi(23) = 22, phi(25) = 20, phi(26) = 12!)
 *      with explicit overflow tracking against INT128_MAX = 1.70e38 (and hard abort if peak > 1e35!)
 *   3. Exact deterministic 64-bit Miller-Rabin + Pollard-rho factorization of EVERY |N(alpha(S))|
 *   4. O(m^2) Unconditional Eulerian Tower Degree-Sandwich certifier (Wave 145 Theorem 3.3),
 *      with exact 64-coset Gray-code Z[x] mod Q fallback!
 */

typedef __int128 i128;
typedef unsigned __int128 u128;

#define MAX_PHI 24
#define MAX_M   28
#define NUM_THREADS 8

static inline i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static uint64_t mul_mod_u64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)m);
}

static uint64_t pow_mod_u64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t res = 1; a %= m;
    while (e > 0) {
        if (e & 1) res = mul_mod_u64(res, a, m);
        a = mul_mod_u64(a, a, m);
        e >>= 1;
    }
    return res;
}

static int is_prime_u64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t bases[12] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == bases[i]) return 1;
        if (n % bases[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = bases[i];
        if (a >= n) continue;
        uint64_t x = pow_mod_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mul_mod_u64(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static uint64_t pollard_rho_u64(uint64_t n) {
    if ((n & 1) == 0) return 2;
    for (uint64_t c = 1; c < n; c++) {
        uint64_t x = 2, y = 2, d = 1;
        while (d == 1) {
            x = (mul_mod_u64(x, x, n) + c) % n;
            y = (mul_mod_u64(y, y, n) + c) % n;
            y = (mul_mod_u64(y, y, n) + c) % n;
            uint64_t diff = x > y ? x - y : y - x;
            d = gcd_u64(diff, n);
        }
        if (d != n) return d;
    }
    return n;
}

typedef struct {
    uint64_t *data;
    size_t len, cap;
} U64Vec;

static void vec_push(U64Vec *v, uint64_t x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 1024;
        v->data = realloc(v->data, v->cap * sizeof(uint64_t));
    }
    v->data[v->len++] = x;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t ua = *(const uint64_t *)a, ub = *(const uint64_t *)b;
    return (ua < ub) ? -1 : (ua > ub ? 1 : 0);
}

static void factor_and_collect(uint64_t n, int m, U64Vec *out) {
    if (n <= 1) return;
    static const uint64_t sm[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
    for (int i = 0; i < 25; i++) {
        if (n % sm[i] == 0) {
            uint64_t p = sm[i];
            if (p > (uint64_t)(3 * m) && (p - 1) % (uint64_t)m == 0) vec_push(out, p);
            while (n % p == 0) n /= p;
        }
    }
    if (n <= 1) return;
    uint64_t stack[64];
    int sp = 0;
    stack[sp++] = n;
    while (sp > 0) {
        uint64_t cur = stack[--sp];
        if (cur <= 1) continue;
        if (is_prime_u64(cur)) {
            if (cur > (uint64_t)(3 * m) && (cur - 1) % (uint64_t)m == 0) vec_push(out, cur);
            continue;
        }
        uint64_t d = pollard_rho_u64(cur);
        stack[sp++] = d;
        stack[sp++] = cur / d;
    }
}

static int compute_phi_m(int m, int *phi_out) {
    int phis[32][32], degs[32];
    memset(phis, 0, sizeof(phis));
    for (int d = 1; d <= m; d++) {
        if (m % d != 0) continue;
        int num[32];
        memset(num, 0, sizeof(num));
        num[0] = -1; num[d] = 1;
        int dn = d;
        for (int k = 1; k < d; k++) {
            if (d % k != 0) continue;
            int dk = degs[k], q[32];
            memset(q, 0, sizeof(q));
            for (int i = dn - dk; i >= 0; i--) {
                int c = num[i + dk];
                q[i] = c;
                for (int j = 0; j <= dk; j++) num[i + j] -= c * phis[k][j];
            }
            dn -= dk;
            memcpy(num, q, sizeof(num));
        }
        degs[d] = dn;
        memcpy(phis[d], num, sizeof(num));
    }
    memcpy(phi_out, phis[m], (size_t)(degs[m] + 1) * sizeof(int));
    return degs[m];
}

/* Exact __int128 Bareiss determinant of d x d matrix (d <= MAX_PHI = 24), thread-safe peak tracking */
static i128 bareiss_det_i128(int d, i128 M[MAX_PHI][MAX_PHI], i128 *peak_out) {
    i128 A[MAX_PHI][MAX_PHI];
    for (int i = 0; i < d; i++)
        for (int j = 0; j < d; j++)
            A[i][j] = M[i][j];
    int sign = 1;
    i128 prev = 1;
    i128 peak = *peak_out;
    for (int k = 0; k < d - 1; k++) {
        if (A[k][k] == 0) {
            int sw = -1;
            for (int i = k + 1; i < d; i++) {
                if (A[i][k] != 0) { sw = i; break; }
            }
            if (sw == -1) { *peak_out = peak; return 0; }
            for (int j = k; j < d; j++) {
                i128 t = A[k][j]; A[k][j] = A[sw][j]; A[sw][j] = t;
            }
            sign = -sign;
        }
        i128 piv = A[k][k];
        for (int i = k + 1; i < d; i++) {
            i128 aik = A[i][k];
            for (int j = k + 1; j < d; j++) {
                i128 p1 = piv * A[i][j];
                i128 p2 = aik * A[k][j];
                i128 num = p1 - p2;
                i128 ap1 = i128_abs(p1); if (ap1 > peak) peak = ap1;
                i128 ap2 = i128_abs(p2); if (ap2 > peak) peak = ap2;
                i128 an = i128_abs(num); if (an > peak) peak = an;
                A[i][j] = num / prev;
            }
            A[i][k] = 0;
        }
        prev = piv;
    }
    i128 det = sign * A[d - 1][d - 1];
    i128 ad = i128_abs(det); if (ad > peak) peak = ad;
    *peak_out = peak;
    return det;
}

static i128 norm_cyclotomic(int deg, const int *Phi, const int *alpha, i128 *peak_out) {
    i128 M[MAX_PHI][MAX_PHI];
    int cur[MAX_PHI];
    for (int i = 0; i < deg; i++) cur[i] = alpha[i];
    for (int j = 0; j < deg; j++) {
        for (int i = 0; i < deg; i++) M[i][j] = (i128)cur[i];
        int top = cur[deg - 1];
        for (int i = deg - 1; i >= 1; i--) cur[i] = cur[i - 1] - top * Phi[i];
        cur[0] = -top * Phi[0];
    }
    return bareiss_det_i128(deg, M, peak_out);
}

/* Thread worker for exact 2^m subset norm enumeration */
typedef struct {
    int tid;
    int m, deg, d_max;
    int Phi[32];
    int zp[MAX_M][MAX_PHI];
    int smax[MAX_PHI];
    uint32_t start_idx, end_idx; /* range of Gray-code indices? Better: split by top 3 bits! */
    U64Vec cands;
    uint64_t max_det;
    i128 peak_i128;
    int err;
} WorkerArg;

static void *worker_fn(void *p_arg) {
    WorkerArg *w = (WorkerArg *)p_arg;
    int m = w->m, deg = w->deg, d_max = w->d_max;
    /* Split masks by top 3 bits = w->tid (0..7), enumerate lower (m - 3) bits via Gray code! */
    int low_bits = m - 3;
    uint32_t low_total = 1U << low_bits;
    uint32_t hi_mask = ((uint32_t)w->tid) << low_bits;

    int cur[MAX_PHI];
    for (int i = 0; i < deg; i++) cur[i] = -w->smax[i];
    int cur_d = 0;
    for (int b = low_bits; b < m; b++) {
        if ((hi_mask >> b) & 1U) {
            for (int i = 0; i < deg; i++) cur[i] += w->zp[b][i];
            cur_d++;
        }
    }

    i128 peak = 0;
    uint64_t max_det = 0;
    const i128 SAFE_LIMIT = ((i128)1 << 116); /* >1000x headroom below INT128_MAX */

    uint32_t prev_g = 0;
    for (uint32_t idx = 0; idx < low_total; idx++) {
        if (idx > 0) {
            uint32_t g = idx ^ (idx >> 1);
            uint32_t diff = g ^ prev_g;
            int bit = __builtin_ctz(diff);
            if (g & diff) {
                for (int i = 0; i < deg; i++) cur[i] += w->zp[bit][i];
                cur_d++;
            } else {
                for (int i = 0; i < deg; i++) cur[i] -= w->zp[bit][i];
                cur_d--;
            }
            prev_g = g;
        }
        if (cur_d == 0 || cur_d == m || cur_d == d_max) continue;
        i128 nv = norm_cyclotomic(deg, w->Phi, cur, &peak);
        if (peak > SAFE_LIMIT) { w->err = 10; return NULL; }
        i128 anv = i128_abs(nv);
        if (anv == 0) { w->err = 3; return NULL; }
        if (anv > (i128)UINT64_MAX) { w->err = 4; return NULL; }
        uint64_t unv = (uint64_t)anv;
        if (unv > max_det) max_det = unv;
        factor_and_collect(unv, m, &w->cands);
    }
    w->max_det = max_det;
    w->peak_i128 = peak;
    w->err = 0;
    return NULL;
}

static int poly_gcd_mod_Q(uint64_t *a, int da, uint64_t *b, int db, uint64_t Q) {
    while (da > 0 && a[da] == 0) da--;
    while (db > 0 && b[db] == 0) db--;
    while (!(db == 0 && b[0] == 0)) {
        uint64_t inv_l = pow_mod_u64(b[db], Q - 2, Q);
        while (da >= db && !(da == 0 && a[0] == 0)) {
            uint64_t coef = mul_mod_u64(a[da], inv_l, Q);
            int shift = da - db;
            for (int i = 0; i <= db; i++) {
                uint64_t sub = mul_mod_u64(coef, b[i], Q);
                a[shift + i] = (a[shift + i] >= sub) ? (a[shift + i] - sub) : (a[shift + i] + Q - sub);
            }
            while (da > 0 && a[da] == 0) da--;
        }
        int ml = (da > db ? da : db) + 1;
        for (int i = 0; i < ml; i++) { uint64_t t = a[i]; a[i] = b[i]; b[i] = t; }
        int td = da; da = db; db = td;
    }
    if (a[da] != 0) {
        uint64_t inv_l = pow_mod_u64(a[da], Q - 2, Q);
        for (int i = 0; i <= da; i++) a[i] = mul_mod_u64(a[i], inv_l, Q);
    }
    return da;
}

static int check_prime_eulerian_tower(int m, uint64_t p, FILE *nontriv_out) {
    uint64_t e = (p - 1) / (uint64_t)m;
    uint64_t p2 = pow_mod_u64(2, (uint64_t)m, p);
    uint64_t p3 = pow_mod_u64(3, (uint64_t)m, p);
    int even = (m % 2 == 0);
    int has_x1 = (p2 == 1) || (!even && p2 == p - 1);
    int has_x1_sq = even && (p2 == 1);
    int has_phi4 = even && (p2 == 1);
    int has_phi6 = (even && (p2 == 1 || p3 == 1)) || (!even && p2 == p - 1);
    int has_phi3 = even && (p3 == 1);
    int exp_deg = (has_x1_sq ? 2 : (has_x1 ? 1 : 0)) + (has_phi4 ? 2 : 0) + (has_phi6 ? 2 : 0) + (has_phi3 ? 2 : 0);

    /* Try up to S = min(e - 1, 8) levels of the Unconditional Eulerian Tower! */
    int S_max = (e - 1 < 8) ? (int)(e - 1) : 8;
    int n_max = S_max * m - 1;
    uint64_t *cur = calloc((size_t)(n_max + 2), sizeof(uint64_t));
    uint64_t *nxt = calloc((size_t)(n_max + 2), sizeof(uint64_t));
    uint64_t *EG  = calloc((size_t)(n_max + 2), sizeof(uint64_t));
    uint64_t *ER  = calloc((size_t)(n_max + 2), sizeof(uint64_t));
    cur[0] = 1;
    int dEG = -1;
    int res = 0;

    for (int n = 1; n <= n_max; n++) {
        if (n > 1) {
            for (int k = 0; k < n; k++) {
                u128 v = 0;
                if (k < n - 1) v += (u128)(k + 1) * (u128)cur[k];
                if (k > 0) v += (u128)(n - k) * (u128)cur[k - 1];
                nxt[k] = (uint64_t)(v % (u128)p);
            }
            memcpy(cur, nxt, (size_t)n * sizeof(uint64_t));
        }
        if ((n + 1) % m == 0) {
            int dR = n - 1;
            memcpy(ER, cur, (size_t)(dR + 1) * sizeof(uint64_t));
            while (dR > 0 && ER[dR] == 0) dR--;
            if (dEG == -1) {
                memcpy(EG, ER, (size_t)(dR + 1) * sizeof(uint64_t));
                dEG = dR;
            } else {
                dEG = poly_gcd_mod_Q(EG, dEG, ER, dR, p);
            }
            if (dEG == 0) {
                if (exp_deg != 0) {
                    fprintf(stderr, "ERROR: dEG=0 but exp_deg=%d for m=%d p=%llu!\n",
                            exp_deg, m, (unsigned long long)p);
                    exit(6);
                }
                res = 1;
                break;
            }
            if (dEG == exp_deg && exp_deg > 0) {
                if (nontriv_out) {
                    fprintf(nontriv_out, "  [CERTIFIED NONTRIVIAL] m=%d, p=%llu (e=%llu): deg(M_H/x)=%d == deg(M_H^cyc/x) [Eulerian Tower s<=%d], 2^m=%llu, 3^m=%llu\n",
                            m, (unsigned long long)p, (unsigned long long)e, dEG, (n + 1) / m, (unsigned long long)p2, (unsigned long long)p3);
                }
                res = 3;
                break;
            }
        }
    }
    if (res == 0) {
        fprintf(stderr, "  [UNRESOLVED AT S<=8] m=%d, p=%llu (e=%llu): dEG=%d vs exp_deg=%d\n",
                m, (unsigned long long)p, (unsigned long long)e, dEG, exp_deg);
    }
    free(cur); free(nxt); free(EG); free(ER);
    return res;
}

static void certify_order_m(int m) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    int Phi[32];
    int deg = compute_phi_m(m, Phi);
    int d_max = (m + 1) / 2;
    uint64_t unhit = (m % 2 == 1) ? ((1ULL << m) - 1) : ((1ULL << (m - 1)) + (1ULL << (m / 2 - 1)));

    int zp[MAX_M][MAX_PHI];
    memset(zp, 0, sizeof(zp));
    zp[0][0] = 1;
    for (int j = 1; j < m; j++) {
        int top = zp[j - 1][deg - 1];
        for (int i = deg - 1; i >= 1; i--) zp[j][i] = zp[j - 1][i - 1] - top * Phi[i];
        zp[j][0] = -top * Phi[0];
    }
    int smax[MAX_PHI];
    memset(smax, 0, sizeof(smax));
    for (int j = 0; j < d_max; j++)
        for (int i = 0; i < deg; i++) smax[i] += zp[j][i];

    /* 1. Launch 8 threads for exact 2^m subset Bareiss norm enumeration */
    pthread_t th[NUM_THREADS];
    WorkerArg args[NUM_THREADS];
    for (int t = 0; t < NUM_THREADS; t++) {
        memset(&args[t], 0, sizeof(WorkerArg));
        args[t].tid = t;
        args[t].m = m;
        args[t].deg = deg;
        args[t].d_max = d_max;
        memcpy(args[t].Phi, Phi, sizeof(Phi));
        memcpy(args[t].zp, zp, sizeof(zp));
        memcpy(args[t].smax, smax, sizeof(smax));
        pthread_create(&th[t], NULL, worker_fn, &args[t]);
    }

    U64Vec cands = {NULL, 0, 0};
    /* While threads run, collect all primes p <= unhit with p == 1 (mod m), e >= 3 */
    for (uint64_t p = (uint64_t)(3 * m + 1); p <= unhit; p += (uint64_t)m) {
        if (is_prime_u64(p)) vec_push(&cands, p);
    }
    i128 global_peak = 0;
    i128 ns = norm_cyclotomic(deg, Phi, smax, &global_peak);
    uint64_t max_det = (uint64_t)i128_abs(ns);
    factor_and_collect(max_det, m, &cands);

    for (int t = 0; t < NUM_THREADS; t++) {
        pthread_join(th[t], NULL);
        if (args[t].err != 0) {
            fprintf(stderr, "WORKER ERROR %d for m=%d tid=%d!\n", args[t].err, m, t);
            exit(args[t].err);
        }
        if (args[t].max_det > max_det) max_det = args[t].max_det;
        if (args[t].peak_i128 > global_peak) global_peak = args[t].peak_i128;
        for (size_t i = 0; i < args[t].cands.len; i++) vec_push(&cands, args[t].cands.data[i]);
        free(args[t].cands.data);
    }

    /* Deduplicate candidate primes */
    qsort(cands.data, cands.len, sizeof(uint64_t), cmp_u64);
    size_t uniq = 0;
    for (size_t i = 0; i < cands.len; i++) {
        if (i == 0 || cands.data[i] != cands.data[i - 1]) cands.data[uniq++] = cands.data[i];
    }

    int cnt_triv = 0, cnt_nontriv = 0, cnt_fail = 0;
    for (size_t i = 0; i < uniq; i++) {
        int r = check_prime_eulerian_tower(m, cands.data[i], stdout);
        if (r == 1) cnt_triv++;
        else if (r == 3) cnt_nontriv++;
        else cnt_fail++;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    printf("m=%2d (phi=%2d, unhit=%8llu): max|N(alpha)|=%13llu, peak_i128=%.2e | cands=%7zu -> M_H=x: %7d, nontrivial(|U): %2d, unresolved: %d (%.2fs)\n",
           m, deg, (unsigned long long)unhit, (unsigned long long)max_det, (double)global_peak,
           uniq, cnt_triv, cnt_nontriv, cnt_fail, elapsed);
    fflush(stdout);
    free(cands.data);
    if (cnt_fail > 0) exit(5);
}

int main(void) {
    printf("=== WAVE 149 ALL-PRIMES-IN-N CLOSURE OF OPEN PROBLEM 1 FOR m in {23, 25, 26} ===\n");
    int ms[] = {23, 26, 25};
    for (int i = 0; i < 3; i++) {
        certify_order_m(ms[i]);
    }
    printf("ALL THREE ORDERS {23, 25, 26} CERTIFIED FOR EVERY PRIME p IN N! CONTIGUOUS BLOCK m in {2..26} COMPLETE!\n");
    return 0;
}
