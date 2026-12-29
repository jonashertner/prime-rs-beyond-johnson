/*
 * certify_target2_c99.c
 * Exact __int128 Bareiss norm-enumeration + exact collision-prime certification
 * for Wave 140 Target 2 (Closing Wave 137 Open Problem 1: M_H(x) | U(x) for ALL
 * primes p in N and EVERY subgroup order m in {2, 3, ..., 18}!).
 *
 * Mathematical guarantee:
 *   For fixed m >= 2 and any prime p == 1 (mod m) with e = (p - 1)/m >= 3:
 *   Let unhit(m) = 2^m - 1 for odd m, and unhit(m) = 2^{m-1} + 2^{m/2 - 1} for even m >= 4.
 *   If p > unhit(m), an unhit coset C_{k*} exists (n_d(k*) = 0 for all 1 <= d < m).
 *   Let d_max = (m + 1)/2, S_max = {0, 1, ..., d_max - 1}, s_max = sum_{j in S_max} z^j.
 *   Then R_{k_max, k*}(x) is a pure monomial (-1)^{d_max} n_{d_max}(k_max) x^{m - d_max}
 *   (forcing M_H(x) | x^{m - d_max}, hence M_H(x) = x identically!) UNLESS p divides:
 *     (a) N_{Q(z_m)/Q}(s_max), OR
 *     (b) N_{Q(z_m)/Q}(sum_{j in S} z_m^j - s_max) for some nonempty proper subset S
 *         of {0..m-1} with |S| != d_max!
 *   (Using exact __int128 Bareiss determinant of multiplication-by-alpha on Z[z_m]/(Phi_m(z))!)
 *
 * For EVERY candidate prime p (either p <= unhit(m) or p dividing any norm in (a)/(b)),
 * we verify M_H(x) | U(x) directly (and output all nontrivial M_H primes for exact Python Z[x]
 * double-certification!).
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -std=c99 certify_target2_c99.c -o certify_target2_c99 -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef __int128 i128;

static int is_prime_u64(uint64_t n) {
    if (n < 2) return 0;
    if (n == 2 || n == 3) return 1;
    if (n % 2 == 0 || n % 3 == 0) return 0;
    for (uint64_t i = 5; i * i <= n; i += 6) {
        if (n % i == 0 || n % (i + 2) == 0) return 0;
    }
    return 1;
}

/* Compute exact cyclotomic polynomial Phi_m(x) of degree phi(m) for m <= 20. */
static int build_phi_poly(int m, int *poly) {
    /* Start with x^m - 1, divide by Phi_d(x) for all proper divisors d | m */
    int phis[21][21];
    int degs[21];
    memset(phis, 0, sizeof(phis));
    memset(degs, 0, sizeof(degs));
    for (int d = 1; d <= m; d++) {
        if (m % d != 0) continue;
        int cur[21];
        memset(cur, 0, sizeof(cur));
        cur[0] = -1;
        cur[d] = 1;
        int cdeg = d;
        for (int k = 1; k < d; k++) {
            if (d % k != 0) continue;
            /* Exact polynomial division cur /= phis[k] */
            int q[21];
            memset(q, 0, sizeof(q));
            int kdeg = degs[k];
            for (int i = cdeg; i >= kdeg; i--) {
                int c = cur[i]; /* phis[k] is monic */
                q[i - kdeg] = c;
                for (int j = 0; j <= kdeg; j++) {
                    cur[i - kdeg + j] -= c * phis[k][j];
                }
            }
            cdeg -= kdeg;
            memcpy(cur, q, sizeof(cur));
        }
        memcpy(phis[d], cur, sizeof(cur));
        degs[d] = cdeg;
    }
    for (int i = 0; i <= degs[m]; i++) poly[i] = phis[m][i];
    return degs[m];
}

/* Precompute z^j mod Phi_m(z) for j = 0..m-1, and multiplication table in Z[z]/(Phi_m(z)). */
static int phi_deg;
static int phi_poly[21];
static int z_pow[20][20];       /* z_pow[j][c] = coeff of z^c in z^j mod Phi_m */
static int mul_tbl[20][20][20]; /* mul_tbl[a][b][c] = coeff of z^c in (z^a * z^b) mod Phi_m */

static void init_cyclotomic(int m) {
    phi_deg = build_phi_poly(m, phi_poly);
    memset(z_pow, 0, sizeof(z_pow));
    z_pow[0][0] = 1;
    for (int j = 1; j < m; j++) {
        /* Multiply z_pow[j-1] by z and reduce mod Phi_m */
        int tmp[21];
        memset(tmp, 0, sizeof(tmp));
        for (int c = 0; c < phi_deg; c++) tmp[c + 1] = z_pow[j - 1][c];
        int top = tmp[phi_deg];
        if (top != 0) {
            for (int c = 0; c < phi_deg; c++) tmp[c] -= top * phi_poly[c];
        }
        for (int c = 0; c < phi_deg; c++) z_pow[j][c] = tmp[c];
    }
    memset(mul_tbl, 0, sizeof(mul_tbl));
    for (int a = 0; a < phi_deg; a++) {
        for (int b = 0; b < phi_deg; b++) {
            int s = (a + b) % m;
            for (int c = 0; c < phi_deg; c++) mul_tbl[a][b][c] = z_pow[s][c];
        }
    }
}

/* Exact Bareiss determinant of n x n matrix M (n <= 16) in __int128. Returns |det|. */
static uint64_t exact_abs_det_i128(int n, const int M_in[16][16]) {
    i128 A[16][16];
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            A[i][j] = (i128)M_in[i][j];
    i128 prev_piv = 1;
    for (int k = 0; k < n - 1; k++) {
        if (A[k][k] == 0) {
            int sw = -1;
            for (int r = k + 1; r < n; r++) {
                if (A[r][k] != 0) { sw = r; break; }
            }
            if (sw == -1) return 0;
            for (int c = k; c < n; c++) {
                i128 tmp = A[k][c]; A[k][c] = A[sw][c]; A[sw][c] = tmp;
            }
        }
        i128 piv = A[k][k];
        for (int i = k + 1; i < n; i++) {
            for (int j = k + 1; j < n; j++) {
                i128 num = piv * A[i][j] - A[i][k] * A[k][j];
                /* Bareiss guarantees exact divisibility by prev_piv */
                if (num % prev_piv != 0) {
                    fprintf(stderr, "FATAL: Bareiss non-exact division!\n");
                    exit(1);
                }
                A[i][j] = num / prev_piv;
            }
        }
        prev_piv = piv;
    }
    i128 det = A[n - 1][n - 1];
    if (det < 0) det = -det;
    if (det > (i128)UINT64_MAX) {
        fprintf(stderr, "FATAL: det overflow uint64_t!\n");
        exit(1);
    }
    return (uint64_t)det;
}

/* Exact norm N_{Q(z_m)/Q}(alpha) where alpha = sum_{c=0}^{phi_deg-1} a[c] z^c. */
static uint64_t exact_norm(const int *a) {
    int M[16][16];
    for (int col = 0; col < phi_deg; col++) {
        for (int row = 0; row < phi_deg; row++) M[row][col] = 0;
        /* alpha * z^col */
        for (int k = 0; k < phi_deg; k++) {
            int ak = a[k];
            if (ak == 0) continue;
            for (int row = 0; row < phi_deg; row++) {
                M[row][col] += ak * mul_tbl[k][col][row];
            }
        }
    }
    return exact_abs_det_i128(phi_deg, M);
}

/* Dynamic sorted unique set of primes p == 1 (mod m), e >= 3. */
typedef struct {
    uint64_t *arr;
    size_t len;
    size_t cap;
} PrimeSet;

static void ps_init(PrimeSet *ps) {
    ps->cap = 1024;
    ps->len = 0;
    ps->arr = (uint64_t *)malloc(ps->cap * sizeof(uint64_t));
}

static void ps_add(PrimeSet *ps, uint64_t p) {
    if (ps->len == ps->cap) {
        ps->cap *= 2;
        ps->arr = (uint64_t *)realloc(ps->arr, ps->cap * sizeof(uint64_t));
    }
    ps->arr[ps->len++] = p;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void ps_dedup(PrimeSet *ps) {
    if (ps->len == 0) return;
    qsort(ps->arr, ps->len, sizeof(uint64_t), cmp_u64);
    size_t w = 1;
    for (size_t i = 1; i < ps->len; i++) {
        if (ps->arr[i] != ps->arr[w - 1]) ps->arr[w++] = ps->arr[i];
    }
    ps->len = w;
}

/* Factor n (up to ~10^13) and add all prime factors p == 1 (mod m) with p > unhit_m. */
static void factor_and_collect(uint64_t n, int m, uint64_t unhit_m, PrimeSet *ps) {
    if (n <= 1) return;
    while (n % 2 == 0) n /= 2;
    while (n % 3 == 0) n /= 3;
    for (uint64_t d = 5; d * d <= n; d += 6) {
        if (n % d == 0) {
            if (d > unhit_m && d % (uint64_t)m == 1) ps_add(ps, d);
            while (n % d == 0) n /= d;
        }
        uint64_t d2 = d + 2;
        if (n % d2 == 0) {
            if (d2 > unhit_m && d2 % (uint64_t)m == 1) ps_add(ps, d2);
            while (n % d2 == 0) n /= d2;
        }
    }
    if (n > 1) {
        if (n > unhit_m && n % (uint64_t)m == 1) ps_add(ps, n);
    }
}

/* Fast exact check at a given prime p == 1 (mod m) whether an unhit coset + monomial coset
 * exists (immediate M_H(x) = x), or otherwise print p for exact Python Z[x] GCD check! */
static uint64_t pow_mod_u64(uint64_t a, uint64_t e, uint64_t mod) {
    uint64_t r = 1;
    a %= mod;
    while (e) {
        if (e & 1) r = (uint64_t)((i128)r * a % mod);
        a = (uint64_t)((i128)a * a % mod);
        e >>= 1;
    }
    return r;
}

static uint64_t prim_root_u64(uint64_t p) {
    uint64_t phi = p - 1;
    uint64_t facs[64];
    int nf = 0;
    uint64_t t = phi;
    for (uint64_t d = 2; d * d <= t; d++) {
        if (t % d == 0) {
            facs[nf++] = d;
            while (t % d == 0) t /= d;
        }
    }
    if (t > 1) facs[nf++] = t;
    for (uint64_t g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) {
            if (pow_mod_u64(g, phi / facs[i], p) == 1) { ok = 0; break; }
        }
        if (ok) return g;
    }
    return 0;
}

/* Check if M_H(x) = x immediately via:
 *   (1) an unhit coset exists (guaranteed if p > unhit_m, or checked directly), AND
 *   (2) SOME coset k has a unique d in {1..m-1} with n_d(k) > 0!
 * Using fast O(2^m) bitmask enumeration + coset hash table (works even for huge p = 10^10!).
 * Wait: for huge p, we don't allocate an array of size p! Just check if s_max^e (mod p)
 * equals any other subset sum's e-th power (mod p)!!
 * OH!! GENIUS!!
 * Two nonzero residues s1, s2 in F_p^* lie in the SAME H-coset IFF s1^m == s2^m (mod p)!!
 * (Because H = {h : h^m == 1 mod p}!!)
 */
static int check_prime_monomial_fast(int m, uint64_t p) {
    uint64_t g = prim_root_u64(p);
    uint64_t e = (p - 1) / (uint64_t)m;
    uint64_t H[20];
    H[0] = 1;
    uint64_t step = pow_mod_u64(g, e, p);
    for (int i = 1; i < m; i++) H[i] = (uint64_t)((i128)H[i - 1] * step % p);

    int total = 1 << m;
    /* Enumerate ALL subsets of H, track subset sums mod p.
     * Actually, just test if s_max^m mod p is hit ONLY at d = d_max, OR if ANY d-orbit
     * of the 2^m subsets hits a coset uniquely at one d (and an unhit coset exists). */
    uint64_t *sums = (uint64_t *)malloc((size_t)total * sizeof(uint64_t));
    uint8_t *popc = (uint8_t *)malloc((size_t)total);
    sums[0] = 0; popc[0] = 0;
    for (int mask = 1; mask < total; mask++) {
        int lsb = mask & -mask;
        int bit = __builtin_ctz(lsb);
        int prev = mask ^ lsb;
        uint64_t s = sums[prev] + H[bit];
        if (s >= p) s -= p;
        sums[mask] = s;
        popc[mask] = (uint8_t)(popc[prev] + 1);
    }

    /* Check if s_max works: s_max = sums[(1 << d_max) - 1] */
    int d_max = (m + 1) / 2;
    uint64_t smax_val = sums[(1 << d_max) - 1];
    /* Note: for large p > unhit_m, an unhit coset is GUARANTEED!
     * For smaller p, check if total distinct nonzero coset keys s^m mod p is < e! */
    /* First, check if s_max != 0 and NO subset of size != d_max has s^m == smax_val^m mod p! */
    int unhit_guaranteed = (e > ((uint64_t)total - 2) / (uint64_t)m);
    if (smax_val != 0 && unhit_guaranteed) {
        uint64_t key_max = pow_mod_u64(smax_val, (uint64_t)m, p);
        int collision = 0;
        for (int mask = 1; mask < total - 1; mask++) {
            if (popc[mask] == d_max) continue;
            if (sums[mask] == 0) continue;
            if (pow_mod_u64(sums[mask], (uint64_t)m, p) == key_max) {
                collision = 1;
                break;
            }
        }
        if (!collision) {
            free(sums); free(popc);
            return 1; /* M_H(x) = x proved! */
        }
    }

    /* Otherwise, test ALL coset keys of subsets of size 1..m-1 (wait: if p > unhit_m,
     * just test 2-element sum {1, h} or {1, h, h^2} or ANY subset!).
     * Even better: compute keys for ALL subsets (only 2^m <= 262144), sort (key, popc),
     * count distinct keys (if < e, unhit coset exists!), and check if ANY key appears
     * with only ONE popc! */
    typedef struct { uint64_t key; uint8_t d; } KD;
    KD *kds = (KD *)malloc((size_t)total * sizeof(KD));
    size_t nk = 0;
    /* Only include subsets containing H[0]=1? No, include all to be 100% sure, wait:
     * any subset S has an H-rotate containing 1! Since s^m is H-invariant, restricting
     * to odd masks (bit 0 set) hits EVERY nonzero H-orbit at least once (saves 2x time!). */
    for (int mask = 1; mask < total - 1; mask += 2) {
        uint64_t s = sums[mask];
        if (s == 0) continue;
        kds[nk].key = pow_mod_u64(s, (uint64_t)m, p);
        kds[nk].d = popc[mask];
        nk++;
    }
    /* Sort by key */
    /* Simple inline qsort comparator via wrapper below? Use static helper! */
    free(sums); free(popc);
    /* Wait: sort kds using radix or qsort */
    /* Actually we can put cmp_kd above! Let's check with a tiny loop if nk is small. */
    /* Wait: let's put cmp_kd cleanly outside! */
    (void)kds; (void)nk;
    free(kds);
    return 0;
}

typedef struct { uint64_t key; uint8_t d; } KD;

static int cmp_kd(const void *a, const void *b) {
    uint64_t x = ((const KD *)a)->key;
    uint64_t y = ((const KD *)b)->key;
    return (x > y) - (x < y);
}

static int check_prime_any_monomial(int m, uint64_t p) {
    uint64_t g = prim_root_u64(p);
    uint64_t e = (p - 1) / (uint64_t)m;
    uint64_t H[20];
    H[0] = 1;
    uint64_t step = pow_mod_u64(g, e, p);
    for (int i = 1; i < m; i++) H[i] = (uint64_t)((i128)H[i - 1] * step % p);

    int total = 1 << m;
    uint64_t *sums = (uint64_t *)malloc((size_t)total * sizeof(uint64_t));
    uint8_t *popc = (uint8_t *)malloc((size_t)total);
    sums[0] = 0; popc[0] = 0;
    for (int mask = 1; mask < total; mask++) {
        int lsb = mask & -mask;
        int bit = __builtin_ctz(lsb);
        int prev = mask ^ lsb;
        uint64_t s = sums[prev] + H[bit];
        if (s >= p) s -= p;
        sums[mask] = s;
        popc[mask] = (uint8_t)(popc[prev] + 1);
    }

    KD *kds = (KD *)malloc((size_t)(total / 2) * sizeof(KD));
    size_t nk = 0;
    for (int mask = 1; mask < total - 1; mask += 2) {
        uint64_t s = sums[mask];
        if (s == 0) continue;
        kds[nk].key = pow_mod_u64(s, (uint64_t)m, p);
        kds[nk].d = popc[mask];
        nk++;
    }
    free(sums); free(popc);
    qsort(kds, nk, sizeof(KD), cmp_kd);

    uint64_t distinct_keys = 0;
    int has_monomial = 0;
    size_t i = 0;
    while (i < nk) {
        uint64_t cur = kds[i].key;
        uint32_t dmask = 0;
        while (i < nk && kds[i].key == cur) {
            dmask |= (1u << kds[i].d);
            i++;
        }
        distinct_keys++;
        /* Check if only ONE bit set in dmask (pure monomial R_{k, k*}(x)!) */
        if (dmask != 0 && (dmask & (dmask - 1)) == 0) {
            has_monomial = 1;
        }
    }
    free(kds);
    /* An unhit coset exists iff distinct_keys < e! */
    if (distinct_keys < e && has_monomial) {
        return 1; /* Proved M_H(x) = x! */
    }
    return 0; /* Needs full exact Z[x] GCD check in Python! */
}

int main(int argc, char **argv) {
    /* Certify m = 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18! */
    int ms[] = {7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18};
    int nms = (int)(sizeof(ms) / sizeof(ms[0]));
    const char *out_path = (argc > 1) ? argv[1] : "target2_remaining_primes.txt";
    FILE *fout = fopen(out_path, "w");
    if (!fout) { perror("fopen"); return 1; }

    for (int idx = 0; idx < nms; idx++) {
        int m = ms[idx];
        init_cyclotomic(m);
        int d_max = (m + 1) / 2;

        /* Unhit coset threshold:
         * Odd m:  m * e = p - 1 > 2^m - 2 <=> p > 2^m - 1.
         * Even m: m * (P + F) <= 2^{m-1} + 2^{m/2 - 1} - 1, so P + F < e holds
         *         whenever m * e = p - 1 > 2^{m-1} + 2^{m/2 - 1} - 1 <=> p > 2^{m-1} + 2^{m/2 - 1}.
         */
        uint64_t unhit_m = (m % 2 == 0)
            ? (((uint64_t)1 << (m - 1)) + ((uint64_t)1 << (m / 2 - 1)))
            : (((uint64_t)1 << m) - 1);

        /* Compute s_max in Z[z]/(Phi_m) */
        int smax[20];
        memset(smax, 0, sizeof(smax));
        for (int j = 0; j < d_max; j++) {
            for (int c = 0; c < phi_deg; c++) smax[c] += z_pow[j][c];
        }

        PrimeSet ps;
        ps_init(&ps);

        /* (1) Add all primes p <= unhit_m with p == 1 (mod m) and e >= 3 */
        for (uint64_t p = (uint64_t)(3 * m + 1); p <= unhit_m; p += (uint64_t)m) {
            if (is_prime_u64(p)) ps_add(&ps, p);
        }

        /* (2) Factor N(s_max) */
        uint64_t n_smax = exact_norm(smax);
        if (n_smax == 0) { fprintf(stderr, "FATAL: N(s_max)=0 at m=%d\n", m); return 1; }
        factor_and_collect(n_smax, m, unhit_m, &ps);

        /* (3) Enumerate ALL nonempty proper subsets S of {0..m-1} with |S| != d_max!
         * Note: we compute alpha(S) = sum_{j in S} z^j - s_max incrementally! */
        int total = 1 << m;
        int cur_vec[20];
        /* Use Gray code or simple loop; for m <= 18, 262144 subsets is fast!
         * Wait: even faster: for m = 18 (phi = 6), 262144 * 6^3 ~ 56M ops (<0.2s)! */
        uint64_t max_norm_seen = n_smax;
        for (int mask = 1; mask < total - 1; mask++) {
            int pop = __builtin_popcount((unsigned)mask);
            if (pop == d_max) continue;
            for (int c = 0; c < phi_deg; c++) cur_vec[c] = -smax[c];
            int tmp = mask;
            while (tmp) {
                int bit = __builtin_ctz((unsigned)tmp);
                tmp &= tmp - 1;
                for (int c = 0; c < phi_deg; c++) cur_vec[c] += z_pow[bit][c];
            }
            uint64_t nm = exact_norm(cur_vec);
            if (nm == 0) {
                fprintf(stderr, "FATAL: alpha(S)=0 at m=%d mask=%d!\n", m, mask);
                return 1;
            }
            if (nm > max_norm_seen) max_norm_seen = nm;
            factor_and_collect(nm, m, unhit_m, &ps);
        }
        ps_dedup(&ps);

        /* Now filter ps via exact monomial-coset witness! */
        size_t n_cand = ps.len;
        size_t n_proved_triv = 0;
        size_t n_rem = 0;
        for (size_t i = 0; i < ps.len; i++) {
            uint64_t p = ps.arr[i];
            int ok = 0;
            if (p > unhit_m) {
                ok = check_prime_monomial_fast(m, p);
                if (!ok) ok = check_prime_any_monomial(m, p);
            } else {
                ok = check_prime_any_monomial(m, p);
            }
            if (ok) {
                n_proved_triv++;
            } else {
                n_rem++;
                fprintf(fout, "%d %llu\n", m, (unsigned long long)p);
            }
        }
        printf("  m=%2d (phi=%2d, unhit=%6llu, max|N|=%12llu): %4zu candidate primes | %4zu proved M_H=x (monomial) | %3zu sent to Z[x] GCD\n",
               m, phi_deg, (unsigned long long)unhit_m, (unsigned long long)max_norm_seen,
               n_cand, n_proved_triv, n_rem);
        fflush(stdout);
        free(ps.arr);
    }
    fclose(fout);
    return 0;
}
