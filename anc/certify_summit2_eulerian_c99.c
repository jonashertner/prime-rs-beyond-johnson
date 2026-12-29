#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/* Wave 145 Summit 2 Exact Eulerian Tower C99 Certifier:
 * O(p^2) Eulerian Tower EXACT EQUALITY certification G_{H,p}(x) == M_H^{cyc}(x)/x (mod p)
 * proving M_H(x) = M_H^{cyc}(x) | U(x) in Z[x] for:
 *   Part A1: ALL primes p <= 3000 and ALL subgroups H <= F_p^* (m >= 2, e >= 3, 4250 pairs)
 *   Part A2: ALL cubic primes p <= 12000 (e = 3, m = (p-1)/3 up to 3996, 711 primes).
 * Companion all-primes closure for m in {19, 20, 21, 22, 24} lives in
 * certify_summit2_allprimes_m19_24_c99.c.
 */

typedef __int128 i128;

static int is_prime_u64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) return 1;
        if (n % small[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = small[i];
        if (a >= n) continue;
        uint64_t x = 1, base = a, e = d;
        while (e > 0) {
            if (e & 1) x = (uint64_t)(((i128)x * base) % n);
            base = (uint64_t)(((i128)base * base) % n);
            e >>= 1;
        }
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = (uint64_t)(((i128)x * x) % n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

static uint64_t mod_pow_u64(uint64_t a, uint64_t e, uint64_t p) {
    uint64_t res = 1;
    a %= p;
    while (e > 0) {
        if (e & 1) res = (uint64_t)(((i128)res * a) % p);
        a = (uint64_t)(((i128)a * a) % p);
        e >>= 1;
    }
    return res;
}

static int trim_poly(int *a, int deg) {
    while (deg > 0 && a[deg] == 0) deg--;
    return deg;
}

static int poly_gcd_mod_p(int *a, int da, int *b, int db, int p) {
    da = trim_poly(a, da);
    db = trim_poly(b, db);
    while (!(db == 0 && b[0] == 0)) {
        int inv_l = (int)mod_pow_u64((uint64_t)b[db], (uint64_t)(p - 2), (uint64_t)p);
        while (da >= db && !(da == 0 && a[0] == 0)) {
            int64_t coef = ((int64_t)a[da] * inv_l) % p;
            int shift = da - db;
            for (int i = 0; i <= db; i++) {
                int64_t v = (a[shift + i] - coef * b[i]) % p;
                if (v < 0) v += p;
                a[shift + i] = (int)v;
            }
            da = trim_poly(a, da);
        }
        int maxlen = (da > db ? da : db) + 1;
        for (int i = 0; i < maxlen; i++) { int t = a[i]; a[i] = b[i]; b[i] = t; }
        int td = da; da = db; db = td;
    }
    if (a[da] != 0) {
        int inv_l = (int)mod_pow_u64((uint64_t)a[da], (uint64_t)(p - 2), (uint64_t)p);
        for (int i = 0; i <= da; i++) a[i] = (int)(((int64_t)a[i] * inv_l) % p);
    }
    return da;
}

static int strip_x_minus_1(int *a, int da, int p) {
    while (da > 0) {
        int64_t val = 0;
        for (int i = 0; i <= da; i++) val = (val + a[i]) % p;
        if (val != 0) break;
        int acc = a[da];
        for (int i = da - 1; i >= 0; i--) {
            int prev = a[i];
            a[i] = acc;
            acc = (acc + prev) % p;
        }
        da--;
    }
    return da;
}

/* Compute exact expected M_H^{cyc}(x) / x mod p into out[0..8], return degree */
static int expected_MH_cyc_div_x(int m, int p, int *out) {
    uint64_t p2 = mod_pow_u64(2, (uint64_t)m, (uint64_t)p);
    uint64_t p3 = mod_pow_u64(3, (uint64_t)m, (uint64_t)p);
    int even = (m % 2 == 0);
    int has_x1 = (p2 == 1) || (!even && p2 == (uint64_t)(p - 1));
    int has_x1_sq = even && (p2 == 1);
    int has_phi4 = even && (p2 == 1);
    int has_phi6 = (even && (p2 == 1 || p3 == 1)) || (!even && p2 == (uint64_t)(p - 1));
    int has_phi3 = even && (p3 == 1);

    int poly[16] = {1};
    int deg = 0;
    int fac[3];
    int fdeg;
    int tmp[16];
    #define MUL_FAC(d_, c0_, c1_, c2_) do { \
        fac[0] = (c0_) % p; fac[1] = (c1_) % p; fac[2] = (c2_) % p; fdeg = (d_); \
        memset(tmp, 0, sizeof(tmp)); \
        for (int i_ = 0; i_ <= deg; i_++) \
            for (int j_ = 0; j_ <= fdeg; j_++) \
                tmp[i_ + j_] = (int)((tmp[i_ + j_] + (int64_t)poly[i_] * fac[j_]) % p); \
        deg += fdeg; \
        for (int i_ = 0; i_ <= deg; i_++) poly[i_] = tmp[i_]; \
    } while (0)

    if (has_x1_sq) { MUL_FAC(2, 1, 2, 1); }
    else if (has_x1) { MUL_FAC(1, 1, 1, 0); }
    if (has_phi4) { MUL_FAC(2, 1, 0, 1); }
    if (has_phi6) { MUL_FAC(2, 1, p - 1, 1); }
    if (has_phi3) { MUL_FAC(2, 1, 1, 1); }
    #undef MUL_FAC
    for (int i = 0; i <= deg; i++) out[i] = poly[i];
    return deg;
}

/* Fast O(p^2) Eulerian tower check using S_s(x)/x = sum_{k=1}^{p-1} k^{s*m - 1} x^{k-1} mod p,
 * stripping (x - 1) factors! (Exact match with gcd_{s=1}^{e-1} A_{s*m - 1}(x) mod p!)
 * Returns 1 if G_{H,p}(x) == M_H^{cyc}(x)/x mod p EXACTLY (certifying M_H = M_H^{cyc} | U in Z[x]!).
 */
static int certify_eulerian_tower_exact(int m, int p, int *deg_out) {
    int e = (p - 1) / m;
    static int g[13000], sbuf[13000], gtmp[13000];
    static int km_arr[13000], cur_arr[13000], invk_arr[13000];
    if (p >= 13000) return -1;

    /* Precompute k^m and k^{-1} mod p */
    for (int k = 1; k < p; k++) {
        km_arr[k] = (int)mod_pow_u64((uint64_t)k, (uint64_t)m, (uint64_t)p);
        invk_arr[k] = (int)mod_pow_u64((uint64_t)k, (uint64_t)(p - 2), (uint64_t)p);
        cur_arr[k] = km_arr[k];
        g[k - 1] = (int)(((int64_t)cur_arr[k] * invk_arr[k]) % p);
    }
    int dg = trim_poly(g, p - 2);
    /* Wait: for s = 2, build sbuf, take gcd(g, sbuf), then strip (x - 1)! */
    for (int s = 2; s < e; s++) {
        for (int k = 1; k < p; k++) {
            cur_arr[k] = (int)(((int64_t)cur_arr[k] * km_arr[k]) % p);
            sbuf[k - 1] = (int)(((int64_t)cur_arr[k] * invk_arr[k]) % p);
        }
        int ds = trim_poly(sbuf, p - 2);
        for (int i = 0; i <= dg; i++) gtmp[i] = g[i];
        dg = poly_gcd_mod_p(gtmp, dg, sbuf, ds, p);
        for (int i = 0; i <= dg; i++) g[i] = gtmp[i];
        if (s == 2) {
            dg = strip_x_minus_1(g, dg, p);
        }
        if (dg == 0) break;
    }
    int exp_poly[16];
    int dexp = expected_MH_cyc_div_x(m, p, exp_poly);
    if (deg_out) *deg_out = dg;
    if (dg != dexp) return 0;
    for (int i = 0; i <= dg; i++) if (g[i] != exp_poly[i]) return 0;
    return 1;
}

int main(void) {
    /* PART A1: ALL primes p <= 3000, ALL m >= 2, e >= 3 */
    printf("=== PART A1: EXACT EULERIAN TOWER CERTIFICATION (ALL p <= 3000, ALL H, e >= 3) ===\n");
    int total_all = 0, nontriv_all = 0, fail_all = 0;
    for (int p = 7; p <= 3000; p++) {
        if (!is_prime_u64((uint64_t)p)) continue;
        for (int m = 2; m <= (p - 1) / 3; m++) {
            if ((p - 1) % m != 0) continue;
            total_all++;
            int dg = 0;
            int ok = certify_eulerian_tower_exact(m, p, &dg);
            if (!ok) {
                fail_all++;
                printf("  MISMATCH: m=%d, p=%d, dg=%d\n", m, p, dg);
            } else if (dg > 0) {
                nontriv_all++;
            }
        }
    }
    printf("ALL p <= 3000: certified %d pairs (m up to 998): nontrivial_exact_cyc=%d, mismatches=%d!\n",
           total_all, nontriv_all, fail_all);

    /* PART A2: ALL cubic primes p <= 12000 (e = 3, m up to 3996) */
    printf("\n=== PART A2: EXACT EULERIAN TOWER CERTIFICATION (ALL CUBIC e=3 PRIMES p <= 12000) ===\n");
    int total_e3 = 0, nontriv_e3 = 0, fail_e3 = 0;
    for (int p = 7; p <= 12000; p += 6) {
        if (!is_prime_u64((uint64_t)p)) continue;
        int m = (p - 1) / 3;
        total_e3++;
        int dg = 0;
        int ok = certify_eulerian_tower_exact(m, p, &dg);
        if (!ok) {
            fail_e3++;
            printf("  MISMATCH e=3: m=%d, p=%d, dg=%d\n", m, p, dg);
        } else if (dg > 0) {
            nontriv_e3++;
        }
    }
    printf("ALL e=3 p <= 12000: certified %d cubic primes (m up to 3996): nontrivial_exact_cyc=%d, mismatches=%d!\n",
           total_e3, nontriv_e3, fail_e3);

    return (fail_all == 0 && fail_e3 == 0) ? 0 : 1;
}
