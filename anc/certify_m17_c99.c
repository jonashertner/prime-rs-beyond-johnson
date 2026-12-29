/*
 * certify_m17_c99.c
 * Exact __int128 Bareiss norm-enumeration + monomial witness filter for m = 17
 * (completing EVERY integer m in {2, 3, ..., 18} with ZERO gaps!).
 * Compile: clang -O3 -Wall -Wextra -Werror -std=c99 certify_m17_c99.c -o certify_m17_c99 -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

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

static uint64_t pow_mod_u64(uint64_t a, uint64_t e, uint64_t mod) {
    uint64_t r = 1; a %= mod;
    while (e) {
        if (e & 1) r = (uint64_t)((i128)r * a % mod);
        a = (uint64_t)((i128)a * a % mod);
        e >>= 1;
    }
    return r;
}

/* Pollard-rho / Miller-Rabin exact 64-bit factorization for norms up to ~10^13 */
static int is_prime_mr(uint64_t n) {
    if (n < 2) return 0;
    uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) return 1;
        if (n % small[i] == 0) return 0;
    }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = small[i];
        if (a >= n) continue;
        uint64_t x = pow_mod_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = (uint64_t)((i128)x * x % n);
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

static uint64_t pollard_rho(uint64_t n) {
    if (n % 2 == 0) return 2;
    for (uint64_t c = 1; ; c++) {
        uint64_t x = 2, y = 2, d = 1;
        while (d == 1) {
            x = (uint64_t)(((i128)x * x + c) % n);
            y = (uint64_t)(((i128)y * y + c) % n);
            y = (uint64_t)(((i128)y * y + c) % n);
            uint64_t diff = x > y ? x - y : y - x;
            d = gcd_u64(diff, n);
        }
        if (d != n) return d;
    }
}

typedef struct { uint64_t *arr; size_t len, cap; } PrimeSet;
static void ps_init(PrimeSet *ps) { ps->cap = 1024; ps->len = 0; ps->arr = (uint64_t *)malloc(ps->cap * sizeof(uint64_t)); }
static void ps_add(PrimeSet *ps, uint64_t p) {
    if (ps->len == ps->cap) { ps->cap *= 2; ps->arr = (uint64_t *)realloc(ps->arr, ps->cap * sizeof(uint64_t)); }
    ps->arr[ps->len++] = p;
}
static int cmp_u64(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return (x > y) - (x < y); }
static void ps_dedup(PrimeSet *ps) {
    if (ps->len == 0) return;
    qsort(ps->arr, ps->len, sizeof(uint64_t), cmp_u64);
    size_t w = 1;
    for (size_t i = 1; i < ps->len; i++) if (ps->arr[i] != ps->arr[w - 1]) ps->arr[w++] = ps->arr[i];
    ps->len = w;
}

static void factor_rec(uint64_t n, uint64_t unhit_m, PrimeSet *ps) {
    if (n <= 1) return;
    if (n <= unhit_m) return;
    if (is_prime_mr(n)) {
        if (n > unhit_m && n % 17 == 1) ps_add(ps, n);
        return;
    }
    uint64_t d = pollard_rho(n);
    factor_rec(d, unhit_m, ps);
    factor_rec(n / d, unhit_m, ps);
}

static void factor_fast(uint64_t n, uint64_t unhit_m, PrimeSet *ps) {
    uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97};
    for (int i = 0; i < 25; i++) {
        while (n % small[i] == 0) n /= small[i];
    }
    factor_rec(n, unhit_m, ps);
}

/* Exact Bareiss determinant in __int128 for 16 x 16 matrix (m = 17 => phi = 16). */
static uint64_t exact_norm_17(const int a[16]) {
    /* For prime m = 17, Phi_17(z) = 1 + z + ... + z^16, so z^16 = -(1+z+...+z^15).
     * Multiplication matrix by alpha = sum_{c=0}^{15} a[c] z^c:
     * Let a16 = 0; alpha * z^col has coeff at row = a[(row - col) mod 17] - a[(16 - col) mod 17]! */
    int a17[17];
    for (int i = 0; i < 16; i++) a17[i] = a[i];
    a17[16] = 0;
    i128 A[16][16];
    for (int col = 0; col < 16; col++) {
        int sub = a17[(16 - col + 17) % 17];
        for (int row = 0; row < 16; row++) {
            A[row][col] = (i128)(a17[(row - col + 17) % 17] - sub);
        }
    }
    i128 prev_piv = 1;
    for (int k = 0; k < 15; k++) {
        if (A[k][k] == 0) {
            int sw = -1;
            for (int r = k + 1; r < 16; r++) if (A[r][k] != 0) { sw = r; break; }
            if (sw == -1) return 0;
            for (int c = k; c < 16; c++) { i128 tmp = A[k][c]; A[k][c] = A[sw][c]; A[sw][c] = tmp; }
        }
        i128 piv = A[k][k];
        for (int i = k + 1; i < 16; i++) {
            for (int j = k + 1; j < 16; j++) {
                i128 num = piv * A[i][j] - A[i][k] * A[k][j];
                if (num % prev_piv != 0) { fprintf(stderr, "FATAL Bareiss!\n"); exit(1); }
                A[i][j] = num / prev_piv;
            }
        }
        prev_piv = piv;
    }
    i128 det = A[15][15];
    if (det < 0) det = -det;
    if (det > (i128)UINT64_MAX) { fprintf(stderr, "FATAL overflow!\n"); exit(1); }
    return (uint64_t)det;
}

typedef struct { uint64_t key; uint8_t d; } KD;
static int cmp_kd(const void *a, const void *b) {
    uint64_t x = ((const KD *)a)->key, y = ((const KD *)b)->key;
    return (x > y) - (x < y);
}

static uint64_t prim_root_u64(uint64_t p) {
    uint64_t phi = p - 1, facs[64]; int nf = 0; uint64_t t = phi;
    for (uint64_t d = 2; d * d <= t; d++) if (t % d == 0) { facs[nf++] = d; while (t % d == 0) t /= d; }
    if (t > 1) facs[nf++] = t;
    for (uint64_t g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) if (pow_mod_u64(g, phi / facs[i], p) == 1) { ok = 0; break; }
        if (ok) return g;
    }
    return 0;
}

static int check_prime_17(uint64_t p) {
    const int m = 17;
    uint64_t g = prim_root_u64(p);
    uint64_t e = (p - 1) / 17;
    uint64_t H[17]; H[0] = 1;
    uint64_t step = pow_mod_u64(g, e, p);
    for (int i = 1; i < 17; i++) H[i] = (uint64_t)((i128)H[i - 1] * step % p);

    int half = 1 << 16; /* subsets containing H[0]=1 */
    uint64_t *sums = (uint64_t *)malloc((size_t)half * sizeof(uint64_t));
    uint8_t *popc = (uint8_t *)malloc((size_t)half);
    sums[0] = H[0]; popc[0] = 1;
    for (int mask = 1; mask < half; mask++) {
        int lsb = mask & -mask;
        int bit = __builtin_ctz((unsigned)lsb) + 1;
        int prev = mask ^ lsb;
        uint64_t s = sums[prev] + H[bit];
        if (s >= p) s -= p;
        sums[mask] = s;
        popc[mask] = (uint8_t)(popc[prev] + 1);
    }

    KD *kds = (KD *)malloc((size_t)half * sizeof(KD));
    size_t nk = 0;
    for (int mask = 0; mask < half - 1; mask++) {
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
        while (i < nk && kds[i].key == cur) { dmask |= (1u << kds[i].d); i++; }
        distinct_keys++;
        if (dmask != 0 && (dmask & (dmask - 1)) == 0) has_monomial = 1;
    }
    free(kds);
    return (distinct_keys < e && has_monomial);
}

int main(int argc, char **argv) {
    const int d_max = 9;
    const uint64_t unhit_m = ((uint64_t)1 << 17) - 1; /* 131071 */
    int smax[16];
    memset(smax, 0, sizeof(smax));
    for (int j = 0; j < d_max; j++) smax[j] = 1;

    PrimeSet ps;
    ps_init(&ps);
    for (uint64_t p = 52; p <= unhit_m; p += 17) if (is_prime_u64(p)) ps_add(&ps, p);

    uint64_t n_smax = exact_norm_17(smax);
    if (n_smax == 0) { fprintf(stderr, "FATAL N(smax)=0\n"); return 1; }
    factor_fast(n_smax, unhit_m, &ps);

    uint64_t max_nm = n_smax;
    int total = 1 << 17;
    for (int mask = 1; mask < total - 1; mask++) {
        if (__builtin_popcount((unsigned)mask) == d_max) continue;
        int v[16];
        for (int c = 0; c < 16; c++) v[c] = -smax[c];
        /* Add subset S (note z^16 = -(1+z+...+z^15)) */
        for (int j = 0; j < 16; j++) if ((mask >> j) & 1) v[j] += 1;
        if ((mask >> 16) & 1) {
            for (int c = 0; c < 16; c++) v[c] -= 1;
        }
        uint64_t nm = exact_norm_17(v);
        if (nm == 0) { fprintf(stderr, "FATAL alpha=0 mask=%d\n", mask); return 1; }
        if (nm > max_nm) max_nm = nm;
        factor_fast(nm, unhit_m, &ps);
    }
    ps_dedup(&ps);

    const char *out_path = (argc > 1) ? argv[1] : "target2_m17_remaining.txt";
    FILE *fout = fopen(out_path, "w");
    if (!fout) { perror("fopen"); free(ps.arr); return 1; }
    size_t n_triv = 0, n_rem = 0;
    for (size_t i = 0; i < ps.len; i++) {
        uint64_t p = ps.arr[i];
        if (check_prime_17(p)) n_triv++;
        else { n_rem++; fprintf(fout, "17 %llu\n", (unsigned long long)p); }
    }
    fclose(fout);
    printf("  m=17 (phi=16, unhit=%6llu, max|N|=%12llu): %4zu candidate primes | %4zu proved M_H=x (monomial) | %3zu sent to Z[x] GCD\n",
           (unsigned long long)unhit_m, (unsigned long long)max_nm, ps.len, n_triv, n_rem);
    free(ps.arr);
    return 0;
}
