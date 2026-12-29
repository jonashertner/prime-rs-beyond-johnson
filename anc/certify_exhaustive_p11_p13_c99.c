#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Wave 156 Probe 3A:
 * Exhaustive sweep over ALL 3-partitions of F_11 and F_13 (up to S_3 color perm and affine shift?),
 * actually ALL 3^{p-1} partitions fixing color(0)=0 and first nonzero color=1 -> (3^{p-1}-1)/2 + 1!
 * For p=11: 29,525 partitions. For p=13: 265,721 partitions.
 * Even better: fix color(0)=0, and by affine translation u -> u + t and scaling u -> a*u?
 * Keep it 100% exhaustive on S_3-canonical colorings (color(0)=0, first non-0 is 1):
 *   p=11: 29,525 colorings (tiny, <0.2s!)
 *   p=13: 265,721 colorings (~2s!)
 * For each coloring (A0, A1, A2) with a0, a1, a2 >= 1:
 *   1. Compute EXACT D_min(F_p) = minimum D such that exists nonzero (F0, F1, F2) in F_p[u]
 *      with deg <= D, F0+F1+F2=0, F_j(a)=0 on A_j (note: F_j != 0 required!).
 *      Wait: for exact F_p[u] syzygy with F_0, F_1, F_2 all nonzero:
 *      we check if rank of the linear system for (q0, q1) of deg <= D - a0, D - a1 satisfying
 *      q0(c) V_{A0}(c) + q1(c) V_{A1}(c) = 0 on A2 has a nontrivial solution (q0, q1) != (0, 0)!
 *      (Wait: if q0 != 0 and q1 != 0 and q0 V0 + q1 V1 != 0, that's a valid syzygy! If q0=0 then
 *      q1 V1 vanishes on A2 so deg q1 >= a2, i.e. D >= a1 + a2; if q0 V0 + q1 V1 = 0 identically
 *      then V0 | q1 so deg q1 >= a0, i.e. D >= a0 + a1!)
 *   2. Compute EXACT D_min(Q(zeta_p)) using a split prime q == 1 (mod p) (e.g. q=67 for p=11,
 *      q=53 for p=13, plus verify against a SECOND split prime q2 to eliminate 100% of split-prime accidents!).
 *      Remember: in F_q with zeta of order p, the linear system for (q0, q1) of deg <= D - a0, D - a1
 *      gives exact D_min(Q(zeta_p)) whenever q1, q2 agree!
 */

static inline int64_t mod_pow(int64_t a, int64_t e, int64_t m) {
    int64_t r = 1 % m;
    a %= m;
    if (a < 0) a += m;
    while (e > 0) {
        if (e & 1) r = (r * a) % m;
        a = (a * a) % m;
        e >>= 1;
    }
    return r;
}

static int find_order_p_root(int p, int q) {
    /* Find primitive p-th root of unity in F_q (where p | q - 1) */
    for (int g = 2; g < q; g++) {
        int64_t z = mod_pow(g, (q - 1) / p, q);
        if (z != 1) return (int)z;
    }
    return -1;
}

/* Compute exact minimum D for a 3-partition (A0, A1, A2) over field F_mod using points pts[0..p-1].
 * Checks if there exist q0 (deg <= D - a0), q1 (deg <= D - a1), not both zero, with
 * q0(pts[c]) V0(pts[c]) + q1(pts[c]) V1(pts[c]) = 0 for all c in A2.
 * Note: any solution with q0=0 or q1=0 or q0*V0+q1*V1=0 requires D >= min(a0+a1, a1+a2, a2+a0).
 * We enforce D >= max(a0, a1, a2) and check non-degeneracy: F0 = q0*V0, F1 = q1*V1, F2 = -(F0+F1) all nonzero!
 */
static int has_syzygy_mod(int p, int mod, const int *pts,
                          const int *A0, int a0,
                          const int *A1, int a1,
                          const int *A2, int a2,
                          int D) {
    if (D < a0 || D < a1 || D < a2) return 0;
    int d0 = D - a0; /* number of coeffs = d0 + 1 */
    int d1 = D - a1; /* number of coeffs = d1 + 1 */
    int cols = (d0 + 1) + (d1 + 1);
    int rows = a2;
    /* Wait: if D >= a0 + a1, then F0 = V0*V1, F1 = -V0*V1, F2 = 0 is degenerate!
     * More cleanly: parameterize (F0, F1) by q0 (d0+1) and q1 (d1+1), solve M*v = 0 on A2.
     * Any basis vector of ker(M) has F0 = q0*V0, F1 = q1*V1, F2 = -(F0+F1).
     * When is a syzygy valid (all three F0, F1, F2 nonzero)?
     * A subspace K = ker(M) contains a vector with F0, F1, F2 all nonzero iff NONE of the 3 linear maps
     * v -> q0, v -> q1, v -> (q0*V0 + q1*V1) vanishes identically on K!
     * (Over F_mod with mod >= 11 > 3, a vector space is never a union of 3 proper subspaces!)
     */
    int M[32][32];
    int V0[32], V1[32];
    for (int i = 0; i < a2; i++) {
        int x = pts[A2[i]];
        int64_t v0 = 1;
        for (int j = 0; j < a0; j++) {
            int diff = x - pts[A0[j]];
            if (diff < 0) diff += mod;
            v0 = (v0 * diff) % mod;
        }
        int64_t v1 = 1;
        for (int j = 0; j < a1; j++) {
            int diff = x - pts[A1[j]];
            if (diff < 0) diff += mod;
            v1 = (v1 * diff) % mod;
        }
        V0[i] = (int)v0;
        V1[i] = (int)v1;
        int64_t xp = 1;
        for (int k = 0; k <= d0; k++) {
            M[i][k] = (int)((v0 * xp) % mod);
            xp = (xp * x) % mod;
        }
        xp = 1;
        for (int k = 0; k <= d1; k++) {
            M[i][d0 + 1 + k] = (int)((v1 * xp) % mod);
            xp = (xp * x) % mod;
        }
    }

    /* RREF of M (rows x cols) */
    int piv_col[32];
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) {
            if (M[i][c] != 0) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = c; j < cols; j++) {
                int tmp = M[r][j]; M[r][j] = M[piv][j]; M[piv][j] = tmp;
            }
        }
        int64_t inv = mod_pow(M[r][c], mod - 2, mod);
        for (int j = c; j < cols; j++) {
            M[r][j] = (int)((M[r][j] * inv) % mod);
        }
        for (int i = 0; i < rows; i++) {
            if (i != r && M[i][c] != 0) {
                int64_t f = M[i][c];
                for (int j = c; j < cols; j++) {
                    int64_t v = M[i][j] - f * M[r][j];
                    v %= mod;
                    if (v < 0) v += mod;
                    M[i][j] = (int)v;
                }
            }
        }
        piv_col[r++] = c;
    }

    int nullity = cols - r;
    if (nullity == 0) return 0;

    /* Check if D < a0 + a1 and D < a1 + a2 and D < a2 + a0: then EVERY nonzero kernel vector is automatically valid! */
    if (D < a0 + a1 && D < a1 + a2 && D < a2 + a0) return 1;

    /* Otherwise construct basis of ker(M) and verify none of q0, q1, F2 vanishes identically on ker(M). */
    int is_piv[32] = {0};
    for (int i = 0; i < r; i++) is_piv[piv_col[i]] = 1;

    int has_q0 = 0, has_q1 = 0, has_f2 = 0;
    for (int fc = 0; fc < cols; fc++) {
        if (is_piv[fc]) continue;
        int vec[32] = {0};
        vec[fc] = 1;
        for (int i = 0; i < r; i++) {
            int val = mod - M[i][fc];
            if (val == mod) val = 0;
            vec[piv_col[i]] = val;
        }
        int nz0 = 0, nz1 = 0;
        for (int k = 0; k <= d0; k++) if (vec[k] != 0) nz0 = 1;
        for (int k = 0; k <= d1; k++) if (vec[d0 + 1 + k] != 0) nz1 = 1;
        if (nz0) has_q0 = 1;
        if (nz1) has_q1 = 1;
        /* Check if q0*V0 + q1*V1 is identically zero as a polynomial:
         * Just evaluate at one point of A0 (where V0=0, V1!=0): if q1(a) != 0 for some a in A0 then F2 != 0!
         * Wait: even simpler, evaluate F2 = -(q0*V0 + q1*V1) at all points in A0 u A1:
         * since deg F2 <= D < p? Wait: what if D >= p? Here we never test D >= p, and F2 vanishes on A2;
         * actually just check if q0*V0 + q1*V1 != 0 at ANY point of pts[0..p-1] (since D < p)!
         */
        if (!has_f2) {
            for (int t = 0; t < p; t++) {
                int x = pts[t];
                int64_t q0x = 0, q1x = 0, xp = 1;
                for (int k = 0; k <= d0; k++) { q0x = (q0x + vec[k] * xp) % mod; xp = (xp * x) % mod; }
                xp = 1;
                for (int k = 0; k <= d1; k++) { q1x = (q1x + vec[d0 + 1 + k] * xp) % mod; xp = (xp * x) % mod; }
                int64_t v0 = 1, v1 = 1;
                for (int j = 0; j < a0; j++) { int d = x - pts[A0[j]]; if (d < 0) d += mod; v0 = (v0 * d) % mod; }
                for (int j = 0; j < a1; j++) { int d = x - pts[A1[j]]; if (d < 0) d += mod; v1 = (v1 * d) % mod; }
                if ((q0x * v0 + q1x * v1) % mod != 0) { has_f2 = 1; break; }
            }
        }
        if (has_q0 && has_q1 && has_f2) return 1;
    }
    return (has_q0 && has_q1 && has_f2);
}

static int min_D_mod(int p, int mod, const int *pts,
                     const int *A0, int a0,
                     const int *A1, int a1,
                     const int *A2, int a2) {
    int lo = a0;
    if (a1 > lo) lo = a1;
    if (a2 > lo) lo = a2;
    /* Upper bound: (p + max(a0,a1,a2))/2, always <= p - 1 */
    for (int D = lo; D < p; D++) {
        if (has_syzygy_mod(p, mod, pts, A0, a0, A1, a1, A2, a2, D)) return D;
    }
    return p;
}

static void run_exhaustive(int p, int q1, int q2) {
    int pts_fp[32], pts_q1[32], pts_q2[32];
    int z1 = find_order_p_root(p, q1);
    int z2 = find_order_p_root(p, q2);
    for (int i = 0; i < p; i++) {
        pts_fp[i] = i;
        pts_q1[i] = (int)mod_pow(z1, i, q1);
        pts_q2[i] = (int)mod_pow(z2, i, q2);
    }

    int64_t total = 1;
    for (int i = 1; i < p; i++) total *= 3;

    int hist[32][32];
    memset(hist, 0, sizeof(hist));
    int min_D_char0 = p;
    int min_D_fp = p;
    int split_mismatch = 0;
    int64_t valid_cnt = 0;

    int example_low_fp[32];
    int example_low_fp_cnt = 0;
    int example_low_c0[32];
    int example_low_c0_cnt = 0;

    int col[32];
    int A0[32], A1[32], A2[32];

    for (int64_t code = 0; code < total; code++) {
        col[0] = 0;
        int64_t tmp = code;
        int first_nz = -1;
        for (int i = 1; i < p; i++) {
            col[i] = (int)(tmp % 3);
            tmp /= 3;
            if (first_nz == -1 && col[i] != 0) first_nz = col[i];
        }
        /* S_3 canonical: first nonzero must be 1, and must have all 3 colors! */
        if (first_nz != 1) continue;
        int a0 = 0, a1 = 0, a2 = 0;
        for (int i = 0; i < p; i++) {
            if (col[i] == 0) A0[a0++] = i;
            else if (col[i] == 1) A1[a1++] = i;
            else A2[a2++] = i;
        }
        if (a2 == 0) continue;
        valid_cnt++;

        int d_fp = min_D_mod(p, p, pts_fp, A0, a0, A1, a1, A2, a2);
        int d_q1 = min_D_mod(p, q1, pts_q1, A0, a0, A1, a1, A2, a2);
        if (d_q1 < min_D_char0 || d_fp <= (4 * p) / 9) {
            /* Cross-check with second split prime q2 */
            int d_q2 = min_D_mod(p, q2, pts_q2, A0, a0, A1, a1, A2, a2);
            if (d_q1 != d_q2) {
                split_mismatch++;
                if (d_q2 > d_q1) d_q1 = d_q2;
            }
        }
        hist[d_fp][d_q1]++;
        if (d_fp < min_D_fp) {
            min_D_fp = d_fp;
            memcpy(example_low_fp, col, sizeof(col));
            example_low_fp_cnt = 1;
        } else if (d_fp == min_D_fp) {
            example_low_fp_cnt++;
        }
        if (d_q1 < min_D_char0) {
            min_D_char0 = d_q1;
            memcpy(example_low_c0, col, sizeof(col));
            example_low_c0_cnt = 1;
        } else if (d_q1 == min_D_char0) {
            example_low_c0_cnt++;
        }
    }

    printf("================================================================================\n");
    printf("EXHAUSTIVE 3-PARTITIONS OF F_%d (valid S_3-canonical = %lld, split_primes=(%d,%d))\n",
           p, (long long)valid_cnt, q1, q2);
    printf("  min D_min(F_p) = %d (count=%d) | min D_min(Q(zeta_p)) = %d (count=%d) | Johnson 4p/9 = %.2f\n",
           min_D_fp, example_low_fp_cnt, min_D_char0, example_low_c0_cnt, 4.0 * p / 9.0);
    printf("  split-prime mismatches = %d\n", split_mismatch);
    printf("  Joint histogram (D_fp, D_char0) -> count:\n");
    for (int i = 0; i < p; i++) {
        for (int j = 0; j < p; j++) {
            if (hist[i][j] > 0) {
                printf("    D_fp=%2d, D_char0=%2d : %7d  (lift = +%d)\n",
                       i, j, hist[i][j], j - i);
            }
        }
    }
    printf("  Example min D_fp=%d coloring: ", min_D_fp);
    for (int i = 0; i < p; i++) printf("%d", example_low_fp[i]);
    printf("\n  Example min D_c0=%d coloring: ", min_D_char0);
    for (int i = 0; i < p; i++) printf("%d", example_low_c0[i]);
    printf("\n");
}

int main(void) {
    run_exhaustive(7, 29, 43);
    run_exhaustive(11, 67, 89);
    run_exhaustive(13, 53, 79);
    return 0;
}
