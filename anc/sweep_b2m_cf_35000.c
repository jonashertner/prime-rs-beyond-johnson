/*
 * Fast C99 B_{2m} True-CF Sweep up to p <= 35,000 (using O(m^2) with fast Barrett/64-bit batched reduction).
 * Checks ALL cubic primes p = 6h + 1 <= 35,000 for mid_dq > 1 and max_pq(d >= 10) >= 3!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>

static uint32_t mod_pow(uint64_t base, uint32_t exp, uint32_t p) {
    uint64_t res = 1;
    base %= p;
    while (exp) {
        if (exp & 1) res = (res * base) % p;
        base = (base * base) % p;
        exp >>= 1;
    }
    return (uint32_t)res;
}

static int is_prime(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2)
        if (n % d == 0) return 0;
    return 1;
}

typedef struct {
    int p;
    int mid_dq;
    int max_pq_d10;
    int max_pq_d10_at;
    int cnt_dq2_d10;
    int cnt_dq3_d10;
    int total_steps_d10;
} Res;

static int g_primes[2500];
static Res g_res[2500];
static int g_nprimes = 0;
static int g_next_idx = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void check_one(int idx) {
    uint32_t p = (uint32_t)g_primes[idx];
    int m = (int)(p - 1) / 3;
    int q = (int)(p - 1) / 2;
    int degD = 2 * m + 1;

    uint32_t *a = (uint32_t *)malloc((size_t)(degD + 2) * sizeof(uint32_t));
    uint32_t *b = (uint32_t *)malloc((size_t)(degD + 2) * sizeof(uint32_t));
    uint32_t *inv = (uint32_t *)malloc((size_t)(degD + 3) * sizeof(uint32_t));
    uint32_t *s = (uint32_t *)malloc((size_t)(2 * m) * sizeof(uint32_t));

    inv[1] = 1;
    for (int i = 2; i <= degD + 1; i++)
        inv[i] = (uint32_t)(p - (uint64_t)(p / (uint32_t)i) * inv[p % (uint32_t)i] % p);

    /* (1-z)^{2m+1} */
    a[0] = 1;
    for (int k = 1; k <= degD; k++) {
        uint64_t prev = a[k - 1];
        uint64_t num = (uint64_t)(degD - k + 1);
        a[k] = (uint32_t)((prev * (uint64_t)(p - num) % p) * inv[k] % p);
    }
    for (int k = 0; k < 2 * m; k++)
        s[k] = mod_pow((uint64_t)(k + 1), (uint32_t)(2 * m), p);

    /* Compute b[1..2m] = z * A_{2m}(z) using palindromicity of A_{2m} (ONLY compute half!!) */
    b[0] = 0;
    for (int i = 0; i < m; i++) {
        uint64_t acc = 0;
        for (int j = 0; j <= i; j++) {
            acc += (uint64_t)a[j] * s[i - j];
            if ((j & 4095) == 4095) acc %= p;
        }
        uint32_t val = (uint32_t)(acc % p);
        b[i + 1] = val;
        b[2 * m - i] = val; /* palindromic A_{2m}(z) of deg 2m-1! */
    }
    for (int k = 0; k <= degD; k++)
        a[k] = a[k] ? (p - a[k]) : 0;

    int da = degD;
    int db = 2 * m;
    while (db >= 0 && b[db] == 0) db--;

    int cum = 0, mid_dq = 0, max_pq_d10 = 0, max_pq_d10_at = 0;
    int cnt2 = 0, cnt3 = 0, tot10 = 0;
    /* Wait: for Euclidean mod p, use uint64_t deferred mod every step? p <= 35000 => p^2 <= 1.225e9 < 2^31!
     * Wait: in inner loop we only do 1 mul-add per entry! With p < 35000, use direct 64-bit mul+mod. */
    while (db >= 0) {
        int dq = da - db;
        uint32_t inv_lc = mod_pow(b[db], p - 2, p);
        for (int i = da; i >= db; i--) {
            uint32_t ai = a[i];
            if (ai) {
                uint64_t c = ((uint64_t)ai * inv_lc) % p;
                uint64_t nc = p - c;
                uint32_t *ap = a + (i - db);
                for (int j = 0; j <= db; j++) {
                    ap[j] = (uint32_t)((ap[j] + nc * b[j]) % p);
                }
            }
        }
        int new_da = db - 1;
        while (new_da >= 0 && a[new_da] == 0) new_da--;

        int d_prev = cum;
        int d_next = cum + dq;
        if (d_prev <= q && q < d_next) mid_dq = dq;
        if (d_prev >= 10) {
            tot10++;
            if (dq > max_pq_d10) { max_pq_d10 = dq; max_pq_d10_at = d_prev; }
            if (dq == 2) cnt2++;
            if (dq >= 3) cnt3++;
        }
        cum = d_next;
        uint32_t *tmp = a; a = b; b = tmp;
        da = db; db = new_da;
    }

    g_res[idx].p = (int)p;
    g_res[idx].mid_dq = mid_dq;
    g_res[idx].max_pq_d10 = max_pq_d10;
    g_res[idx].max_pq_d10_at = max_pq_d10_at;
    g_res[idx].cnt_dq2_d10 = cnt2;
    g_res[idx].cnt_dq3_d10 = cnt3;
    g_res[idx].total_steps_d10 = tot10;

    free(a); free(b); free(inv); free(s);
}

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_mtx);
        int idx = g_next_idx++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_nprimes) break;
        check_one(idx);
    }
    return NULL;
}

int main(void) {
    for (int p = 7; p <= 35000; p += 6) {
        if (is_prime(p)) g_primes[g_nprimes++] = p;
    }
    printf("Testing ALL %d cubic primes p = 6h + 1 <= 35,000...\n", g_nprimes);
    fflush(stdout);
    int nthreads = 8;
    pthread_t th[8];
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    int mid_gt1 = 0, dq3_primes = 0;
    long long tot_dq2 = 0, tot_dq3 = 0, tot_steps = 0;
    double exp_dq2 = 0.0, exp_dq3 = 0.0;
    for (int i = 0; i < g_nprimes; i++) {
        Res r = g_res[i];
        if (r.mid_dq > 1) {
            mid_gt1++;
            printf("  MID_DQ > 1: p=%d mid_dq=%d\n", r.p, r.mid_dq);
        }
        if (r.p >= 37) {
            tot_dq2 += r.cnt_dq2_d10;
            tot_dq3 += r.cnt_dq3_d10;
            tot_steps += r.total_steps_d10;
            double m2 = 2.0 * (r.p - 1) / 3.0 - 10.0;
            if (m2 > 0) {
                exp_dq2 += m2 / (double)r.p;
                exp_dq3 += m2 / ((double)r.p * (double)r.p);
            }
            if (r.cnt_dq3_d10 > 0) {
                dq3_primes++;
                printf("  DQ >= 3 AT d >= 10: p=%d max_pq=%d at d_prev=%d (q=%d, 2m=%d)\n",
                       r.p, r.max_pq_d10, r.max_pq_d10_at, (r.p - 1) / 2, 2 * (r.p - 1) / 3);
            }
        }
    }
    printf("SUMMARY p <= 35,000 (%d cubic primes):\n", g_nprimes);
    printf("  mid_dq > 1 count: %d\n", mid_gt1);
    printf("  p >= 37 total steps (d >= 10): %lld\n", tot_steps);
    printf("  p >= 37 dq == 2 count: %lld (random 1/p expected: %.2f)\n", tot_dq2, exp_dq2);
    printf("  p >= 37 dq >= 3 count: %lld across %d primes (random 1/p^2 expected: %.3f)\n",
           tot_dq3, dq3_primes, exp_dq3);
    return 0;
}
