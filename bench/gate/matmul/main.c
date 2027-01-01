// The product of two square matrices held row by row, filled from the input's seed.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static double *fill(int64_t n, int64_t seed) {
    int64_t x = seed;
    double *out = malloc(sizeof(double) * n * n);
    for (int64_t i = 0; i < n * n; i++) {
        x = (x * 1103515245 + 12345) % 2147483648;
        out[i] = (double)(x % 1000) / 1000.0;
    }
    return out;
}

static double *multiply(const double *a, const double *b, int64_t n) {
    double *restrict c = calloc(n * n, sizeof(double));
    for (int64_t i = 0; i < n; i++) {
        for (int64_t k = 0; k < n; k++) {
            double x = a[i * n + k];
            for (int64_t j = 0; j < n; j++) c[i * n + j] += x * b[k * n + j];
        }
    }
    return c;
}

int main(void) {
    long long n, seed;
    if (scanf("%lld %lld", &n, &seed) != 2) return 1;
    double *a = fill(n, seed), *b = fill(n, seed + 1);
    double *c = multiply(a, b, n);
    double trace = 0, total = 0;
    for (int64_t i = 0; i < n; i++) trace += c[i * n + i];
    for (int64_t i = 0; i < n * n; i++) total += c[i];
    printf("%.6f %.6f\n", trace, total);
    free(a);
    free(b);
    free(c);
}
