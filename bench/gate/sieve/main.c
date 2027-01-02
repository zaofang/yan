// Primes up to `n` by the sieve of Eratosthenes: how many, the last one and a rolling hash of all.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    long long n;
    if (scanf("%lld", &n) != 1) return 1;
    bool *composite = calloc(n + 1, 1);
    for (int64_t i = 2; i * i <= n; i++) {
        if (composite[i]) continue;
        for (int64_t j = i * i; j <= n; j += i) composite[j] = true;
    }
    int64_t count = 0, last = 0, hash = 0;
    for (int64_t p = 2; p <= n; p++) {
        if (composite[p]) continue;
        count++;
        last = p;
        hash = (hash * 31 + p) % 1000000007;
    }
    printf("%lld %lld %lld\n", (long long)count, (long long)last, (long long)hash);
    free(composite);
}
