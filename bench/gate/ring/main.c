// A ring buffer of fixed size that takes bursts of values and gives back the oldest, and keeps their running sum.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int64_t *data, size, head, len; } ring;

static bool push(ring *r, int64_t x) {
    if (r->len == r->size) return false;
    int64_t at = r->head + r->len;
    if (at >= r->size) at -= r->size;
    r->data[at] = x;
    r->len++;
    return true;
}

static bool pop(ring *r, int64_t *x) {
    if (r->len == 0) return false;
    *x = r->data[r->head];
    if (++r->head == r->size) r->head = 0;
    r->len--;
    return true;
}

int main(void) {
    long long size, rounds, seed;
    if (scanf("%lld %lld %lld", &size, &rounds, &seed) != 3) return 1;
    ring r = {calloc(size, 8), size, 0, 0};
    int64_t x = seed, dropped = 0, sum = 0;
    for (int64_t i = 0; i < rounds; i++) {
        x = (x * 1103515245 + 12345) % 2147483648;
        int64_t burst = (x / 65536) % 16;
        for (int64_t k = 0; k < burst; k++) dropped += !push(&r, x + k);
        int64_t v;
        for (int k = 0; k < 7 && pop(&r, &v); k++) sum = (sum * 31 + v) % 1000000007;
    }
    printf("left %lld dropped %lld sum %lld\n", (long long)r.len, (long long)dropped, (long long)sum);
    free(r.data);
}
