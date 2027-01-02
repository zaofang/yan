// Splits a program's text into tokens that are slices of it, then counts the kinds, sums the numbers, hashes every
// token and finds the commonest name.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { const unsigned char *at; int64_t len; uint64_t hash; int64_t count; } entry;
typedef struct { entry *slots; int64_t cap, len; } map;

static bool is_digit(unsigned char c) { return c >= '0' && c <= '9'; }
static bool is_word(unsigned char c) { return (c >= 'a' && c <= 'z') || c == '_' || is_digit(c); }

static uint64_t hash_of(const unsigned char *p, int64_t n) {
    uint64_t h = 14695981039346656037u;
    for (int64_t i = 0; i < n; i++) h = (h ^ p[i]) * 1099511628211u;
    return h;
}

static entry *slot(map *m, const unsigned char *p, int64_t n, uint64_t h) {
    uint64_t i = h & (m->cap - 1);
    for (;; i = (i + 1) & (m->cap - 1)) {
        entry *e = &m->slots[i];
        if (e->count == 0 || (e->hash == h && e->len == n && memcmp(e->at, p, n) == 0)) return e;
    }
}

static void add(map *m, const unsigned char *p, int64_t n) {
    if (4 * (m->len + 1) > 3 * m->cap) {
        map big = {calloc(2 * m->cap, sizeof(entry)), 2 * m->cap, m->len};
        for (int64_t i = 0; i < m->cap; i++) {
            entry *e = &m->slots[i];
            if (e->count) *slot(&big, e->at, e->len, e->hash) = *e;
        }
        free(m->slots);
        *m = big;
    }
    uint64_t h = hash_of(p, n);
    entry *e = slot(m, p, n, h);
    if (e->count == 0) {
        *e = (entry){p, n, h, 0};
        m->len++;
    }
    e->count++;
}

// The end of the token that starts at `at`.
static int64_t token_end(const unsigned char *src, int64_t len, int64_t at) {
    unsigned char c = src[at];
    int64_t end = at + 1;
    if (is_digit(c)) {
        while (end < len && is_digit(src[end])) end++;
    } else if (is_word(c)) {
        while (end < len && is_word(src[end])) end++;
    }
    return end;
}

static unsigned char *read_all(int64_t *len) {
    int64_t cap = 1 << 16;
    unsigned char *text = malloc(cap);
    *len = 0;
    for (size_t got; (got = fread(text + *len, 1, cap - *len, stdin)) > 0;) {
        *len += got;
        if (*len == cap) text = realloc(text, cap *= 2);
    }
    return text;
}

int main(void) {
    int64_t len, names = 0, numbers = 0, marks = 0, total = 0, hash = 0;
    unsigned char *src = read_all(&len);
    map seen = {calloc(16, sizeof(entry)), 16, 0};
    for (int64_t at = 0; at < len;) {
        if (src[at] == ' ' || src[at] == '\n') {
            at++;
            continue;
        }
        int64_t end = token_end(src, len, at);
        if (is_digit(src[at])) {
            numbers++;
            int64_t v = 0;
            for (int64_t i = at; i < end; i++) v = v * 10 + src[i] - '0';
            total += v;
        } else if (is_word(src[at])) {
            names++;
            add(&seen, src + at, end - at);
        } else {
            marks++;
        }
        for (int64_t i = at; i < end; i++) hash = (hash * 31 + src[i]) % 1000000007;
        hash = (hash * 31 + 7) % 1000000007;
        at = end;
    }
    entry best = {(const unsigned char *)"", 0, 0, 0};
    for (int64_t i = 0; i < seen.cap; i++) {
        entry e = seen.slots[i];
        if (e.count == 0 || e.count < best.count) continue;
        int64_t n = e.len < best.len ? e.len : best.len;
        int c = memcmp(e.at, best.at, n);
        if (e.count > best.count || c < 0 || (c == 0 && e.len < best.len)) best = e;
    }
    printf("names %lld numbers %lld marks %lld\n", (long long)names, (long long)numbers, (long long)marks);
    printf("distinct %lld top %.*s %lld\n", (long long)seen.len, (int)best.len, best.at, (long long)best.count);
    printf("total %lld hash %lld\n", (long long)total, (long long)hash);
    free(seen.slots);
    free(src);
}
