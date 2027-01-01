// A graph of nodes that name each other by handle: a breadth-first walk from several starts, then the same after a
// third of the nodes are removed.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { uint32_t slot, age; } handle;
typedef struct { handle *at; int64_t len, cap; } handles;
typedef struct { int64_t id; handles next; int64_t seen, depth; } node;

// Nodes in slots that are reused, each with an age that a handle must match.
typedef struct { uint32_t age; bool live; node value; } slot;
typedef struct { slot *slots; int64_t len, cap; } pool;

static void push(handles *l, handle h) {
    if (l->len == l->cap) l->at = realloc(l->at, sizeof(handle) * (l->cap = l->cap ? 2 * l->cap : 4));
    l->at[l->len++] = h;
}

static handle insert(pool *g, node x) {
    if (g->len == g->cap) g->slots = realloc(g->slots, sizeof(slot) * (g->cap = g->cap ? 2 * g->cap : 4));
    g->slots[g->len] = (slot){0, true, x};
    return (handle){g->len++, 0};
}

static node *get(pool *g, handle h) {
    if (h.slot >= g->len) return NULL;
    slot *s = &g->slots[h.slot];
    return s->live && s->age == h.age ? &s->value : NULL;
}

static node *at(pool *g, handle h) {
    node *n = get(g, h);
    if (!n) abort();
    return n;
}

static void take(pool *g, handle h) {
    node *n = get(g, h);
    if (!n) return;
    free(n->next.at);
    g->slots[h.slot].live = false;
    g->slots[h.slot].age++;
}

static handles all(const pool *g) {
    handles out = {0};
    for (int64_t i = 0; i < g->len; i++)
        if (g->slots[i].live) push(&out, (handle){i, g->slots[i].age});
    return out;
}

static int64_t next(int64_t *x) {
    *x = (*x * 1103515245 + 12345) % 2147483648;
    return *x / 65536;
}

static pool build(int64_t n, int64_t edges, int64_t seed) {
    int64_t x = seed;
    pool g = {0};
    for (int64_t i = 0; i < n; i++) insert(&g, (node){i, {0}, -1, 0});
    for (int64_t i = 0; i < edges; i++) {
        int64_t high = next(&x) * 32768;
        int64_t a = (high + next(&x)) % n;
        high = next(&x) * 32768;
        int64_t b = (high + next(&x)) % n;
        push(&at(&g, (handle){a, 0})->next, (handle){b, 0});
    }
    return g;
}

static void walks(pool *g, int64_t round) {
    handles starts = all(g);
    for (int64_t i = 0; i < 4; i++) {
        handle start = starts.at[i * 1000];
        handles queue = {0};
        int64_t sum = 0;
        push(&queue, start);
        at(g, start)->seen = round + i;
        at(g, start)->depth = 0;
        for (int64_t head = 0; head < queue.len; head++) {
            node *n = at(g, queue.at[head]);
            sum += n->depth;
            for (int64_t k = 0; k < n->next.len; k++) {
                node *to = get(g, n->next.at[k]);
                if (!to || to->seen == round + i) continue;
                to->seen = round + i;
                to->depth = n->depth + 1;
                push(&queue, n->next.at[k]);
            }
        }
        printf("%lld %lld %lld\n", (long long)at(g, start)->id, (long long)queue.len, (long long)sum);
        free(queue.at);
    }
    free(starts.at);
}

int main(void) {
    long long n, edges, seed;
    if (scanf("%lld %lld %lld", &n, &edges, &seed) != 3) return 1;
    pool g = build(n, edges, seed);
    walks(&g, 0);
    handles nodes = all(&g);
    int64_t left = nodes.len;
    for (int64_t i = 0; i < nodes.len; i++) {
        if (at(&g, nodes.at[i])->id % 3 != 1) continue;
        take(&g, nodes.at[i]);
        left--;
    }
    printf("left %lld\n", (long long)left);
    walks(&g, 4);
    for (int64_t i = 0; i < g.len; i++)
        if (g.slots[i].live) free(g.slots[i].value.next.at);
    free(nodes.at);
    free(g.slots);
}
