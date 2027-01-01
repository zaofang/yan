// Two queries over generated tables held as columns: revenue by region and month of the orders in a range of days,
// through a hash join with the customers, and the items ordered most.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int64_t *customer, *item, *qty; double *price; int64_t *day; int64_t n; } orders;
typedef struct { int64_t region, month; double revenue; int64_t orders; } group;
typedef struct { int64_t id, qty; } item;

// An open-addressed map of int64 to the index of an entry, doubled at three quarters full.
typedef struct { int64_t *keys, *at; int64_t cap, len; } map;

static uint64_t hash(int64_t k) {
    uint64_t x = (uint64_t)k * 0x9E3779B97F4A7C15u;
    return x ^ (x >> 32);
}

static map map_new(int64_t cap) {
    map m = {malloc(8 * cap), malloc(8 * cap), cap, 0};
    for (int64_t i = 0; i < cap; i++) m.at[i] = -1;
    return m;
}

static int64_t *map_slot(map *m, int64_t key) {
    if (4 * (m->len + 1) > 3 * m->cap) {
        map big = map_new(2 * m->cap);
        for (int64_t i = 0; i < m->cap; i++) {
            if (m->at[i] < 0) continue;
            uint64_t h = hash(m->keys[i]) & (big.cap - 1);
            while (big.at[h] >= 0) h = (h + 1) & (big.cap - 1);
            big.keys[h] = m->keys[i];
            big.at[h] = m->at[i];
        }
        big.len = m->len;
        free(m->keys);
        free(m->at);
        *m = big;
    }
    uint64_t h = hash(key) & (m->cap - 1);
    while (m->at[h] >= 0 && m->keys[h] != key) h = (h + 1) & (m->cap - 1);
    if (m->at[h] < 0) m->keys[h] = key;
    return &m->at[h];
}

static void map_free(map *m) {
    free(m->keys);
    free(m->at);
}

static int64_t next(int64_t *x) {
    *x = (*x * 1103515245 + 12345) % 2147483648;
    return *x / 65536;
}

static orders make(int64_t n, int64_t customers, int64_t seed) {
    orders o = {malloc(8 * n), malloc(8 * n), malloc(8 * n), malloc(8 * n), malloc(8 * n), n};
    int64_t x = seed;
    for (int64_t i = 0; i < n; i++) {
        o.customer[i] = (next(&x) % customers) * 7 + 3;
        int64_t high = next(&x) * 32768;
        o.item[i] = (high + next(&x)) % 40000;
        o.qty[i] = next(&x) % 9 + 1;
        o.price[i] = (double)(next(&x) % 10000) / 100.0;
        o.day[i] = next(&x) % 730;
    }
    return o;
}

static int group_order(const void *p, const void *q) {
    const group *a = p, *b = q;
    if (a->revenue != b->revenue) return a->revenue > b->revenue ? -1 : 1;
    if (a->region != b->region) return a->region < b->region ? -1 : 1;
    return (a->month > b->month) - (a->month < b->month);
}

static int item_order(const void *p, const void *q) {
    const item *a = p, *b = q;
    if (a->qty != b->qty) return a->qty > b->qty ? -1 : 1;
    return (a->id > b->id) - (a->id < b->id);
}

static void by_region(const orders *o, int64_t customers) {
    map region = map_new(16), at = map_new(16);
    for (int64_t i = 0; i < customers; i++) {
        *map_slot(&region, i * 7 + 3) = (i * 31) % 25;
        region.len++;
    }
    group *groups = malloc(sizeof(group) * 64);
    int64_t cap = 64;
    for (int64_t i = 0; i < o->n; i++) {
        int64_t day = o->day[i];
        if (day < 90 || day >= 600) continue;
        int64_t r = *map_slot(&region, o->customer[i]), month = day / 30;
        int64_t *slot = map_slot(&at, r * 100 + month);
        if (*slot < 0) {
            if (at.len == cap) groups = realloc(groups, sizeof(group) * (cap *= 2));
            *slot = at.len++;
            groups[*slot] = (group){r, month, 0, 0};
        }
        groups[*slot].revenue += o->price[i] * (double)o->qty[i];
        groups[*slot].orders++;
    }
    qsort(groups, at.len, sizeof(group), group_order);
    printf("groups %lld\n", (long long)at.len);
    for (int i = 0; i < 10; i++)
        printf("%lld %lld %.2f %lld\n", (long long)groups[i].region, (long long)groups[i].month, groups[i].revenue, (long long)groups[i].orders);
    free(groups);
    map_free(&region);
    map_free(&at);
}

static void by_item(const orders *o) {
    map at = map_new(16);
    int64_t cap = 64;
    item *items = malloc(sizeof(item) * cap);
    for (int64_t i = 0; i < o->n; i++) {
        int64_t *slot = map_slot(&at, o->item[i]);
        if (*slot < 0) {
            if (at.len == cap) items = realloc(items, sizeof(item) * (cap *= 2));
            *slot = at.len++;
            items[*slot] = (item){o->item[i], 0};
        }
        items[*slot].qty += o->qty[i];
    }
    qsort(items, at.len, sizeof(item), item_order);
    printf("items %lld\n", (long long)at.len);
    for (int i = 0; i < 10; i++) printf("%lld %lld\n", (long long)items[i].id, (long long)items[i].qty);
    free(items);
    map_free(&at);
}

int main(void) {
    long long n, customers, seed;
    if (scanf("%lld %lld %lld", &n, &customers, &seed) != 3) return 1;
    orders o = make(n, customers, seed);
    by_region(&o, customers);
    by_item(&o);
    free(o.customer);
    free(o.item);
    free(o.qty);
    free(o.price);
    free(o.day);
}
