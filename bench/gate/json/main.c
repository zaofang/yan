// A service that answers one JSON request a line: an order is added to its user's account, or an account is read.
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { char *at; int64_t len; } text;
typedef struct { text sku; int64_t qty; double price; } item;
typedef struct { int64_t id; text op, user; item *items; int64_t count; } request;
typedef struct { text user; uint64_t hash; int64_t orders, units, cents; } account;
typedef struct { account *slots; int64_t cap, len; } accounts;

// Reads one JSON value; false is a syntax error or a value of another type.
typedef struct { const char *at, *end; } reader;

static int peek(reader *r) {
    while (r->at < r->end && (*r->at == ' ' || *r->at == '\t' || *r->at == '\n' || *r->at == '\r')) r->at++;
    return r->at < r->end ? *r->at : -1;
}

static bool eat(reader *r, char c) {
    if (peek(r) != c) return false;
    r->at++;
    return true;
}

static bool unit(reader *r, uint32_t *u) {
    if (r->end - r->at < 4) return false;
    *u = 0;
    for (int i = 0; i < 4; i++) {
        char c = *r->at++;
        int d = c >= '0' && c <= '9' ? c - '0' : (c | 32) >= 'a' && (c | 32) <= 'f' ? (c | 32) - 'a' + 10 : -1;
        if (d < 0) return false;
        *u = *u * 16 + d;
    }
    return true;
}

static char *put(char *to, uint32_t c) {
    if (c < 0x80) return *to++ = c, to;
    if (c < 0x800) return *to++ = 0xC0 | c >> 6, *to++ = 0x80 | (c & 63), to;
    if (c < 0x10000) return *to++ = 0xE0 | c >> 12, *to++ = 0x80 | (c >> 6 & 63), *to++ = 0x80 | (c & 63), to;
    return *to++ = 0xF0 | c >> 18, *to++ = 0x80 | (c >> 12 & 63), *to++ = 0x80 | (c >> 6 & 63), *to++ = 0x80 | (c & 63), to;
}

static bool string(reader *r, text *out) {
    if (!eat(r, '"')) return false;
    const char *from = r->at;
    while (r->at < r->end && *r->at != '"' && *r->at != '\\' && (unsigned char)*r->at >= 32) r->at++;
    const char *stop = r->at;
    while (stop < r->end && *stop != '"') stop += *stop == '\\' ? 2 : 1;
    if (stop >= r->end) return false;
    free(out->at);
    char *to = out->at = malloc(stop - from + 1);
    memcpy(to, from, r->at - from);
    to += r->at - from;
    while (*r->at != '"') {
        unsigned char c = *r->at++;
        if (c < 32) return false;
        if (c != '\\') {
            *to++ = c;
            continue;
        }
        uint32_t high, low;
        switch (c = *r->at++) {
        case '"': case '\\': case '/': *to++ = c; break;
        case 'b': *to++ = '\b'; break;
        case 'f': *to++ = '\f'; break;
        case 'n': *to++ = '\n'; break;
        case 'r': *to++ = '\r'; break;
        case 't': *to++ = '\t'; break;
        case 'u':
            if (!unit(r, &high) || (high >= 0xDC00 && high < 0xE000)) return false;
            if (high >= 0xD800 && high < 0xDC00) {
                if (r->end - r->at < 2 || *r->at++ != '\\' || *r->at++ != 'u' || !unit(r, &low)) return false;
                if (low < 0xDC00 || low > 0xDFFF) return false;
                high = 0x10000 + ((high - 0xD800) << 10) + (low - 0xDC00);
            }
            to = put(to, high);
            break;
        default: return false;
        }
    }
    r->at++;
    out->len = to - out->at;
    return true;
}

static bool whole(reader *r, int64_t *out) {
    bool minus = eat(r, '-');
    uint64_t v = 0;
    const char *from = r->at;
    while (r->at < r->end && *r->at >= '0' && *r->at <= '9') {
        if (v > (UINT64_MAX - 9) / 10) return false;
        v = v * 10 + (*r->at++ - '0');
    }
    if (r->at == from || v > (uint64_t)INT64_MAX + minus) return false;
    *out = minus ? -v : v;
    return r->at == r->end || (*r->at != '.' && (*r->at | 32) != 'e');
}

static bool number(reader *r, double *out) {
    int c = peek(r);
    if (c != '-' && (c < '0' || c > '9')) return false;
    char *end;
    *out = strtod(r->at, &end);
    r->at = end;
    return true;
}

static bool is(text t, const char *s) { return t.len == (int64_t)strlen(s) && memcmp(t.at, s, t.len) == 0; }

static bool read_item(reader *r, text *key, item *out) {
    int seen = 0;
    if (!eat(r, '{')) return false;
    do {
        if (!string(r, key) || !eat(r, ':')) return false;
        if (is(*key, "sku")) {
            if (!string(r, &out->sku)) return false;
            seen |= 1;
        } else if (is(*key, "qty")) {
            if (!whole(r, &out->qty)) return false;
            seen |= 2;
        } else if (is(*key, "price")) {
            if (!number(r, &out->price)) return false;
            seen |= 4;
        } else {
            return false;
        }
    } while (eat(r, ','));
    return eat(r, '}') && seen == 7;
}

static bool read_items(reader *r, text *key, request *out) {
    int64_t cap = 0;
    if (!eat(r, '[')) return false;
    if (eat(r, ']')) return true;
    do {
        if (out->count == cap) out->items = realloc(out->items, sizeof(item) * (cap = cap ? 2 * cap : 4));
        item *x = &out->items[out->count++];
        *x = (item){0};
        if (!read_item(r, key, x)) return false;
    } while (eat(r, ','));
    return eat(r, ']');
}

static bool read_request(reader *r, text *key, request *out) {
    int seen = 0;
    if (!eat(r, '{')) return false;
    do {
        if (!string(r, key) || !eat(r, ':')) return false;
        if (is(*key, "id")) {
            if (!whole(r, &out->id)) return false;
            seen |= 1;
        } else if (is(*key, "op")) {
            if (!string(r, &out->op)) return false;
            seen |= 2;
        } else if (is(*key, "user")) {
            if (!string(r, &out->user)) return false;
            seen |= 4;
        } else if (is(*key, "items")) {
            if (!read_items(r, key, out)) return false;
            seen |= 8;
        } else {
            return false;
        }
    } while (eat(r, ','));
    return eat(r, '}') && seen == 15 && peek(r) < 0;
}

static account *slot(accounts *m, text user, uint64_t hash) {
    for (uint64_t i = hash & (m->cap - 1);; i = (i + 1) & (m->cap - 1)) {
        account *a = &m->slots[i];
        if (!a->user.at || (a->hash == hash && a->user.len == user.len && memcmp(a->user.at, user.at, user.len) == 0)) return a;
    }
}

static uint64_t hash_of(text t) {
    uint64_t h = 14695981039346656037u;
    for (int64_t i = 0; i < t.len; i++) h = (h ^ (unsigned char)t.at[i]) * 1099511628211u;
    return h;
}

static account *account_of(accounts *m, text user, bool add) {
    uint64_t hash = hash_of(user);
    account *a = slot(m, user, hash);
    if (a->user.at || !add) return a;
    if (4 * (m->len + 1) > 3 * m->cap) {
        accounts big = {calloc(2 * m->cap, sizeof(account)), 2 * m->cap, m->len};
        for (int64_t i = 0; i < m->cap; i++)
            if (m->slots[i].user.at) *slot(&big, m->slots[i].user, m->slots[i].hash) = m->slots[i];
        free(m->slots);
        *m = big;
        a = slot(m, user, hash);
    }
    *a = (account){{malloc(user.len + 1), user.len}, hash, 0, 0, 0};
    memcpy(a->user.at, user.at, user.len);
    m->len++;
    return a;
}

static void quoted(text t) {
    putchar('"');
    for (int64_t i = 0; i < t.len; i++) {
        unsigned char c = t.at[i];
        if (c == '"' || c == '\\') putchar('\\'), putchar(c);
        else if (c == '\n') fputs("\\n", stdout);
        else if (c == '\r') fputs("\\r", stdout);
        else if (c == '\t') fputs("\\t", stdout);
        else if (c == '\b') fputs("\\b", stdout);
        else if (c == '\f') fputs("\\f", stdout);
        else if (c < 32) printf("\\u%04x", c);
        else putchar(c);
    }
    putchar('"');
}

static void answer(const request *r, accounts *all) {
    bool add = is(r->op, "add");
    account *a = account_of(all, r->user, add);
    if (add) {
        a->orders++;
        for (int64_t i = 0; i < r->count; i++) {
            a->units += r->items[i].qty;
            a->cents += r->items[i].qty * (int64_t)round(r->items[i].price * 100.0);
        }
    }
    printf("{\"id\":%lld,\"ok\":%s,\"user\":", (long long)r->id, a->user.at ? "true" : "false");
    quoted(r->user);
    printf(",\"orders\":%lld,\"units\":%lld,\"cents\":%lld}\n", (long long)a->orders, (long long)a->units, (long long)a->cents);
}

int main(void) {
    int64_t len = 0, cap = 1 << 16;
    char *all = malloc(cap + 1);
    for (size_t got; (got = fread(all + len, 1, cap - len, stdin)) > 0;) {
        len += got;
        if (len == cap) all = realloc(all, (cap *= 2) + 1);
    }
    all[len] = 0;
    accounts users = {calloc(16, sizeof(account)), 16, 0};
    text key = {0};
    for (char *at = all; at < all + len;) {
        char *end = memchr(at, '\n', all + len - at);
        if (!end) end = all + len;
        reader r = {at, end};
        request q = {0};
        if (read_request(&r, &key, &q)) answer(&q, &users);
        else puts("{\"error\":\"bad request\"}");
        free(q.op.at);
        free(q.user.at);
        for (int64_t i = 0; i < q.count; i++) free(q.items[i].sku.at);
        free(q.items);
        at = end + 1;
    }
    for (int64_t i = 0; i < users.cap; i++) free(users.slots[i].user.at);
    free(users.slots);
    free(key.at);
    free(all);
}
