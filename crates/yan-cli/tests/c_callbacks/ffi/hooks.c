#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct hook {
    int32_t (*f)(int8_t, int64_t, void *);
    void *ctx;
    void (*drop)(void *);
} hooks[4];
static int n;

void hook(int32_t (*f)(int8_t, int64_t, void *), void *ctx, void (*drop)(void *)) {
    hooks[n++] = (struct hook){f, ctx, drop};
}

int64_t fire(int64_t x) {
    int64_t sum = 0;
    for (int i = 0; i < n; i++)
        sum += hooks[i].f(-1, x, hooks[i].ctx);
    return sum;
}

int32_t unhook(void) {
    int32_t dropped = 0;
    for (; n > 0; dropped++) {
        n--;
        hooks[n].drop(hooks[n].ctx);
    }
    return dropped;
}

double fold(const double *xs, size_t len, double (*f)(double, int64_t, double, void *), void *ctx) {
    double acc = 0.5;
    for (size_t i = 0; i < len; i++)
        acc = f(acc, i, xs[i], ctx);
    return acc;
}

const int32_t *best(const int32_t *xs, size_t len,
                    const int32_t *(*pick)(const int32_t *, const int32_t *, bool, void *),
                    void *ctx) {
    const int32_t *top = NULL;
    for (size_t i = 0; i < len; i++)
        top = pick(top, &xs[i], i + 1 == len, ctx);
    return top;
}

bool all(size_t len, bool (*f)(size_t, void *), void *ctx) {
    for (size_t i = 0; i < len; i++)
        if (!f(i, ctx))
            return false;
    return true;
}

struct job {
    int64_t (*f)(int64_t, void *);
    void *ctx;
    int64_t in, out;
};

static void *work(void *p) {
    struct job *j = p;
    j->out = j->f(j->in, j->ctx);
    return NULL;
}

int64_t on_a_thread(int64_t in, int64_t (*f)(int64_t, void *), void *ctx) {
    struct job j = {f, ctx, in, 0};
    pthread_t t;
    if (pthread_create(&t, NULL, work, &j) != 0)
        return -1;
    pthread_join(t, NULL);
    return j.out;
}
