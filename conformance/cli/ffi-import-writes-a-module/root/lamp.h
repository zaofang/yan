#include "lamp_types.h"
#define LAMP_MAX 16
#define LAMP_NAME "lamp"
#define LAMP_TWICE(x) ((x) * 2)
enum lamp_color { LAMP_COLOR_RED, LAMP_COLOR_GREEN };
enum lamp_flag { LAMP_DIM = 1, LAMP_WARM = 4 };
struct lamp_rgb { unsigned char r, g, b; };
struct lamp_bits { unsigned on : 1; int level : 5; };
union lamp_word { int i; float f; };
typedef struct lamp lamp_t;

void lamp_free(lamp_t *l);
lamp_t *lamp_new(const char *name __null_terminated __noescape) __attribute__((malloc(lamp_free)));
int lamp_sum(const int *__counted_by(n) __noescape xs, lamp_count n);
void lamp_clear(void *__sized_by(n) __noescape to, int n);
int lamp_read(const int *xs, int n);
int lamp_mix(struct lamp_rgb a, enum lamp_color c);
int lamp_put(struct lamp_place p);
double lamp_scale(double x) __attribute__((const));
int lamp_parse(const char *s __null_terminated __noescape, double *result __noescape)
    __attribute__((access(write_only, 2)));
int lamp_log(const char *_Nonnull fmt, ...);
int type(int in);
extern int lamp_debug;
static inline int lamp_same(int x) { return x; }
long double lamp_long(void);
