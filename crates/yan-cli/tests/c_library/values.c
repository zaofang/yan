#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { char *ptr; int64_t len, cap; } text;
typedef struct { text *ptr; int64_t len, cap; } texts;
typedef struct { int64_t *ptr; int64_t len, cap; } ints;
typedef struct { bool has; int64_t value; } maybe;
typedef struct { double x, y; text name; } point;
typedef struct { double x; int8_t y; } by;
typedef struct { point *ptr; int64_t len, cap; } points;
typedef struct {
  uint32_t tag;
  union { struct { point at; int32_t r; } circle; struct { points points; } poly; } of;
} shape;
typedef struct { uint32_t tag; union { struct { int64_t index; text text; } at; } of; } bad;
typedef struct { int64_t n; } odd;
typedef struct { uint32_t tag; union { struct { uint32_t value; } kind; struct { odd value; } odd; } of; } either;

double v_sum(const double *, int64_t);
void v_double(int32_t *, int64_t);
int64_t v_true(const bool *, int64_t);
void v_upper(const char *, int64_t, text *);
void v_upper_free(text *);
void v_words(const char *, int64_t, texts *);
void v_words_free(texts *);
void v_join(texts *, text *);
void v_join_free(text *);
void v_first(const int64_t *, int64_t, maybe *);
void v_move(const point *, const by *, point *);
void v_move_free(point *);
double v_area(const shape *);
void v_shape(int64_t, uint32_t, shape *);
void v_shape_free(shape *);
uint32_t v_kind(int64_t);
int32_t v_parse(const char *, int64_t, int64_t *, bad *);
void v_parse_free_err(bad *);
int32_t v_halve(int64_t, ints *, odd *);
void v_halve_free(ints *);
int32_t v_check(int64_t);
uint32_t v_next(uint32_t);
int32_t v_either(int64_t, int64_t *, either *);

int main(int n, char **args) {
  double xs[3] = {0.5, 1.5, 2.0};
  int32_t is[3] = {1, -2, 2000000000 / 2};
  bool bs[4] = {true, false, true, true};
  printf("%g %g\n", v_sum(xs, 3), v_sum(0, 0));
  v_double(is, 3);
  printf("%d %d %d\n", is[0], is[1], is[2]);
  printf("%d\n", (int)v_true(bs, 4));

  text t;
  v_upper("n\xc3\xa9", 3, &t);
  printf("%s %d %d\n", t.ptr, (int)t.len, (int)t.ptr[t.len]);
  v_upper_free(&t);
  v_upper_free(&t);
  printf("%d %d\n", t.ptr == 0, (int)t.len);
  v_upper("dropped", 7, 0);

  texts ws;
  v_words("a bc def", 8, &ws);
  printf("%d %s %s\n", (int)ws.len, ws.ptr[0].ptr, ws.ptr[2].ptr);
  v_join(&ws, &t);
  printf("%s\n", t.ptr);
  v_join_free(&t);
  v_words("x y", 3, &ws);
  v_words_free(&ws);

  maybe m;
  v_first(0, 0, &m);
  printf("%d\n", m.has);
  v_first((int64_t[]){-7, 8}, 2, &m);
  printf("%d %d\n", m.has, (int)m.value);

  point p = {1.0, 2.0, {"here", 4, 4}}, q;
  by d = {0.5, -3};
  v_move(&p, &d, &q);
  printf("%g %g %s\n", q.x, q.y, q.name.ptr);
  v_move_free(&q);

  shape s = {0};
  printf("%g\n", v_area(&s));
  s.tag = 1;
  s.of.circle.at = p;
  s.of.circle.r = 2;
  printf("%g\n", v_area(&s));
  v_shape(3, 1, &s);
  printf("%d %d %g %s %g\n", s.tag, (int)s.of.poly.points.len, s.of.poly.points.ptr[2].x,
         s.of.poly.points.ptr[2].name.ptr, v_area(&s));
  v_shape_free(&s);
  v_shape(5, 0, &s);
  printf("%d %g %s %d\n", s.tag, s.of.circle.at.y, s.of.circle.at.name.ptr, s.of.circle.r);
  v_shape_free(&s);
  printf("%d %d\n", v_kind(3), v_kind(30));

  int64_t v = 0;
  bad b;
  int32_t status = v_parse("123", 3, &v, &b);
  printf("%d %d\n", status, (int)v);
  printf("%d\n", v_parse("", 0, &v, &b));
  status = v_parse("12x", 3, &v, &b);
  printf("%d %d %d %s\n", status, b.tag, (int)b.of.at.index, b.of.at.text.ptr);
  v_parse_free_err(&b);
  printf("%d\n", v_parse("y", 1, 0, 0));

  ints h;
  odd o;
  status = v_halve(8, &h, &o);
  printf("%d %d %d\n", status, (int)h.len, (int)h.ptr[1]);
  v_halve_free(&h);
  status = v_halve(7, &h, &o);
  printf("%d %d\n", status, (int)o.n);
  printf("%d %d\n", v_check(3), v_check(30));
  printf("%c %x\n", v_next('a'), v_next(0xd7fe));
  either e;
  printf("%d\n", v_either(0, &v, &e));
  status = v_either(1, &v, &e);
  printf("%d %d\n", status, e.of.kind.value);
  status = v_either(2, &v, &e);
  printf("%d %d\n", status, (int)e.of.odd.value.n);
  fflush(stdout);

  if (n < 2) return 0;
  if (!strcmp(args[1], "text")) v_upper("\xff", 1, &t);
  if (!strcmp(args[1], "length")) v_sum(xs, -1);
  if (!strcmp(args[1], "list")) {
    s.tag = 2;
    s.of.poly.points = (points){0, -1, 0};
    v_area(&s);
  }
  if (!strcmp(args[1], "char")) v_next(0xd800);
  if (!strcmp(args[1], "tag")) v_shape(1, 2, &s);
  if (!strcmp(args[1], "union")) {
    s.tag = 9;
    v_area(&s);
  }
  puts("not here");
}
