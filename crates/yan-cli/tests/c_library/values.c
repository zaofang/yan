#include <stdio.h>
#include <string.h>

#include "lib.h"

int main(int n, char **args) {
  double xs[3] = {0.5, 1.5, 2.0};
  int32_t is[3] = {1, -2, 2000000000 / 2};
  bool bs[4] = {true, false, true, true};
  printf("%g %g\n", v_sum(xs, 3), v_sum(0, 0));
  v_double(is, 3);
  printf("%d %d %d\n", is[0], is[1], is[2]);
  printf("%d\n", (int)v_true(bs, 4));

  yan_str t;
  v_upper("n\xc3\xa9", 3, &t);
  printf("%s %d %d\n", t.ptr, (int)t.len, (int)t.ptr[t.len]);
  v_upper_free(&t);
  v_upper_free(&t);
  printf("%d %d\n", t.ptr == 0, (int)t.len);
  v_upper("dropped", 7, 0);

  yan_list_str ws;
  v_words("a bc def", 8, &ws);
  printf("%d %s %s\n", (int)ws.len, ws.ptr[0].ptr, ws.ptr[2].ptr);
  v_join(&ws, &t);
  printf("%s\n", t.ptr);
  v_join_free(&t);
  v_words("x y", 3, &ws);
  v_words_free(&ws);

  yan_option_i64 m;
  v_first(0, 0, &m);
  printf("%d\n", m.has);
  v_first((int64_t[]){-7, 8}, 2, &m);
  printf("%d %d\n", m.has, (int)m.value);

  p_Point p = {1.0, 2.0, {"here", 4, 4}}, q;
  yan_tuple2_f64_i8 d = {0.5, -3};
  v_move(&p, &d, &q);
  printf("%g %g %s\n", q.x, q.y, q.name.ptr);
  v_move_free(&q);

  p_Shape s = {0};
  printf("%g\n", v_area(&s));
  s.tag = 1;
  s.of.Circle.at = p;
  s.of.Circle.r = 2;
  printf("%g\n", v_area(&s));
  v_shape(3, 1, &s);
  printf("%d %d %g %s %g\n", s.tag, (int)s.of.Poly.points.len, s.of.Poly.points.ptr[2].x,
         s.of.Poly.points.ptr[2].name.ptr, v_area(&s));
  v_shape_free(&s);
  v_shape(5, 0, &s);
  printf("%d %g %s %d\n", s.tag, s.of.Circle.at.y, s.of.Circle.at.name.ptr, s.of.Circle.r);
  v_shape_free(&s);
  printf("%d %d\n", v_kind(3), v_kind(30));

  int64_t v = 0;
  p_Bad b;
  int32_t status = v_parse("123", 3, &v, &b);
  printf("%d %d\n", status, (int)v);
  printf("%d\n", v_parse("", 0, &v, &b));
  status = v_parse("12x", 3, &v, &b);
  printf("%d %d %d %s\n", status, b.tag, (int)b.of.At.index, b.of.At.text.ptr);
  v_parse_free_err(&b);
  printf("%d\n", v_parse("y", 1, 0, 0));

  yan_list_i64 h;
  p_Odd o;
  status = v_halve(8, &h, &o);
  printf("%d %d %d\n", status, (int)h.len, (int)h.ptr[1]);
  v_halve_free(&h);
  status = v_halve(7, &h, &o);
  printf("%d %d\n", status, (int)o.n);
  printf("%d %d\n", v_check(3), v_check(30));
  printf("%c %x\n", v_next('a'), v_next(0xd7fe));
  yan_union2_p_Kind_p_Odd e;
  printf("%d\n", v_either(0, &v, &e));
  status = v_either(1, &v, &e);
  printf("%d %d\n", status, e.of._0.value);
  status = v_either(2, &v, &e);
  printf("%d %d\n", status, (int)e.of._1.value.n);
  fflush(stdout);

  if (n < 2) return 0;
  if (!strcmp(args[1], "text")) v_upper("\xff", 1, &t);
  if (!strcmp(args[1], "length")) v_sum(xs, -1);
  if (!strcmp(args[1], "list")) {
    s.tag = 2;
    s.of.Poly.points = (yan_list_p_Point){0, -1, 0};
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
