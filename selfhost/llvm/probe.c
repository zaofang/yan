/* Calls every function that src/probe.yn builds and compares the results with values worked out by
 * hand. tools/llvm_probe.py links it with the object the probe writes. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define INT(name) int64_t i_##name(int64_t, int64_t);
INT(add) INT(sub) INT(mul) INT(udiv) INT(sdiv) INT(urem) INT(srem) INT(shl) INT(lshr) INT(ashr)
INT(and) INT(or) INT(xor)
int64_t tests(int64_t, int64_t), ftests(double, double), memory(int64_t), total(int64_t),
    placed(int64_t, int64_t),
    count(int64_t),
    pick(int64_t, int64_t, int64_t);
double f_add(double, double), f_sub(double, double), f_mul(double, double), f_div(double, double),
    f_rem(double, double), nan_or_neg(double), casts(double);

static int wrong;

static void same(const char *what, int64_t got, int64_t want) {
  if (got != want) {
    printf("%s: %lld, not %lld\n", what, (long long)got, (long long)want);
    wrong = 1;
  }
}

static int64_t bits(double x) {
  int64_t b;
  memcpy(&b, &x, 8);
  return b;
}

int main(void) {
  same("add", i_add(INT64_MAX, 1), INT64_MIN);
  same("sub", i_sub(3, 5), -2);
  same("mul", i_mul(-3, 7), -21);
  same("udiv", i_udiv(-1, 2), INT64_MAX);
  same("sdiv", i_sdiv(-7, 2), -3);
  same("urem", i_urem(-1, 10), 5);
  same("srem", i_srem(-7, 2), -1);
  same("shl", i_shl(3, 4), 48);
  same("lshr", i_lshr(-1, 63), 1);
  same("ashr", i_ashr(-16, 2), -4);
  same("and", i_and(12, 10), 8);
  same("or", i_or(12, 10), 14);
  same("xor", i_xor(12, 10), 6);
  /* eq ne ugt uge ult ule sgt sge slt sle, the lowest bit first */
  same("tests 5 5", tests(5, 5), 0x2a9);
  same("tests -1 1", tests(-1, 1), 0x30e);
  same("tests 1 2", tests(1, 2), 0x332);
  same("fadd", bits(f_add(0.1, 0.2)), 0x3fd3333333333334);
  same("fsub", bits(f_sub(1, 3)), bits(-2.0));
  same("fmul", bits(f_mul(-0.0, 5)), INT64_MIN);
  same("fdiv", bits(f_div(1, 0)), bits(INFINITY));
  same("frem", bits(f_rem(-7, 2)), bits(-1.0));
  /* oeq ogt oge olt ole one ord uno ueq une */
  same("ftests 1 1", ftests(1, 1), 0x155);
  same("ftests 2 1", ftests(2, 1), 0x266);
  same("ftests nan", ftests(NAN, 1), 0x380);
  same("nan", bits(nan_or_neg(NAN)), 0x7ff8000000000002);
  same("neg", bits(nan_or_neg(0)), INT64_MIN);
  /* 200 is -56 as a signed byte: -56 + 200, and 200 again */
  same("casts", bits(casts(200.75)), bits(344.0));
  /* 'n' is 110; 7 is added, then 117 is seen and exchanged for 2 */
  same("memory", memory(2), 119);
  same("total", total(40), 40);
  same("total again", total(2), 42);
  same("placed", placed(20, 22), 42);
  same("count", count(100000001), 0);
  same("pick 0", pick(0, 40, 2), 42);
  same("pick 0 over", pick(0, INT64_MAX, 2), INT64_MAX);
  same("pick 1", pick(1, 0, 21), 42);
  same("pick 2", pick(2, 0, 0), -1);
  puts(wrong ? "wrong" : "right");
  return wrong;
}
