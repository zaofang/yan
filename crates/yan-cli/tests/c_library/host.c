#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

double yan_mix(uint8_t, double, bool, double);
int8_t yan_neg(int8_t);
void yan_say(int32_t);
int64_t yan_start(void);
int64_t yan_both(int64_t);
int64_t yan_natural(int64_t);
int64_t yan_deep(int64_t);
int64_t yan_six(int64_t);

static void *start(void *at) {
  int64_t s = 0;
  for (int i = 0; i < 1000; i++) s += yan_start();
  *(int64_t *)at = s;
  return 0;
}

int main(int n, char **args) {
  pthread_t t[8];
  int64_t s[8], all = 0;
  for (int i = 0; i < 8; i++) pthread_create(&t[i], 0, start, &s[i]);
  for (int i = 0; i < 8; i++) {
    pthread_join(t[i], 0);
    all += s[i];
  }
  yan_say(7);
  printf("%d %g %d\n", (int)all, yan_mix(200, 0.5, true, 0.25), yan_neg(-127));
  printf("%d %d %d\n", (int)yan_both(100000), (int)yan_natural(3), (int)yan_six(7));
  fflush(stdout);
  if (n > 1 && args[1][0] == 'p') yan_natural(-1);
  if (n > 1 && args[1][0] == 'd') yan_deep(1000000000);
  puts("end");
}
