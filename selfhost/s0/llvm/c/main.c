/* Links the object the spike writes and calls its `add` (#1508). */
#include <inttypes.h>
#include <stdio.h>

int64_t add(int64_t, int64_t);

int main(void) {
  printf("add(40, 2) = %" PRId64 "\n", add(40, 2));
  printf("add(-9000000000, 1) = %" PRId64 "\n", add(-9000000000, 1));
  return 0;
}
