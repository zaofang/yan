#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct yan_world yan_world;
yan_world *yan_world_new(void);
void yan_world_free(yan_world *);
void yan_world_allow_read(yan_world *, const char *);
void yan_world_allow_var(yan_world *, const char *);

int64_t w_size(const yan_world *, const char *, int64_t);

/* The most memory that the process had, in KB. */
static long peak(void) {
  char line[256];
  long kb = 0;
  FILE *f = fopen("/proc/self/status", "r");
  while (fgets(line, sizeof line, f))
    if (sscanf(line, "VmHWM: %ld", &kb) == 1) break;
  fclose(f);
  return kb;
}

static void *on_a_thread(void *w) { return (void *)(intptr_t)w_size(w, "a", 1); }

static int rounds(int worlds, int threads) {
  for (int i = 0; i < worlds; i++) {
    yan_world *w = yan_world_new();
    yan_world_allow_read(w, ".");
    yan_world_allow_var(w, "HOME");
    if (i % 100 == 0 && w_size(w, "a", 1) != 3) return 0;
    yan_world_free(w);
  }
  yan_world *w = yan_world_new();
  yan_world_allow_read(w, ".");
  for (int i = 0; i < threads; i++) {
    pthread_t t;
    void *n;
    pthread_create(&t, 0, on_a_thread, w);
    pthread_join(t, &n);
    if ((intptr_t)n != 3) return 0;
  }
  yan_world_free(w);
  return 1;
}

int main(void) {
  if (!rounds(2000, 100)) return 1;
  long before = peak();
  if (!rounds(200000, 3000)) return 1;
  long more = peak() - before;
  if (more < 2000) puts("no more");
  else printf("%ld KB more\n", more);
}
