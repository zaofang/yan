#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct yan_world yan_world;
yan_world *yan_world_new(void);
void yan_world_free(yan_world *);
void yan_world_allow(yan_world *, const char *);
void yan_world_allow_read(yan_world *, const char *);
void yan_world_allow_var(yan_world *, const char *);

void w_say(const yan_world *, int64_t);
int64_t w_size(const yan_world *, const char *, int64_t);
int64_t w_var(const yan_world *, const char *, int64_t, int64_t *, int64_t);
int64_t w_plain(int64_t);

static int64_t size(const yan_world *w, const char *path) { return w_size(w, path, strlen(path)); }

static void *on_a_thread(void *w) {
  for (int i = 0; i < 100; i++)
    if (size(w, "in/a") != 3 || size(w, "out") != -1) return "another";
  return "the same";
}

int main(int n, char **args) {
  yan_world *w = yan_world_new();
  printf("%d\n", (int)w_plain(1));
  fflush(stdout);
  yan_world_allow(w, "io");
  w_say(w, 42);

  yan_world_allow_read(w, "in");
  printf("%d %d %d\n", (int)size(w, "in/a"), (int)size(w, "out"), (int)size(w, "in/../out"));
  pthread_t t[4];
  for (int i = 0; i < 4; i++) pthread_create(&t[i], 0, on_a_thread, w);
  for (int i = 0; i < 4; i++) {
    void *says;
    pthread_join(t[i], &says);
    printf("%s\n", (char *)says);
  }
  yan_world_allow_read(w, ".");
  printf("%d\n", (int)size(w, "out"));

  setenv("YAN_SEEN", "1234", 1);
  setenv("YAN_HIDDEN", "12345", 1);
  int64_t bump = 0;
  yan_world_allow_var(w, "YAN_SEEN");
  printf("%d\n", (int)w_var(w, "YAN_SEEN", 8, &bump, 1));
  fflush(stdout);
  printf("%d\n", (int)w_var(w, "YAN_HIDDEN", 10, &bump, 1));
  printf("%d\n", (int)bump);

  yan_world *other = yan_world_new();
  yan_world_allow(other, "fs");
  printf("%d\n", (int)size(other, "out"));
  fflush(stdout);
  if (n > 1 && !strcmp(args[1], "none")) w_say(other, 1);
  if (n > 1 && !strcmp(args[1], "null")) w_say(0, 1);
  if (n > 1 && !strcmp(args[1], "part")) {
    yan_world_allow_var(other, "YAN_SEEN");
    w_var(other, "YAN_SEEN", 8, &bump, 1);
  }
  if (n > 1 && !strcmp(args[1], "grant")) yan_world_allow(other, "");
  /* What a world of a library that another yan built starts with. */
  if (n > 1 && !strcmp(args[1], "made")) {
    yan_world_allow(other, "io");
    *(uint64_t *)other += 1;
    w_say(other, 1);
  }
  yan_world_free(other);
  yan_world_free(w);
  yan_world_free(0);
}
