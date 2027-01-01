struct strings;
int gcd(int a, int b);
long strings_sum(const long *xs, int n);
void strings_close(struct strings *s);
struct strings *strings_open(const char *name);
const char *strings_last(const struct strings *s);
void strings_size(const struct strings *s, int *w, int *h);
