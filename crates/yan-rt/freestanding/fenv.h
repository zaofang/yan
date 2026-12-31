#pragma once
typedef int fexcept_t;
typedef int fenv_t;
enum { FE_INVALID = 1, FE_DIVBYZERO = 4, FE_OVERFLOW = 8, FE_UNDERFLOW = 16, FE_INEXACT = 32, FE_ALL_EXCEPT = 61 };
enum { FE_TONEAREST = 0, FE_DOWNWARD = 1, FE_UPWARD = 2, FE_TOWARDZERO = 3 };
static inline int fegetround(void) { return FE_TONEAREST; }
static inline int feclearexcept(int e) { (void)e; return 0; }
static inline int feraiseexcept(int e) { (void)e; return 0; }
static inline int fetestexcept(int e) { (void)e; return 0; }
static inline int fegetexceptflag(fexcept_t *f, int e) { (void)e; *f = 0; return 0; }
static inline int fesetexceptflag(const fexcept_t *f, int e) { (void)f; (void)e; return 0; }
static inline int feholdexcept(fenv_t *f) { *f = 0; return 0; }
static inline int fesetenv(const fenv_t *f) { (void)f; return 0; }
static inline int feupdateenv(const fenv_t *f) { (void)f; return 0; }
