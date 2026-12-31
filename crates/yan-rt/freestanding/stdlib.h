#pragma once
#define exit(status) __builtin_trap()
#define abort() __builtin_trap()
