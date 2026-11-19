/* Shim: no KASAN outside the kernel, as in a kernel built without it. */
#ifndef SHIM_LINUX_KASAN_CHECKS_H
#define SHIM_LINUX_KASAN_CHECKS_H
#define kasan_check_read(p, size) ((void)(p), (void)(size))
#endif
