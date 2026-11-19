/* Shim: swab32 from the kernel's byte-swap helpers, and the exports
 * the real <linux/kernel.h> brings in. */
#ifndef SHIM_LINUX_KERNEL_H
#define SHIM_LINUX_KERNEL_H
#include <linux/compiler.h>
#include <linux/bitops.h>
#include <linux/export.h>
#define swab32(x) __builtin_bswap32(x)
#endif
