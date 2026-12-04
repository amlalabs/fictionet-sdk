/* Shim: the macros rte_cksum.h uses from DPDK's <rte_common.h>, as DPDK
 * defines them. */
#ifndef SHIM_RTE_COMMON_H
#define SHIM_RTE_COMMON_H
#include <stdint.h>
#include <stddef.h>
/* memcpy as the builtin clang lowers <string.h>'s memcpy to, so the
 * header needs no C library headers for the target. */
#define memcpy(d, s, n) __builtin_memcpy(d, s, n)
#define RTE_PTR_ADD(ptr, x) ((void *)((uintptr_t)(ptr) + (x)))
#define RTE_ALIGN_FLOOR(val, align) \
	(__typeof__(val))((val) & (~((__typeof__(val))((align) - 1))))
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)
#define RTE_ASSERT(exp) do {} while (0)
#endif
