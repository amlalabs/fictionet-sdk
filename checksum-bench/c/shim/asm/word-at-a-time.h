/* Shim: x86's load_unaligned_zeropad, the same single `mov` without the
 * kernel's exception-table entry (which zero-pads a load that faults on a
 * following unmapped page; the benchmark's buffers leave room after every
 * message, so no load here can fault). */
#ifndef SHIM_ASM_WORD_AT_A_TIME_H
#define SHIM_ASM_WORD_AT_A_TIME_H
#include <linux/bitops.h>
static inline unsigned long load_unaligned_zeropad(const void *addr)
{
	unsigned long ret;

	asm volatile(
		"1:	mov %[mem], %[ret]\n"
		"2:\n"
		: [ret] "=r" (ret)
		: [mem] "m" (*(unsigned long *)addr));

	return ret;
}
#endif
