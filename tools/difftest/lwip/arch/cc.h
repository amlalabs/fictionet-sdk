/* The platform lwIP needs (src/include/lwip/arch.h): a hosted C library on a
 * little-endian machine. A failed lwIP assertion stops the run with its
 * message. */
#ifndef LWIP_ARCH_CC_H
#define LWIP_ARCH_CC_H

#include <stdio.h>
#include <stdlib.h>

#define LWIP_PLATFORM_DIAG(x) \
  do {                        \
    printf x;                 \
  } while (0)

#ifdef LWIP_DIFFTEST_ASSERT_LOG
/* Diagnosis only (built with CFLAGS=-DLWIP_DIFFTEST_ASSERT_LOG): a failed
 * assertion is printed with lwIP's clock and the run goes on, as with
 * LWIP_NOASSERT (lwIP's assertion conditions have no side effects). */
unsigned int sys_now(void);
extern const char *lwip_difftest_where;
#define LWIP_PLATFORM_ASSERT(x)                                               \
  do {                                                                        \
    fprintf(stderr,                                                           \
            "lwIP assertion \"%s\" failed at %s:%d at %u ms in %s (continuing)\n", \
            x, __FILE__, __LINE__, sys_now(), lwip_difftest_where);           \
  } while (0)
#else
#define LWIP_PLATFORM_ASSERT(x)                                              \
  do {                                                                       \
    fprintf(stderr, "lwIP assertion \"%s\" failed at %s:%d\n", x, __FILE__, \
            __LINE__);                                                       \
    abort();                                                                 \
  } while (0)

#endif

#endif
