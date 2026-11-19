/* Shim: of <net/checksum.h>, the vendored files need only the
 * architecture's <asm/checksum.h> and the byte order helpers. */
#ifndef SHIM_NET_CHECKSUM_H
#define SHIM_NET_CHECKSUM_H
#include <linux/compiler.h>
#include <asm/byteorder.h>
#include <asm/checksum.h>
#endif
