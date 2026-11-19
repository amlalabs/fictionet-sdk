/* Shim: rte_bswap16 from DPDK's <rte_byteorder.h>. */
#ifndef SHIM_RTE_BYTEORDER_H
#define SHIM_RTE_BYTEORDER_H
#include <stdint.h>
#define rte_bswap16(x) ((uint16_t)__builtin_bswap16(x))
#endif
