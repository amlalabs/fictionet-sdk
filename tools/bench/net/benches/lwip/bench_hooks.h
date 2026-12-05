#ifndef BENCH_HOOKS_H
#define BENCH_HOOKS_H

#include "lwip/ip4_addr.h"

struct netif;
struct netif *lwip_bench_route(const ip4_addr_t *src, const ip4_addr_t *dest);

#endif
