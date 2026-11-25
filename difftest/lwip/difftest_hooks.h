/* The hooks lwipopts.h names, included by lwIP's sources after their own
 * headers (LWIP_HOOK_FILENAME). */
#ifndef DIFFTEST_HOOKS_H
#define DIFFTEST_HOOKS_H

#include "lwip/ip_addr.h"

u32_t lwip_difftest_isn(const ip_addr_t *local_ip, u16_t local_port,
                        const ip_addr_t *remote_ip, u16_t remote_port);

#endif
