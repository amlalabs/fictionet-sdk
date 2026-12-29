/* lwIP 2.1.3 for the `against` and `goodput` benches: NO_SYS=1 (the raw callback API),
 * IPv4 only, two interfaces in one lwIP (lwIP keeps its state in globals),
 * every checksum written and checked (lwIP's default), assertions off as in
 * a production build. Unset options are lwIP's defaults (opt.h). */
#ifndef LWIPOPTS_H
#define LWIPOPTS_H

#define NO_SYS 1
#define LWIP_TIMERS 1
#define SYS_LIGHTWEIGHT_PROT 0
#define LWIP_NETCONN 0
#define LWIP_SOCKET 0
#define LWIP_NOASSERT 1

#define MEM_ALIGNMENT 8
#define MEM_SIZE (8 * 1024 * 1024)
#define MEMP_NUM_PBUF 64
#define MEMP_NUM_UDP_PCB 4
#define MEMP_NUM_TCP_PCB 600
#define MEMP_NUM_TCP_PCB_LISTEN 2
#define MEMP_NUM_TCP_SEG 4096
#define PBUF_POOL_SIZE 1024
#define PBUF_POOL_BUFSIZE 1536

#define LWIP_IPV4 1
#define LWIP_IPV6 0
#define LWIP_ARP 1
#define LWIP_ETHERNET 1
#define LWIP_ICMP 1
#define LWIP_RAW 0
#define LWIP_DHCP 0
#define LWIP_DNS 0
#define LWIP_IGMP 0
#define LWIP_UDP 1
#define LWIP_TCP 1
#define LWIP_SINGLE_NETIF 0
#define LWIP_NETIF_LOOPBACK 0
#define LWIP_HAVE_LOOPIF 0
#define LWIP_STATS 0

/* As the other stacks' sockets: 64 KiB buffers in the `against` bench, MSS
 * for a 1500-octet MTU, no timestamps. */
#define TCP_MSS 1460
#ifdef BENCH_GOODPUT
/* As the other stacks' sockets in the goodput bench: 1 MiB buffers. */
#define LWIP_WND_SCALE 1
#define TCP_RCV_SCALE 5
#define TCP_WND (1024 * 1024)
#define TCP_SND_BUF (1024 * 1024)
#define TCP_SND_QUEUELEN 4096
#define TCP_SNDLOWAT 32768
#else
#define TCP_WND 65535
#define TCP_SND_BUF 65535
#define TCP_SND_QUEUELEN 512
#endif
#define TCP_LISTEN_BACKLOG 0
#define LWIP_TCP_TIMESTAMPS 0

/* Each end's packets leave by its own interface (both are on 10.0.0.0/24). */
#define LWIP_HOOK_FILENAME "bench_hooks.h"
#define LWIP_HOOK_IP4_ROUTE_SRC(src, dest) lwip_bench_route((src), (dest))

#endif
