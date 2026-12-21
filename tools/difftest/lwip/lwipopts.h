/* lwIP (upstream master a33328d0ee) built for the difftest: one host in-process, no OS (NO_SYS=1,
 * the raw callback API), frames handed to and from the harness in memory.
 * Everything not set here is lwIP's own default (src/include/lwip/opt.h). */
#ifndef LWIPOPTS_H
#define LWIPOPTS_H

#define NO_SYS 1
#define LWIP_TIMERS 1
#define SYS_LIGHTWEIGHT_PROT 0
#define LWIP_NETCONN 0
#define LWIP_SOCKET 0

/* lwIP's own heap and pools, sized so no run of the difftest runs out:
 * TCP_WRITE_FLAG_COPY takes send data from the heap, received frames sit in
 * pool pbufs until the application reads them. */
#define MEM_ALIGNMENT 8
#define MEM_SIZE (16 * 1024 * 1024)
#define MEMP_NUM_PBUF 256
#define MEMP_NUM_UDP_PCB 16
#define MEMP_NUM_TCP_PCB 128
#define MEMP_NUM_TCP_PCB_LISTEN 64
#define MEMP_NUM_TCP_SEG 8192
#define MEMP_NUM_REASSDATA 16
#define MEMP_NUM_FRAG_PBUF 64
#define MEMP_NUM_ARP_QUEUE 64
#define MEMP_NUM_ND6_QUEUE 64
#define PBUF_POOL_SIZE 4096
#define PBUF_POOL_BUFSIZE 1536

#define LWIP_ARP 1
#define LWIP_ETHERNET 1
#define LWIP_IPV4 1
#define LWIP_IPV6 1
#define IP_REASSEMBLY 1
#define IP_FRAG 1
#define LWIP_IPV6_FRAG 1
#define LWIP_IPV6_REASS 1
#define IP_REASS_MAX_PBUFS 64
/* 64-bit pointers do not fit lwIP's in-place IPv6 reassembly helper. */
#define IPV6_FRAG_COPYHEADER 1
/* TTL and hop limit 64, the harness's default for every stack (lwIP's own
 * default is 255, IP_DEFAULT_TTL in opt.h). */
#define IP_DEFAULT_TTL 64
#define LWIP_ICMP 1
#define LWIP_ICMP6 1
#define LWIP_RAW 0
#define LWIP_IGMP 1
#define LWIP_IPV6_MLD 1
#define LWIP_DHCP 1
#define LWIP_DNS 1
#define LWIP_UDP 1
#define LWIP_TCP 1

/* TCP: an MSS for 1500-octet Ethernet, a 64 KiB window (the harness's
 * default socket buffer) with window scaling negotiated (shift 0), and every
 * TCP extension lwIP has: timestamps, sending SACK, keep-alive. */
#define TCP_MSS 1460
#define LWIP_WND_SCALE 1
#define TCP_RCV_SCALE 0
#define TCP_WND 65535
#define TCP_SND_BUF 65535
#define TCP_SND_QUEUELEN 4096
#define TCP_SNDQUEUELOWAT 2048
#define TCP_QUEUE_OOSEQ 1
#define LWIP_TCP_SACK_OUT 1
#define LWIP_TCP_TIMESTAMPS 1
#define LWIP_TCP_KEEPALIVE 1
#define TCP_LISTEN_BACKLOG 1
#define LWIP_TCP_PCB_NUM_EXT_ARGS 1
#define LWIP_CALLBACK_API 1

#define LWIP_NETIF_LOOPBACK 0
#define LWIP_HAVE_LOOPIF 0
#define LWIP_SINGLE_NETIF 1
#define LWIP_STATS 0

/* Deterministic randomness (DNS ids and ports, DHCP xid, ND and MLD delays,
 * the first ephemeral port), seeded per host by the harness. LWIP_RAND takes
 * no argument, so the shim reads the host it runs (shim.c, `running`). */
unsigned int lwip_difftest_rand(void);
#define LWIP_RAND() ((u32_t)lwip_difftest_rand())

/* The ISN hook (src/core/tcp.c tcp_next_iss): without it lwIP takes
 * a counter advanced by tcp_ticks; with it, the harness's RFC 6528
 * generator, seeded per host so runs repeat. Like LWIP_RAND, it gets no
 * argument that could carry the host. */
#define LWIP_HOOK_FILENAME "difftest_hooks.h"
#define LWIP_HOOK_TCP_ISN lwip_difftest_isn

#endif
