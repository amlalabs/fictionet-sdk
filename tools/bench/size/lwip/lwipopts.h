/* One TCP and one UDP echo, IPv4 and IPv6, with 2 KiB buffers, and tables as
 * near to those of the Fictionet program as lwIP's options go. */
#ifndef LWIPOPTS_H
#define LWIPOPTS_H

#define NO_SYS 1
#define SYS_LIGHTWEIGHT_PROT 0
#define LWIP_NETCONN 0
#define LWIP_SOCKET 0
#define LWIP_NOASSERT 1
#define LWIP_STATS 0
#define LWIP_RAW 0
#define LWIP_SINGLE_NETIF 1
#define LWIP_DHCP 0
#define LWIP_DNS 0

/* The send buffer is smaller than lwIP asks for: two segments. */
#define LWIP_DISABLE_TCP_SANITY_CHECKS 1

#define MEM_ALIGNMENT __SIZEOF_POINTER__
#define MEM_SIZE 4096
#define MEMP_NUM_PBUF 8
#define MEMP_NUM_UDP_PCB 1
#define MEMP_NUM_TCP_PCB 1
#define MEMP_NUM_TCP_PCB_LISTEN 1
#define MEMP_NUM_TCP_SEG 8
#define MEMP_NUM_REASSDATA 4
#define PBUF_POOL_SIZE 4
#define PBUF_POOL_BUFSIZE 1536

#define LWIP_IPV4 1
#define IP_REASSEMBLY 1
#define IP_FRAG 1
#define LWIP_IGMP 1
#define ARP_TABLE_SIZE 8
#define LWIP_IPV6 1
#define LWIP_IPV6_REASS 1
#define LWIP_IPV6_FRAG 1
#define LWIP_IPV6_MLD 1
#define LWIP_IPV6_AUTOCONFIG 1
#define LWIP_ND6_NUM_NEIGHBORS 8

#define TCP_MSS 1460
#define TCP_WND 2048
#define TCP_SND_BUF 2048
#define TCP_SND_QUEUELEN 8
#define TCP_QUEUE_OOSEQ 1
#define LWIP_TCP_TIMESTAMPS 1
#define LWIP_TCP_SACK_OUT 1
#define LWIP_TCP_KEEPALIVE 1
#define LWIP_WND_SCALE 1
#define TCP_RCV_SCALE 0

unsigned lwip_echo_random(void);
#define LWIP_RAND() lwip_echo_random()

#endif
