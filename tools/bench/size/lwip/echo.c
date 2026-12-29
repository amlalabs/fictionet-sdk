/* The echo program on lwIP 2.1.3's raw API: port 7 of TCP and UDP. */

#include <string.h>

#include "lwip/etharp.h"
#include "lwip/ethip6.h"
#include "lwip/init.h"
#include "lwip/netif.h"
#include "lwip/tcp.h"
#include "lwip/timeouts.h"
#include "lwip/udp.h"
#include "netif/ethernet.h"

/* src/lwip.rs: room for a frame, or with length 0, sends it. */
typedef u8_t *(*send_fn)(void *card, u16_t len);

static struct netif card;
static void *send_card;
static send_fn send;
static u32_t now_ms, random_state;

u32_t sys_now(void) { return now_ms; }

unsigned lwip_echo_random(void) {
  return random_state = random_state * 1664525 + 1013904223;
}

static err_t link_output(struct netif *n, struct pbuf *p) {
  u8_t *frame = send(send_card, p->tot_len);
  LWIP_UNUSED_ARG(n);
  if (frame == NULL) return ERR_WOULDBLOCK;
  pbuf_copy_partial(p, frame, p->tot_len, 0);
  send(send_card, 0);
  return ERR_OK;
}

static err_t up(struct netif *n) {
  n->name[0] = 'e';
  n->name[1] = 'n';
  n->mtu = 1500;
  n->hwaddr_len = 6;
  memcpy(n->hwaddr, n->state, 6);
  n->output = etharp_output;
  n->output_ip6 = ethip6_output;
  n->linkoutput = link_output;
  n->flags = NETIF_FLAG_BROADCAST | NETIF_FLAG_ETHARP | NETIF_FLAG_ETHERNET |
             NETIF_FLAG_LINK_UP | NETIF_FLAG_IGMP | NETIF_FLAG_MLD6;
  return ERR_OK;
}

static err_t on_recv(void *arg, struct tcp_pcb *pcb, struct pbuf *p, err_t err) {
  struct pbuf *q;
  LWIP_UNUSED_ARG(arg);
  LWIP_UNUSED_ARG(err);
  if (p == NULL) return tcp_close(pcb);
  /* Refused data stays with lwIP, which offers it again. */
  if (p->tot_len > tcp_sndbuf(pcb)) return ERR_MEM;
  for (q = p; q != NULL; q = q->next)
    tcp_write(pcb, q->payload, q->len, TCP_WRITE_FLAG_COPY);
  tcp_recved(pcb, p->tot_len);
  pbuf_free(p);
  return ERR_OK;
}

static err_t on_accept(void *arg, struct tcp_pcb *pcb, err_t err) {
  LWIP_UNUSED_ARG(arg);
  if (err == ERR_OK && pcb != NULL) tcp_recv(pcb, on_recv);
  return ERR_OK;
}

static void on_udp(void *arg, struct udp_pcb *pcb, struct pbuf *p,
                   const ip_addr_t *from, u16_t port) {
  LWIP_UNUSED_ARG(arg);
  udp_sendto(pcb, p, from, port);
  pbuf_free(p);
}

void lwip_echo_new(const u8_t *mac, u32_t seed, u32_t ms, void *c, send_fn s) {
  ip4_addr_t address, mask, gateway;
  ip6_addr_t link_local;
  struct tcp_pcb *t;
  struct udp_pcb *u;
  random_state = seed;
  now_ms = ms;
  send_card = c;
  send = s;
  lwip_init();
  IP4_ADDR(&address, 10, 0, 0, 1);
  IP4_ADDR(&mask, 255, 255, 255, 0);
  ip4_addr_set_zero(&gateway);
  netif_add(&card, &address, &mask, &gateway, (void *)mac, up, ethernet_input);
  netif_set_default(&card);
  IP6_ADDR(&link_local, PP_HTONL(0xfe800000), 0, 0, PP_HTONL(1));
  ip6_addr_assign_zone(&link_local, IP6_UNICAST, &card);
  netif_ip6_addr_set(&card, 0, &link_local);
  netif_ip6_addr_set_state(&card, 0, IP6_ADDR_TENTATIVE);
  netif_set_ip6_autoconfig_enabled(&card, 1);
  netif_set_up(&card);
  t = tcp_new_ip_type(IPADDR_TYPE_ANY);
  tcp_bind(t, IP_ANY_TYPE, 7);
  tcp_accept(tcp_listen_with_backlog(t, 1), on_accept);
  u = udp_new_ip_type(IPADDR_TYPE_ANY);
  udp_bind(u, IP_ANY_TYPE, 7);
  udp_recv(u, on_udp, NULL);
}

void lwip_echo_input(u32_t ms, const u8_t *frame, u16_t len, void *c, send_fn s) {
  struct pbuf *p = pbuf_alloc(PBUF_RAW, len, PBUF_POOL);
  now_ms = ms;
  send_card = c;
  send = s;
  if (p == NULL) return;
  pbuf_take(p, frame, len);
  if (card.input(p, &card) != ERR_OK) pbuf_free(p);
}

void lwip_echo_poll(u32_t ms, void *c, send_fn s) {
  now_ms = ms;
  send_card = c;
  send = s;
  sys_check_timeouts();
}
