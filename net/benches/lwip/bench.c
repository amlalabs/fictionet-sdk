/* The `against` bench's program on lwIP 2.1.3: a client and a server joined
 * by an in-memory link, as `program!` in against.rs builds for smoltcp and
 * fictionet_net. lwIP keeps its state in globals, so both ends are two
 * interfaces of one lwIP (10.0.0.1 and 10.0.0.2), each sending by its own
 * interface (the route-by-source hook). The link is two fixed rings of
 * frames: nothing is allocated per call outside lwIP's own pools and heap.
 *
 * The other stacks' sockets run with no delayed ACK. lwIP has no such
 * setting (its delayed ACK waits for the 250 ms timer or a second segment),
 * so the server's receive callback asks for the ACK now (tcp_ack_now), and
 * lwIP sends it at the end of the same input. */

#include <stdint.h>
#include <string.h>

#include "lwip/etharp.h"
#include "lwip/init.h"
#include "lwip/ip4.h"
#include "lwip/netif.h"
#include "lwip/pbuf.h"
#include "lwip/priv/tcp_priv.h"
#include "lwip/tcp.h"
#include "lwip/timeouts.h"
#include "lwip/udp.h"
#include "netif/ethernet.h"

static u32_t now_ms;

u32_t sys_now(void) { return now_ms; }

/* ---- the link ---- */

#define SLOTS 1024
#define FRAME 1600

struct ring {
  u16_t len[SLOTS];
  u8_t data[SLOTS][FRAME];
  unsigned head, tail;
};

static struct ring to_a, to_b;

static void put(struct ring *r, struct pbuf *p) {
  unsigned slot = r->tail % SLOTS;
  r->len[slot] = pbuf_copy_partial(p, r->data[slot], p->tot_len, 0);
  r->tail++;
}

static struct netif a, b;

static struct ring *ring_of(struct netif *n) { return n == &a ? &to_b : &to_a; }

static err_t out_ip(struct netif *n, struct pbuf *p, const ip4_addr_t *to) {
  LWIP_UNUSED_ARG(to);
  put(ring_of(n), p);
  return ERR_OK;
}

static err_t out_link(struct netif *n, struct pbuf *p) {
  put(ring_of(n), p);
  return ERR_OK;
}

static int ethernet;

static err_t setup(struct netif *n) {
  n->mtu = 1500;
  n->name[0] = 'b';
  n->name[1] = n == &a ? 'a' : 'b';
  if (ethernet) {
    n->hwaddr_len = 6;
    memset(n->hwaddr, 0, 6);
    n->hwaddr[0] = 2;
    n->hwaddr[5] = n == &a ? 1 : 2;
    n->flags = NETIF_FLAG_BROADCAST | NETIF_FLAG_ETHARP | NETIF_FLAG_ETHERNET;
    n->output = etharp_output;
    n->linkoutput = out_link;
  } else {
    n->output = out_ip;
  }
  return ERR_OK;
}

struct netif *lwip_bench_route(const ip4_addr_t *src, const ip4_addr_t *dest) {
  LWIP_UNUSED_ARG(dest);
  if (src == NULL) return NULL;
  if (ip4_addr_cmp(src, netif_ip4_addr(&a))) return &a;
  if (ip4_addr_cmp(src, netif_ip4_addr(&b))) return &b;
  return NULL;
}

/* Delivers what is on the ring to `n`. Gives how many frames. */
static int deliver(struct ring *r, struct netif *n) {
  int count = 0;
  while (r->head != r->tail) {
    unsigned slot = r->head % SLOTS;
    struct pbuf *p = pbuf_alloc(PBUF_RAW, r->len[slot], PBUF_POOL);
    r->head++;
    count++;
    if (p == NULL) continue;
    pbuf_take(p, r->data[slot], r->len[slot]);
    if (n->input(p, n) != ERR_OK) pbuf_free(p);
  }
  return count;
}

/* ---- the sockets ---- */

#define MAX 256

static struct tcp_pcb *clients[MAX];
static struct tcp_pcb *servers[MAX];
static int nservers, n_conn, next;
static size_t received;
static u8_t data[1460];
static u8_t sink[65535];
static struct udp_pcb *ua, *ub;

static err_t on_recv(void *arg, struct tcp_pcb *pcb, struct pbuf *p, err_t err) {
  LWIP_UNUSED_ARG(arg);
  LWIP_UNUSED_ARG(err);
  if (p == NULL) return ERR_OK;
  received += pbuf_copy_partial(p, sink, p->tot_len, 0);
  tcp_recved(pcb, p->tot_len);
  pbuf_free(p);
  tcp_ack_now(pcb);
  return ERR_OK;
}

static err_t on_accept(void *arg, struct tcp_pcb *pcb, err_t err) {
  LWIP_UNUSED_ARG(arg);
  if (err != ERR_OK || pcb == NULL || nservers == MAX) return ERR_VAL;
  servers[nservers++] = pcb;
  tcp_nagle_disable(pcb);
  tcp_recv(pcb, on_recv);
  return ERR_OK;
}

static void on_udp(void *arg, struct udp_pcb *pcb, struct pbuf *p,
                   const ip_addr_t *addr, u16_t port) {
  LWIP_UNUSED_ARG(arg);
  LWIP_UNUSED_ARG(pcb);
  LWIP_UNUSED_ARG(addr);
  LWIP_UNUSED_ARG(port);
  received += pbuf_copy_partial(p, sink, p->tot_len, 0);
  pbuf_free(p);
}

/* Polls both ends until the link is empty; gives the octets the server
 * read. */
static size_t settle(void) {
  received = 0;
  sys_check_timeouts();
  while (deliver(&to_a, &a) + deliver(&to_b, &b) > 0) {
  }
  return received;
}

static int started;

/* Ends the last world: every pcb and both interfaces go, lwIP stays up (it
 * keeps its timers and pools in globals that lwip_init would reset under the
 * pcbs still listed). */
static void teardown(void) {
  while (tcp_active_pcbs) tcp_abandon(tcp_active_pcbs, 0);
  while (tcp_tw_pcbs) tcp_abandon(tcp_tw_pcbs, 0);
  while (tcp_listen_pcbs.listen_pcbs)
    tcp_close((struct tcp_pcb *)tcp_listen_pcbs.listen_pcbs);
  while (tcp_bound_pcbs) tcp_close(tcp_bound_pcbs);
  if (ua) udp_remove(ua);
  if (ub) udp_remove(ub);
  ua = ub = NULL;
  netif_remove(&a);
  netif_remove(&b);
  memset(&a, 0, sizeof(a));
  memset(&b, 0, sizeof(b));
  to_a.head = to_a.tail = 0;
  to_b.head = to_b.tail = 0;
  nservers = 0;
  next = 0;
}

/* `n` connections, open, and a UDP socket on each end, on an IP link
 * (`eth` 0) or an Ethernet one. Returns 0 when all are connected. */
int lwip_bench_new(int n, int eth) {
  ip4_addr_t addr, mask, gw;
  struct tcp_pcb *l;
  int i;
  if (n > MAX) return -1;
  if (started) teardown(); else lwip_init();
  started = 1;
  ethernet = eth;
  IP4_ADDR(&mask, 255, 255, 255, 0);
  ip4_addr_set_zero(&gw);
  IP4_ADDR(&addr, 10, 0, 0, 1);
  netif_add(&a, &addr, &mask, &gw, NULL, setup, eth ? ethernet_input : ip4_input);
  IP4_ADDR(&addr, 10, 0, 0, 2);
  netif_add(&b, &addr, &mask, &gw, NULL, setup, eth ? ethernet_input : ip4_input);
  netif_set_up(&a);
  netif_set_link_up(&a);
  netif_set_up(&b);
  netif_set_link_up(&b);
  memset(data, 7, sizeof(data));
  l = tcp_new_ip_type(IPADDR_TYPE_V4);
  tcp_bind(l, netif_ip_addr4(&b), 80);
  l = tcp_listen(l);
  tcp_accept(l, on_accept);
  n_conn = n;
  for (i = 0; i < n; i++) {
    ip_addr_t to;
    clients[i] = tcp_new_ip_type(IPADDR_TYPE_V4);
    tcp_nagle_disable(clients[i]);
    tcp_bind(clients[i], netif_ip_addr4(&a), (u16_t)(10000 + i));
    IP_ADDR4(&to, 10, 0, 0, 2);
    tcp_connect(clients[i], &to, 80, NULL);
    settle();
  }
  ua = udp_new_ip_type(IPADDR_TYPE_V4);
  udp_bind(ua, netif_ip_addr4(&a), 5000);
  ub = udp_new_ip_type(IPADDR_TYPE_V4);
  udp_bind(ub, netif_ip_addr4(&b), 5001);
  udp_recv(ub, on_udp, NULL);
  for (i = 0; i < 4; i++) settle();
  for (i = 0; i < n; i++)
    if (clients[i]->state != ESTABLISHED) return -2;
  return nservers == n ? 0 : -3;
}

/* One write of `len` octets on the next connection, carried to the end.
 * Gives the octets the server read. */
size_t lwip_bench_segment(size_t len) {
  struct tcp_pcb *c = clients[next];
  size_t read;
  next = (next + 1) % n_conn;
  now_ms++;
  if (tcp_write(c, data, (u16_t)len, TCP_WRITE_FLAG_COPY) != ERR_OK) return 0;
  tcp_output(c);
  read = settle();
  /* The data was acknowledged within the call, as on the other stacks. */
  return c->unacked == NULL && c->unsent == NULL ? read : 0;
}

/* One 64-octet datagram from client to server, read. */
size_t lwip_bench_datagram(void) {
  ip_addr_t to;
  struct pbuf *p;
  now_ms++;
  p = pbuf_alloc(PBUF_TRANSPORT, 64, PBUF_RAM);
  if (p == NULL) return 0;
  pbuf_take(p, data, 64);
  IP_ADDR4(&to, 10, 0, 0, 2);
  udp_sendto(ua, p, &to, 5001);
  pbuf_free(p);
  return settle();
}
