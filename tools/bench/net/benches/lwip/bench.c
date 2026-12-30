/* The programs of the `against` and `goodput` benches on lwIP 2.1.3. For
 * `against`: a client and a server joined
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

/* ---- the goodput bench: the link is emulated by goodput.rs ---- */

struct flow {
  struct tcp_pcb *client;
  const u8_t *data;
  u8_t *got;
  size_t len, sent, read;
};

static struct flow flows[2];
static int nflows;
/* The clock of the run began here: lwIP's timers outlive a run. */
static u32_t begin_ms;

static err_t on_flow(void *arg, struct tcp_pcb *pcb, struct pbuf *p, err_t err) {
  struct flow *f = arg;
  LWIP_UNUSED_ARG(err);
  if (p == NULL) return ERR_OK;
  f->read += pbuf_copy_partial(p, f->got + f->read, p->tot_len, 0);
  tcp_recved(pcb, p->tot_len);
  pbuf_free(p);
  return ERR_OK;
}

static err_t on_flow_accept(void *arg, struct tcp_pcb *pcb, err_t err) {
  if (err != ERR_OK || pcb == NULL) return ERR_VAL;
  tcp_arg(pcb, arg);
  tcp_recv(pcb, on_flow);
  return ERR_OK;
}

/* The two ends, with no connection yet. lwIP does its TCP work every 250 ms
 * and retransmits at every second of those. `phase`, below 500, is how many
 * milliseconds of that have gone by when the run begins. */
int lwip_goodput_new(u32_t phase) {
  u32_t ticks;
  int r = lwip_bench_new(0, 0);
  tcp_close((struct tcp_pcb *)tcp_listen_pcbs.listen_pcbs);
  nflows = 0;
  /* A second later TCP's timer has seen that no connection is left and has
   * stopped, so every run begins alike. */
  now_ms += 1000;
  sys_check_timeouts();
  /* Up to the last retransmission tick, so the next one is two calls away.
   * The tick is then not 0, which lwIP takes for a segment it does not time. */
  do {
    ticks = tcp_ticks;
    tcp_tmr();
  } while (tcp_ticks == ticks);
  if (phase >= 250) tcp_tmr();
  /* The first connection starts the timer again. */
  begin_ms = now_ms + phase % 250;
  return r;
}

/* Opens a connection from port 10000 + n to port 80 + n that carries the
 * `len` octets of `data` to `got`. Both outlive the run. */
void lwip_goodput_flow(const u8_t *data, u8_t *got, size_t len) {
  struct flow *f = &flows[nflows];
  struct tcp_pcb *l = tcp_new_ip_type(IPADDR_TYPE_V4);
  f->data = data;
  f->got = got;
  f->len = len;
  f->sent = f->read = 0;
  tcp_bind(l, netif_ip_addr4(&b), (u16_t)(80 + nflows));
  l = tcp_listen(l);
  tcp_arg(l, f);
  tcp_accept(l, on_flow_accept);
  f->client = tcp_new_ip_type(IPADDR_TYPE_V4);
  tcp_bind(f->client, netif_ip_addr4(&a), (u16_t)(10000 + nflows));
  tcp_connect(f->client, netif_ip_addr4(&b), (u16_t)(80 + nflows), NULL);
  nflows++;
}

/* A packet that arrived at `side`: 0 the sender's, 1 the receiver's. */
void lwip_goodput_input(int side, const u8_t *packet, size_t len) {
  struct netif *n = side == 0 ? &a : &b;
  struct pbuf *p = pbuf_alloc(PBUF_RAW, (u16_t)len, PBUF_POOL);
  if (p == NULL) return;
  pbuf_take(p, packet, (u16_t)len);
  if (n->input(p, n) != ERR_OK) pbuf_free(p);
}

/* Runs the timers due `ms` into the run and writes what the send buffers
 * take. Gives the milliseconds to the next timer. */
u32_t lwip_goodput_poll(u32_t ms) {
  int i;
  now_ms = begin_ms + ms;
  sys_check_timeouts();
  for (i = 0; i < nflows; i++) {
    struct flow *f = &flows[i];
    if (f->client->state != ESTABLISHED) continue;
    while (f->sent < f->len && tcp_sndbuf(f->client) > 0) {
      size_t k = LWIP_MIN(LWIP_MIN(f->len - f->sent, tcp_sndbuf(f->client)), 0xffff);
      if (tcp_write(f->client, f->data + f->sent, (u16_t)k, TCP_WRITE_FLAG_COPY) != ERR_OK) break;
      f->sent += k;
    }
    tcp_output(f->client);
  }
  return sys_timeouts_sleeptime();
}

/* The next packet `side` sent, into `packet` of FRAME octets: its length, or
 * 0 for none. */
size_t lwip_goodput_output(int side, u8_t *packet) {
  struct ring *r = side == 0 ? &to_b : &to_a;
  unsigned slot = r->head % SLOTS;
  if (r->head == r->tail) return 0;
  r->head++;
  memcpy(packet, r->data[slot], r->len[slot]);
  return r->len[slot];
}

/* How many octets flow `i` has delivered. */
size_t lwip_goodput_read(int i) { return flows[i].read; }
