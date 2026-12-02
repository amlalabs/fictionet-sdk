/* lwIP as one difftest host: its raw callback API (NO_SYS=1) behind
 * the calls `difftest/src/lwip.rs` makes, shaped like smoltcp's sockets so
 * the harness drives it as it drives the other stacks.
 *
 * lwIP keeps its state in globals, many of them file statics lwip_init
 * does not reset (tcp.c's timer count and ephemeral port, ip4.c's IP id,
 * ...). So lwIP and this shim are built into a shared library that the Rust
 * side loads afresh for every host and unloads at its end: each host starts
 * from lwip_init in a fresh copy of every global, whatever ran before it.
 *
 * Sockets behave as smoltcp's do: a listening socket becomes the first
 * connection it accepts (its listener is then closed), CLOSE sends a FIN and
 * keeps receiving (tcp_shutdown of the sending side), RECEIVE reads what the
 * recv callback queued and opens the window by as much (tcp_recved). */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "lwip/dhcp.h"
#include "lwip/dns.h"
#include "lwip/etharp.h"
#include "lwip/init.h"
#include "lwip/ip_addr.h"
#include "lwip/netif.h"
#include "lwip/pbuf.h"
#include "lwip/priv/tcp_priv.h"
#include "lwip/tcp.h"
#include "lwip/timeouts.h"
#include "lwip/udp.h"
#include "netif/ethernet.h"
#include "lwip/ethip6.h"
#include "lwip/nd6.h"

/* ---- time and randomness ---- */

/* lwIP's clock in ms, 0 at the host's start. */
static u32_t clock_ms;
static uint64_t rand_state;
static uint64_t isn_secret;

u32_t sys_now(void) { return clock_ms; }

static uint64_t mix(uint64_t x) {
  x += 0x9e3779b97f4a7c15ull;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
  return x ^ (x >> 31);
}

unsigned int lwip_difftest_rand(void) {
  rand_state = mix(rand_state);
  return (unsigned int)(rand_state >> 32);
}

/* RFC 6528: ISN = M + F(localip, localport, remoteip, remoteport, secretkey),
 * M a 4 microsecond timer. */
u32_t lwip_difftest_isn(const ip_addr_t *local_ip, u16_t local_port,
                        const ip_addr_t *remote_ip, u16_t remote_port) {
  uint64_t h = isn_secret;
  const u8_t *bytes;
  size_t i;
  bytes = (const u8_t *)local_ip;
  for (i = 0; i < sizeof(ip_addr_t); i++) h = mix(h ^ bytes[i]);
  bytes = (const u8_t *)remote_ip;
  for (i = 0; i < sizeof(ip_addr_t); i++) h = mix(h ^ bytes[i]);
  h = mix(h ^ ((uint64_t)local_port << 16) ^ remote_port);
  return (u32_t)h + (u32_t)(clock_ms * 250u);
}

/* ---- frames out ---- */

struct frame {
  struct frame *next;
  size_t len;
  u8_t data[];
};

static struct frame *out_head, *out_tail;
static int live;

static err_t link_output(struct netif *netif, struct pbuf *p) {
  struct frame *f;
  LWIP_UNUSED_ARG(netif);
  if (!live) return ERR_OK;
  f = malloc(sizeof(struct frame) + p->tot_len);
  if (f == NULL) return ERR_MEM;
  f->next = NULL;
  f->len = pbuf_copy_partial(p, f->data, p->tot_len, 0);
  if (out_tail) out_tail->next = f; else out_head = f;
  out_tail = f;
  return ERR_OK;
}

size_t lwip_difftest_frame_len(void) { return out_head ? out_head->len : 0; }

int lwip_difftest_has_frame(void) { return out_head != NULL; }

void lwip_difftest_frame_pop(u8_t *out) {
  struct frame *f = out_head;
  if (f == NULL) return;
  memcpy(out, f->data, f->len);
  out_head = f->next;
  if (out_head == NULL) out_tail = NULL;
  free(f);
}

static void drop_frames(void) {
  while (out_head) {
    struct frame *f = out_head;
    out_head = f->next;
    free(f);
  }
  out_tail = NULL;
}

/* ---- the interface ---- */

static struct netif the_netif;

#ifdef LWIP_DIFFTEST_ASSERT_LOG
/* Diagnosis only: what the shim was doing, for arch/cc.h's assertion line. */
const char *lwip_difftest_where = "";
static char where_buf[160];
/* The how-many-th lwIP host of this process (the library is loaded afresh for each, so the
 * count lives in the environment). */
static int host_number;
static void where(const char *what, struct tcp_pcb *pcb) {
  const u8_t *a = (const u8_t *)&netif_ip4_addr(&the_netif)->addr;
  if (pcb)
    snprintf(where_buf, sizeof where_buf, "lwip-host#%d host %u.%u.%u.%u %s port %u -> %u",
             host_number, a[0], a[1], a[2], a[3], what, pcb->local_port, pcb->remote_port);
  else
    snprintf(where_buf, sizeof where_buf, "lwip-host#%d host %u.%u.%u.%u %s", host_number, a[0],
             a[1], a[2], a[3], what);
  lwip_difftest_where = where_buf;
}
static void count_host(void) {
  char buf[16];
  const char *v = getenv("LWIP_DIFFTEST_HOSTS");
  host_number = (v ? atoi(v) : 0) + 1;
  snprintf(buf, sizeof buf, "%d", host_number);
  setenv("LWIP_DIFFTEST_HOSTS", buf, 1);
}
#define WHERE(what, pcb) where(what, pcb)
#else
#define WHERE(what, pcb) ((void)0)
#endif
static u8_t the_mac[6];
static u16_t the_mtu;

static err_t netif_setup(struct netif *netif) {
  netif->hwaddr_len = 6;
  memcpy(netif->hwaddr, the_mac, 6);
  netif->mtu = the_mtu;
#if LWIP_ND6_ALLOW_RA_UPDATES
  netif->mtu6 = the_mtu;
#endif
  netif->flags = NETIF_FLAG_BROADCAST | NETIF_FLAG_ETHARP |
                 NETIF_FLAG_ETHERNET | NETIF_FLAG_IGMP | NETIF_FLAG_MLD6;
  netif->name[0] = 'd';
  netif->name[1] = 't';
  netif->output = etharp_output;
  netif->output_ip6 = ethip6_output;
  netif->linkoutput = link_output;
  return ERR_OK;
}

/* ---- sockets ---- */

#define SOCKETS 64

enum { TCP_SOCKET = 1, UDP_SOCKET, DHCP_SOCKET, DNS_SOCKET };

struct datagram {
  struct datagram *next;
  ip_addr_t from;
  u16_t port;
  size_t len;
  u8_t data[];
};

struct socket {
  int kind;
  /* TCP */
  struct tcp_pcb *pcb;          /* the connection, once there is one */
  struct tcp_pcb_listen *lpcb;  /* the listener, while listening */
  int close_listener;           /* accepted: close the listener after input */
  struct pbuf *rx;              /* received, not yet read */
  int fin;                      /* the peer's FIN arrived */
  int reset;                    /* reset or aborted */
  int nagle;
  u32_t keep_alive_ms;
  u8_t ttl;
  u32_t snd_buf;
  /* UDP */
  struct udp_pcb *upcb;
  struct datagram *dg_head, *dg_tail;
};

static struct socket sockets[SOCKETS];
static int nsockets;
static u8_t ext_id;

#define ARG(i) ((void *)(uintptr_t)((i) + 1))
#define INDEX(arg) ((int)(uintptr_t)(arg) - 1)

/* The pcb `s` names, if it is still on one of lwIP's lists. A pcb lwIP freed
 * (reset, aborted, closed, out of TIME-WAIT) is on none. */
static struct tcp_pcb *find(int i) {
  struct tcp_pcb *const *lists[] = {&tcp_active_pcbs, &tcp_tw_pcbs,
                                    &tcp_bound_pcbs};
  struct tcp_pcb *p;
  size_t l;
  for (l = 0; l < sizeof(lists) / sizeof(lists[0]); l++)
    for (p = *lists[l]; p != NULL; p = p->next)
      if (p == sockets[i].pcb && p->callback_arg == ARG(i)) return p;
  /* A connection a listener has in SYN-RECEIVED (not yet accepted). */
  if (sockets[i].lpcb != NULL)
    for (p = tcp_active_pcbs; p != NULL; p = p->next)
      if (p->callback_arg == ARG(i)) return p;
  return NULL;
}

static struct tcp_pcb_listen *find_listener(int i) {
  struct tcp_pcb_listen *l;
  for (l = tcp_listen_pcbs.listen_pcbs; l != NULL; l = l->next)
    if (l == sockets[i].lpcb) return l;
  return NULL;
}

static void apply(struct socket *s, struct tcp_pcb *pcb) {
  if (s->nagle) tcp_nagle_enable(pcb); else tcp_nagle_disable(pcb);
  if (s->keep_alive_ms) {
    ip_set_option(pcb, SOF_KEEPALIVE);
    pcb->keep_idle = s->keep_alive_ms;
    pcb->keep_intvl = s->keep_alive_ms;
  }
  if (s->ttl) pcb->ttl = s->ttl;
  if (s->snd_buf) pcb->snd_buf = (tcpwnd_size_t)s->snd_buf;
}

static err_t on_recv(void *arg, struct tcp_pcb *pcb, struct pbuf *p, err_t err) {
  struct socket *s = &sockets[INDEX(arg)];
  LWIP_UNUSED_ARG(pcb);
  LWIP_UNUSED_ARG(err);
  if (p == NULL) {
    s->fin = 1;
    return ERR_OK;
  }
  if (s->rx == NULL) s->rx = p; else pbuf_cat(s->rx, p);
  return ERR_OK;
}

static void on_err(void *arg, err_t err) {
  struct socket *s = &sockets[INDEX(arg)];
  LWIP_UNUSED_ARG(err);
  s->pcb = NULL;
  s->reset = 1;
}

static err_t on_connected(void *arg, struct tcp_pcb *pcb, err_t err) {
  LWIP_UNUSED_ARG(arg);
  LWIP_UNUSED_ARG(pcb);
  LWIP_UNUSED_ARG(err);
  return ERR_OK;
}

static err_t on_accept(void *arg, struct tcp_pcb *pcb, err_t err) {
  int i = INDEX(arg);
  struct socket *s = &sockets[i];
  if (err != ERR_OK || pcb == NULL) return ERR_VAL;
  if (s->pcb != NULL || s->close_listener) {
    /* A smoltcp socket takes one connection. */
    tcp_abort(pcb);
    return ERR_ABRT;
  }
  s->pcb = pcb;
  tcp_recv(pcb, on_recv);
  tcp_err(pcb, on_err);
  s->close_listener = 1;
  return ERR_OK;
}

/* lwIP's hook for a connection a listener makes, before its SYN-ACK: the
 * socket's settings go on the new pcb (lwIP inherits only so_options). */
static err_t on_passive_open(u8_t id, struct tcp_pcb_listen *lpcb,
                             struct tcp_pcb *cpcb) {
  int i = INDEX(lpcb->callback_arg);
  LWIP_UNUSED_ARG(id);
  if (i >= 0 && i < nsockets) apply(&sockets[i], cpcb);
  return ERR_OK;
}

static const struct tcp_ext_arg_callbacks ext_callbacks = {NULL,
                                                           on_passive_open};

static void close_listeners(void) {
  int i;
  for (i = 0; i < nsockets; i++)
    if (sockets[i].close_listener) {
      sockets[i].close_listener = 0;
      if (find_listener(i)) tcp_close((struct tcp_pcb *)sockets[i].lpcb);
      sockets[i].lpcb = NULL;
    }
}

/* ---- the host ---- */

static void ip4_from(ip_addr_t *a, const u8_t *b) {
  IP_ADDR4(a, b[0], b[1], b[2], b[3]);
}

static void ip6_from(ip_addr_t *a, const u8_t *b) {
  memset(a, 0, sizeof(*a));
  IP_SET_TYPE_VAL(*a, IPADDR_TYPE_V6);
  memcpy(ip_2_ip6(a)->addr, b, 16);
  ip6_addr_clear_zone(ip_2_ip6(a));
}

static void addr_bytes(const ip_addr_t *a, int *v6, u8_t *out) {
  if (IP_IS_V6(a)) {
    *v6 = 1;
    memcpy(out, ip_2_ip6(a)->addr, 16);
  } else {
    *v6 = 0;
    memcpy(out, &ip_2_ip4(a)->addr, 4);
  }
}

/* Ends the host: frees what the shim took from the C heap, which outlives
 * the library. Everything else is in the library's globals. */
void lwip_difftest_host_end(void) {
  int i;
  live = 0;
  for (i = 0; i < nsockets; i++) {
    struct socket *s = &sockets[i];
    while (s->kind == UDP_SOCKET && s->dg_head) {
      struct datagram *d = s->dg_head;
      s->dg_head = d->next;
      free(d);
    }
  }
  drop_frames();
}

/* Starts a host. `v4` and `v6` may be NULL (no address of that family);
 * `router4` may be NULL. */
void lwip_difftest_host_new(const u8_t *mac, uint64_t seed, u16_t mtu,
                            const u8_t *v4, u8_t prefix4, const u8_t *router4,
                            const u8_t *v6) {
  ip4_addr_t addr, mask, gw;
#ifdef LWIP_DIFFTEST_ASSERT_LOG
  count_host();
#endif
  lwip_init();
  ext_id = tcp_ext_arg_alloc_id();
  rand_state = seed;
  isn_secret = mix(seed ^ 0x5157u);
  live = 1;
  memcpy(the_mac, mac, 6);
  the_mtu = mtu;
  ip4_addr_set_zero(&addr);
  ip4_addr_set_zero(&mask);
  ip4_addr_set_zero(&gw);
  if (v4) {
    IP4_ADDR(&addr, v4[0], v4[1], v4[2], v4[3]);
    ip4_addr_set_u32(&mask, prefix4 ? lwip_htonl(0xffffffffu << (32 - prefix4)) : 0);
  }
  if (router4) IP4_ADDR(&gw, router4[0], router4[1], router4[2], router4[3]);
  memset(&the_netif, 0, sizeof(the_netif));
  netif_add(&the_netif, &addr, &mask, &gw, NULL, netif_setup, ethernet_input);
  netif_set_default(&the_netif);
  if (v6) {
    ip_addr_t a;
    ip6_from(&a, v6);
    /* Index 0, lwIP's link-local slot: ND then speaks from this address. */
    netif_ip6_addr_set(&the_netif, 0, ip_2_ip6(&a));
    netif_ip6_addr_set_state(&the_netif, 0, IP6_ADDR_PREFERRED);
  }
  netif_set_up(&the_netif);
  netif_set_link_up(&the_netif);
}

/* Runs lwIP at `now_ms` after the host's start: the frames given since, then
 * the timers due. */
void lwip_difftest_set_time(u32_t now_ms) { clock_ms = now_ms; }

void lwip_difftest_input(const u8_t *data, size_t len) {
  struct pbuf *p = pbuf_alloc(PBUF_RAW, (u16_t)len, PBUF_POOL);
  if (p == NULL) return;
  pbuf_take(p, data, (u16_t)len);
  WHERE("input", NULL);
  if (the_netif.input(p, &the_netif) != ERR_OK) pbuf_free(p);
  close_listeners();
}

void lwip_difftest_timers(void) {
  WHERE("timers", NULL);
  sys_check_timeouts();
  close_listeners();
}

/* Milliseconds after the host's start of the next timer, or -1. */
int64_t lwip_difftest_next_ms(void) {
  u32_t sleep = sys_timeouts_sleeptime();
  if (sleep == SYS_TIMEOUTS_SLEEPTIME_INFINITE) return -1;
  return (int64_t)clock_ms + sleep;
}

/* ---- TCP ---- */

int lwip_difftest_tcp_socket(u32_t rx, u32_t tx, int nagle, u32_t keep_alive_ms,
                             u8_t ttl) {
  struct socket *s;
  LWIP_UNUSED_ARG(rx); /* the window is TCP_WND for every pcb */
  if (nsockets == SOCKETS) return -1;
  s = &sockets[nsockets];
  memset(s, 0, sizeof(*s));
  s->kind = TCP_SOCKET;
  s->nagle = nagle;
  s->keep_alive_ms = keep_alive_ms;
  s->ttl = ttl;
  s->snd_buf = tx;
  return nsockets++;
}

static struct tcp_pcb *new_pcb(int i, u8_t type) {
  struct tcp_pcb *pcb = tcp_new_ip_type(type);
  if (pcb == NULL) return NULL;
  tcp_arg(pcb, ARG(i));
  apply(&sockets[i], pcb);
  return pcb;
}

int lwip_difftest_tcp_listen(int i, u16_t port) {
  struct tcp_pcb *pcb = new_pcb(i, IPADDR_TYPE_ANY);
  struct tcp_pcb *l;
  err_t err;
  if (pcb == NULL) return ERR_MEM;
  err = tcp_bind(pcb, IP_ANY_TYPE, port);
  if (err != ERR_OK) {
    tcp_close(pcb);
    return err;
  }
  l = tcp_listen_with_backlog_and_err(pcb, 1, &err);
  if (l == NULL) {
    tcp_close(pcb);
    return err;
  }
  tcp_ext_arg_set_callbacks(l, ext_id, &ext_callbacks);
  tcp_accept(l, on_accept);
  sockets[i].lpcb = (struct tcp_pcb_listen *)l;
  return ERR_OK;
}

int lwip_difftest_tcp_connect(int i, int v6, const u8_t *addr, u16_t port,
                              u16_t local_port) {
  ip_addr_t remote;
  struct tcp_pcb *pcb;
  err_t err;
  if (v6) ip6_from(&remote, addr); else ip4_from(&remote, addr);
  pcb = new_pcb(i, v6 ? IPADDR_TYPE_V6 : IPADDR_TYPE_V4);
  if (pcb == NULL) return ERR_MEM;
  err = tcp_bind(pcb, v6 ? IP6_ADDR_ANY : IP4_ADDR_ANY, local_port);
  if (err != ERR_OK) {
    tcp_close(pcb);
    return err;
  }
  tcp_recv(pcb, on_recv);
  tcp_err(pcb, on_err);
  sockets[i].pcb = pcb;
  err = tcp_connect(pcb, &remote, port, on_connected);
  if (err != ERR_OK) {
    sockets[i].pcb = NULL;
    tcp_abort(pcb);
  }
  return err;
}

size_t lwip_difftest_tcp_send(int i, const u8_t *data, size_t len) {
  struct tcp_pcb *pcb = find(i);
  size_t n;
  if (pcb == NULL || sockets[i].lpcb != NULL) return 0;
  if (pcb->state != ESTABLISHED && pcb->state != CLOSE_WAIT) return 0;
  n = tcp_sndbuf(pcb);
  if (n > len) n = len;
  if (n > 0xffff) n = 0xffff;
  WHERE("tcp_send", pcb);
  while (n > 0 && tcp_write(pcb, data, (u16_t)n, TCP_WRITE_FLAG_COPY) != ERR_OK)
    n /= 2;
  if (n > 0) tcp_output(pcb);
  return n;
}

/* >0: octets read; 0: nothing yet; -1: the peer's FIN after every octet;
 * -2: the socket cannot receive. */
long lwip_difftest_tcp_recv(int i, u8_t *buffer, size_t len) {
  struct socket *s = &sockets[i];
  struct tcp_pcb *pcb;
  u16_t n;
  if (s->rx != NULL) {
    n = s->rx->tot_len;
    if (n > len) n = (u16_t)len;
    pbuf_copy_partial(s->rx, buffer, n, 0);
    s->rx = pbuf_free_header(s->rx, n);
    pcb = find(i);
    if (pcb != NULL) tcp_recved(pcb, n);
    return n;
  }
  if (s->fin) return -1;
  pcb = find(i);
  if (pcb == NULL && find_listener(i) == NULL) return -2;
  return 0;
}

void lwip_difftest_tcp_close(int i) {
  struct socket *s = &sockets[i];
  struct tcp_pcb *pcb = find(i);
  if (find_listener(i) && (pcb == NULL || pcb->state == SYN_RCVD)) {
    tcp_close((struct tcp_pcb *)s->lpcb);
    s->lpcb = NULL;
    if (pcb) tcp_abort(pcb);
    return;
  }
  if (pcb == NULL) return;
  if (pcb->state == SYN_SENT) {
    s->pcb = NULL;
    tcp_close(pcb);
    return;
  }
  /* Half-close: a FIN, and the connection still receives. */
  tcp_shutdown(pcb, 0, 1);
}

void lwip_difftest_tcp_abort(int i) {
  struct socket *s = &sockets[i];
  struct tcp_pcb *pcb = find(i);
  if (find_listener(i)) {
    tcp_close((struct tcp_pcb *)s->lpcb);
    s->lpcb = NULL;
  }
  if (pcb) tcp_abort(pcb);
}

/* RFC 9293 states in the order of the harness's TcpState (0 = CLOSED). */
int lwip_difftest_tcp_state(int i) {
  struct tcp_pcb *pcb = find(i);
  if (pcb != NULL) {
    switch (pcb->state) {
      case CLOSED: return 0;
      case LISTEN: return 1;
      case SYN_SENT: return 2;
      case SYN_RCVD: return 3;
      case ESTABLISHED: return 4;
      case FIN_WAIT_1: return 5;
      case FIN_WAIT_2: return 6;
      case CLOSE_WAIT: return 7;
      case CLOSING: return 8;
      case LAST_ACK: return 9;
      case TIME_WAIT: return 10;
    }
  }
  if (find_listener(i)) return 1;
  return 0;
}

size_t lwip_difftest_tcp_send_queue(int i) {
  struct tcp_pcb *pcb = find(i);
  struct tcp_seg *seg;
  size_t n = 0;
  if (pcb == NULL) return 0;
  for (seg = pcb->unsent; seg; seg = seg->next) n += seg->len;
  for (seg = pcb->unacked; seg; seg = seg->next) n += seg->len;
  return n;
}

/* ---- UDP ---- */

static void on_udp(void *arg, struct udp_pcb *pcb, struct pbuf *p,
                   const ip_addr_t *addr, u16_t port) {
  struct socket *s = &sockets[INDEX(arg)];
  struct datagram *d = malloc(sizeof(struct datagram) + p->tot_len);
  LWIP_UNUSED_ARG(pcb);
  if (d != NULL) {
    d->next = NULL;
    ip_addr_copy(d->from, *addr);
    d->port = port;
    d->len = pbuf_copy_partial(p, d->data, p->tot_len, 0);
    if (s->dg_tail) s->dg_tail->next = d; else s->dg_head = d;
    s->dg_tail = d;
  }
  pbuf_free(p);
}

int lwip_difftest_udp_socket(u16_t port) {
  struct socket *s;
  if (nsockets == SOCKETS) return -1;
  s = &sockets[nsockets];
  memset(s, 0, sizeof(*s));
  s->kind = UDP_SOCKET;
  s->upcb = udp_new_ip_type(IPADDR_TYPE_ANY);
  if (s->upcb == NULL) return -1;
  udp_bind(s->upcb, IP_ANY_TYPE, port);
  udp_recv(s->upcb, on_udp, ARG(nsockets));
  return nsockets++;
}

int lwip_difftest_udp_send(int i, const u8_t *data, size_t len, int v6,
                           const u8_t *addr, u16_t port) {
  ip_addr_t to;
  struct pbuf *p;
  err_t err;
  if (len > 0xffff) return ERR_VAL;
  if (v6) ip6_from(&to, addr); else ip4_from(&to, addr);
  p = pbuf_alloc(PBUF_TRANSPORT, (u16_t)len, PBUF_RAM);
  if (p == NULL) return ERR_MEM;
  pbuf_take(p, data, (u16_t)len);
  err = udp_sendto(sockets[i].upcb, p, &to, port);
  pbuf_free(p);
  return err;
}

/* The next datagram's length, or -1 when none. */
long lwip_difftest_udp_peek(int i) {
  return sockets[i].dg_head ? (long)sockets[i].dg_head->len : -1;
}

void lwip_difftest_udp_pop(int i, u8_t *out, int *v6, u8_t *addr, u16_t *port) {
  struct socket *s = &sockets[i];
  struct datagram *d = s->dg_head;
  if (d == NULL) return;
  memcpy(out, d->data, d->len);
  addr_bytes(&d->from, v6, addr);
  *port = d->port;
  s->dg_head = d->next;
  if (s->dg_head == NULL) s->dg_tail = NULL;
  free(d);
}

/* ---- DHCP and DNS ---- */

int lwip_difftest_dhcp_socket(void) {
  if (nsockets == SOCKETS) return -1;
  memset(&sockets[nsockets], 0, sizeof(struct socket));
  sockets[nsockets].kind = DHCP_SOCKET;
  dhcp_start(&the_netif);
  return nsockets++;
}

/* Once bound: the address, prefix length and router (0.0.0.0 for none) and
 * up to `max` DNS servers; returns how many, or -1 while not bound. */
int lwip_difftest_dhcp_lease(u8_t *addr, u8_t *prefix, u8_t *router,
                             u8_t *dns, int max) {
  u32_t mask;
  int n = 0, i;
  if (!dhcp_supplied_address(&the_netif)) return -1;
  memcpy(addr, &netif_ip4_addr(&the_netif)->addr, 4);
  mask = lwip_ntohl(netif_ip4_netmask(&the_netif)->addr);
  *prefix = 0;
  while (mask & 0x80000000u) {
    (*prefix)++;
    mask <<= 1;
  }
  memcpy(router, &netif_ip4_gw(&the_netif)->addr, 4);
  for (i = 0; i < DNS_MAX_SERVERS && n < max; i++) {
    const ip_addr_t *s = dns_getserver((u8_t)i);
    if (IP_IS_V4(s) && !ip_addr_isany(s)) {
      memcpy(dns + 4 * n, &ip_2_ip4(s)->addr, 4);
      n++;
    }
  }
  return n;
}

#define QUERIES 32

struct query {
  int state; /* 0 pending, 1 found, 2 failed */
  ip_addr_t addr;
};

static struct query queries[QUERIES];
static int nqueries;

static void on_found(const char *name, const ip_addr_t *addr, void *arg) {
  struct query *q = &queries[INDEX(arg)];
  LWIP_UNUSED_ARG(name);
  if (addr) {
    q->state = 1;
    ip_addr_copy(q->addr, *addr);
  } else {
    q->state = 2;
  }
}

int lwip_difftest_dns_socket(const u8_t *servers, const int *v6, int n) {
  int i;
  if (nsockets == SOCKETS) return -1;
  for (i = 0; i < n && i < DNS_MAX_SERVERS; i++) {
    ip_addr_t a;
    if (v6[i]) ip6_from(&a, servers + 16 * i); else ip4_from(&a, servers + 16 * i);
    dns_setserver((u8_t)i, &a);
  }
  memset(&sockets[nsockets], 0, sizeof(struct socket));
  sockets[nsockets].kind = DNS_SOCKET;
  nqueries = 0;
  return nsockets++;
}

/* A query's index, or an lwIP error (negative). */
int lwip_difftest_dns_query(const char *name, int v6) {
  struct query *q;
  err_t err;
  int i;
  if (nqueries == QUERIES) return ERR_MEM;
  i = nqueries++;
  q = &queries[i];
  memset(q, 0, sizeof(*q));
  err = dns_gethostbyname_addrtype(
      name, &q->addr, on_found, ARG(i),
      v6 ? LWIP_DNS_ADDRTYPE_IPV6 : LWIP_DNS_ADDRTYPE_IPV4);
  if (err == ERR_OK) q->state = 1;
  else if (err != ERR_INPROGRESS) return err;
  return i;
}

/* 0 pending, 1 found (address in `addr`), 2 failed. */
int lwip_difftest_dns_answer(int i, int *v6, u8_t *addr) {
  if (queries[i].state == 1) addr_bytes(&queries[i].addr, v6, addr);
  return queries[i].state;
}
