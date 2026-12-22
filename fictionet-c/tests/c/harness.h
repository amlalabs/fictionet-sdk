/*
 * Shared C test harness for fictionet-c in-place API tests.
 * Uses only caller-owned state passed by pointer (no mutable globals).
 */
#ifndef FNET_TEST_HARNESS_H
#define FNET_TEST_HARNESS_H

#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "fictionet.h"

#define HARNESS_RING_FRAMES 64
#define HARNESS_RING_CAP 1600

struct test_ctx {
    unsigned passed;
    unsigned failed;
};

static inline void check_bool(struct test_ctx *t, int cond, const char *file, int line,
                              const char *expr) {
    if (cond) {
        t->passed++;
    } else {
        t->failed++;
        fprintf(stderr, "FAIL %s:%d: %s\n", file, line, expr);
    }
}

static inline void check_err(struct test_ctx *t, fnet_err_t got, fnet_err_t want, const char *file,
                             int line, const char *expr) {
    if (got == want) {
        t->passed++;
    } else {
        t->failed++;
        fprintf(stderr, "FAIL %s:%d: %s: got %d (%s), want %d (%s)\n", file, line, expr, got,
                fnet_error_message(got), want, fnet_error_message(want));
    }
}

static inline void check_sz(struct test_ctx *t, size_t got, size_t want, const char *file,
                            int line, const char *expr) {
    if (got == want) {
        t->passed++;
    } else {
        t->failed++;
        fprintf(stderr, "FAIL %s:%d: %s: got %zu, want %zu\n", file, line, expr, got, want);
    }
}

static inline void check_u8(struct test_ctx *t, uint8_t got, uint8_t want, const char *file,
                            int line, const char *expr) {
    if (got == want) {
        t->passed++;
    } else {
        t->failed++;
        fprintf(stderr, "FAIL %s:%d: %s: got %u, want %u\n", file, line, expr, (unsigned)got,
                (unsigned)want);
    }
}

#define EXPECT(t, cond) check_bool((t), (cond) ? 1 : 0, __FILE__, __LINE__, #cond)
#define EXPECT_ERR(t, call, want) check_err((t), (call), (want), __FILE__, __LINE__, #call)
#define EXPECT_OK(t, call) check_err((t), (call), FNET_OK, __FILE__, __LINE__, #call)
#define EXPECT_SZ(t, got, want) check_sz((t), (got), (want), __FILE__, __LINE__, #got " == " #want)
#define EXPECT_U8(t, got, want) check_u8((t), (got), (want), __FILE__, __LINE__, #got " == " #want)

/* Frame ring for simulated links. */
struct ring {
    uint8_t frame[HARNESS_RING_FRAMES][HARNESS_RING_CAP];
    size_t len[HARNESS_RING_FRAMES];
    size_t head;
    size_t count;
};

/* One device endpoint wired to an rx ring and a tx ring. */
struct wire {
    struct ring *rx;
    struct ring *tx;
    size_t out;
    size_t tx_frames;
    size_t rx_frames;
    int drop_tx;
    /* Optional re-entry probe invoked once inside receive. */
    fnet_net_t *reenter_net;
    fnet_err_t reenter_err;
    int reenter_ran;
};

static const uint8_t *wire_receive(void *user, int64_t now_us, size_t *len) {
    struct wire *w = (struct wire *)user;
    if (w->reenter_net != NULL && !w->reenter_ran) {
        int64_t delay = 0;
        w->reenter_ran = 1;
        w->reenter_err = fnet_poll_delay(w->reenter_net, now_us, &delay);
    }
    if (w->rx == NULL || w->rx->count == 0) {
        return NULL;
    }
    *len = w->rx->len[w->rx->head];
    return w->rx->frame[w->rx->head];
}

static void wire_release(void *user) {
    struct wire *w = (struct wire *)user;
    if (w->rx != NULL && w->rx->count > 0) {
        w->rx->head = (w->rx->head + 1) % HARNESS_RING_FRAMES;
        w->rx->count--;
        w->rx_frames++;
    }
}

static uint8_t *wire_transmit(void *user, int64_t now_us, size_t len) {
    struct wire *w = (struct wire *)user;
    (void)now_us;
    if (w->tx == NULL || w->tx->count == HARNESS_RING_FRAMES || len > HARNESS_RING_CAP) {
        return NULL;
    }
    w->out = (w->tx->head + w->tx->count) % HARNESS_RING_FRAMES;
    w->tx->len[w->out] = len;
    return w->tx->frame[w->out];
}

static void wire_send(void *user) {
    struct wire *w = (struct wire *)user;
    w->tx_frames++;
    if (!w->drop_tx && w->tx != NULL) {
        w->tx->count++;
    }
}

static inline fnet_device_t wire_device(struct wire *w, uint8_t medium, size_t mtu) {
    fnet_device_t d;
    memset(&d, 0, sizeof d);
    d.user = w;
    d.medium = medium;
    d.loopback = (w->rx != NULL && w->rx == w->tx) ? 1 : 0;
    d.mtu = mtu;
    d.receive = wire_receive;
    d.release = wire_release;
    d.transmit = wire_transmit;
    d.send = wire_send;
    return d;
}

static inline fnet_config_t make_config(uint8_t seed, uint8_t has_udp, uint8_t has_cookie) {
    fnet_config_t c;
    memset(&c, 0, sizeof c);
    for (size_t i = 0; i < 32; i++) {
        c.isn_key[i] = (uint8_t)(seed ^ (uint8_t)(i + 1));
        c.tcp_ports[i] = (uint8_t)(seed ^ (uint8_t)(i + 33));
        c.udp_ports[i] = (uint8_t)(seed ^ (uint8_t)(i + 65));
        c.nd[i] = (uint8_t)(seed ^ (uint8_t)(i + 97));
        c.dad[i] = (uint8_t)(seed ^ (uint8_t)(i + 129));
        c.cookie_key[i] = (uint8_t)(seed ^ (uint8_t)(i + 161));
    }
    /* Locally administered unicast Ethernet address. */
    c.mac[0] = 0x02;
    c.mac[1] = 0x00;
    c.mac[2] = 0x00;
    c.mac[3] = 0x00;
    c.mac[4] = 0x01;
    c.mac[5] = seed;
    c.has_udp_ports = has_udp;
    c.has_cookie_key = has_cookie;
    return c;
}

static inline fnet_ip_t ip_none(void) {
    fnet_ip_t ip;
    memset(&ip, 0, sizeof ip);
    ip.family = FNET_FAMILY_NONE;
    return ip;
}

static inline fnet_ip_t ip4(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    fnet_ip_t ip;
    memset(&ip, 0, sizeof ip);
    ip.family = FNET_IPV4;
    ip.bytes[0] = a;
    ip.bytes[1] = b;
    ip.bytes[2] = c;
    ip.bytes[3] = d;
    return ip;
}

static inline fnet_ip_t ip6_ula(uint16_t subnet, uint16_t host) {
    fnet_ip_t ip;
    memset(&ip, 0, sizeof ip);
    ip.family = FNET_IPV6;
    ip.bytes[0] = 0xfd;
    ip.bytes[1] = 0x00;
    ip.bytes[2] = (uint8_t)(subnet >> 8);
    ip.bytes[3] = (uint8_t)(subnet & 0xff);
    ip.bytes[14] = (uint8_t)(host >> 8);
    ip.bytes[15] = (uint8_t)(host & 0xff);
    return ip;
}

static inline fnet_ip_t ip6_mcast(uint16_t group) {
    fnet_ip_t ip;
    memset(&ip, 0, sizeof ip);
    ip.family = FNET_IPV6;
    ip.bytes[0] = 0xff;
    ip.bytes[1] = 0x02;
    ip.bytes[14] = (uint8_t)(group >> 8);
    ip.bytes[15] = (uint8_t)(group & 0xff);
    return ip;
}

static inline fnet_endpoint_t ep(fnet_ip_t addr, uint16_t port) {
    fnet_endpoint_t e;
    e.addr = addr;
    e.port = port;
    return e;
}

static inline fnet_cidr_t make_cidr(fnet_ip_t addr, uint8_t prefix_len) {
    fnet_cidr_t c;
    c.addr = addr;
    c.prefix_len = prefix_len;
    return c;
}

static inline int ip_eq(fnet_ip_t a, fnet_ip_t b) {
    if (a.family != b.family) {
        return 0;
    }
    if (a.family == FNET_IPV4) {
        return memcmp(a.bytes, b.bytes, 4) == 0;
    }
    if (a.family == FNET_IPV6) {
        return memcmp(a.bytes, b.bytes, 16) == 0;
    }
    return 1;
}

static inline int ep_eq(fnet_endpoint_t a, fnet_endpoint_t b) {
    return a.port == b.port && ip_eq(a.addr, b.addr);
}

struct host {
    uint8_t *raw;
    fnet_net_t *net;
    fnet_device_t dev;
};

static inline int host_create(struct test_ctx *t, struct host *h, struct wire *w, uint8_t seed,
                              uint8_t medium, size_t mtu, const fnet_limits_t *limits,
                              const fnet_cidr_t *cidrs, size_t cidr_count, int64_t now_us) {
    memset(h, 0, sizeof *h);
    size_t size = 0;
    EXPECT_OK(t, fnet_layout(limits, &size));
    if (size == 0) {
        return 0;
    }
    h->raw = (uint8_t *)malloc(size + 16);
    EXPECT(t, h->raw != NULL);
    if (h->raw == NULL) {
        return 0;
    }
    h->dev = wire_device(w, medium, mtu);
    fnet_config_t cfg = make_config(seed, limits->udp_sockets > 0 ? 1 : 0, 0);
    /* Exercise unaligned base pointer (+1) by default. */
    fnet_err_t e = fnet_new(h->raw + 1, size, &cfg, limits, &h->dev, now_us, &h->net);
    EXPECT_ERR(t, e, FNET_OK);
    if (e != FNET_OK) {
        free(h->raw);
        h->raw = NULL;
        return 0;
    }
    if (cidr_count > 0) {
        EXPECT_OK(t, fnet_set_addresses(h->net, cidrs, cidr_count));
    }
    return 1;
}

static inline void host_destroy(struct test_ctx *t, struct host *h) {
    if (h->net != NULL) {
        EXPECT_OK(t, fnet_destroy(&h->net));
        EXPECT(t, h->net == NULL);
    }
    free(h->raw);
    h->raw = NULL;
}

static inline void poll_pair(struct test_ctx *t, struct host *a, struct host *b, int64_t *now_us,
                             int rounds, int64_t step_us) {
    for (int i = 0; i < rounds; i++) {
        uint8_t ca = 0;
        uint8_t cb = 0;
        EXPECT_OK(t, fnet_poll(a->net, &a->dev, *now_us, &ca));
        EXPECT_OK(t, fnet_poll(b->net, &b->dev, *now_us, &cb));
        *now_us += step_us;
    }
}

/* Bring up IPv6 DAD (takes ~1s on Ethernet, immediate on IP medium). */
static inline void settle_link(struct test_ctx *t, struct host *a, struct host *b, int64_t *now_us,
                               uint8_t medium) {
    if (medium == FNET_MEDIUM_ETHERNET) {
        poll_pair(t, a, b, now_us, 30, 50000); /* 1.5 s for DAD + neighbor discovery */
    } else {
        poll_pair(t, a, b, now_us, 4, 1000);
    }
}

#endif /* FNET_TEST_HARNESS_H */
