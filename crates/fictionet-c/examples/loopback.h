/*
 * A device for the examples: a ring of frames in memory. A loopback hands
 * every frame sent back to the same network; two rings joined crosswise
 * make a link between two networks.
 */
#ifndef LOOPBACK_H
#define LOOPBACK_H

#include <stddef.h>
#include <stdint.h>

#include "fictionet.h"

#define RING_FRAMES 64
#define RING_MTU 1500

struct ring {
    uint8_t frame[RING_FRAMES][RING_MTU];
    size_t len[RING_FRAMES];
    size_t head;  /* the oldest frame */
    size_t count; /* frames waiting */
};

/* One end of a link: it receives from rx and sends into tx. */
struct wire {
    struct ring *rx;
    struct ring *tx;
    size_t out; /* the slot transmit gave */
};

static const uint8_t *wire_receive(void *user, uint64_t now_us, size_t *len) {
    struct wire *w = user;
    (void)now_us;
    if (w->rx->count == 0) {
        return NULL;
    }
    *len = w->rx->len[w->rx->head];
    return w->rx->frame[w->rx->head];
}

static void wire_release(void *user) {
    struct wire *w = user;
    w->rx->head = (w->rx->head + 1) % RING_FRAMES;
    w->rx->count--;
}

static uint8_t *wire_transmit(void *user, uint64_t now_us, size_t len) {
    struct wire *w = user;
    (void)now_us;
    if (w->tx->count == RING_FRAMES || len > RING_MTU) {
        return NULL; /* full: the network sends it at a later poll */
    }
    w->out = (w->tx->head + w->tx->count) % RING_FRAMES;
    w->tx->len[w->out] = len;
    return w->tx->frame[w->out];
}

static void wire_send(void *user) {
    struct wire *w = user;
    w->tx->count++;
}

/* The device of wire w: IP packets with no link header. */
static fnet_device_t wire_device(struct wire *w) {
    fnet_device_t d = {
        .user = w,
        .medium = FNET_MEDIUM_IP,
        .loopback = w->rx == w->tx,
        .mtu = RING_MTU,
        .receive = wire_receive,
        .release = wire_release,
        .transmit = wire_transmit,
        .send = wire_send,
    };
    return d;
}

/* Settings with fixed sources so the example repeats. A real program
 * draws new ones from the platform's secure randomness at every start. */
static fnet_config_t example_config(uint8_t seed) {
    fnet_config_t c = {0};
    for (int i = 0; i < 32; i++) {
        c.tcp_sequence_numbers[i] = seed;
        c.tcp_ports[i] = seed ^ 1;
        c.udp_ports[i] = seed ^ 2;
        c.neighbor_times[i] = seed ^ 3;
        c.duplicate_address_nonces[i] = seed ^ 4;
        c.ipv4_identifications[i] = seed ^ 5;
    }
    return c;
}

static fnet_ip_t ipv4(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    fnet_ip_t ip = {.family = FNET_IPV4, .bytes = {a, b, c, d}};
    return ip;
}

#endif /* LOOPBACK_H */
