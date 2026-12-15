/*
 * A UDP client, as an lwIP raw-API program writes it, ported to
 * fictionet.h, talking to an echo service on a second network over a
 * link made of two rings:
 *
 *   udp_new + udp_bind  -> fnet_bind_udp
 *   udp_sendto          -> fnet_udp_send_to (or fnet_udp_reserve and
 *                          fnet_udp_commit, to write the datagram in place)
 *   udp_recv callback   -> fnet_udp_recv_from after fnet_poll
 *   udp_remove          -> fnet_udp_close
 *
 * Each network has its own memory, and a handle of one is refused by the
 * other.
 */
#include <stdio.h>
#include <string.h>

#include "fictionet.h"
#include "loopback.h"

#define CHECK(call)                                                              \
    do {                                                                         \
        fnet_err_t e_ = (call);                                                  \
        if (e_ != FNET_OK) {                                                     \
            fprintf(stderr, "%s:%d: %s: %s\n", __FILE__, __LINE__, #call,        \
                    fnet_error_message(e_));                                     \
            return 1;                                                            \
        }                                                                        \
    } while (0)

static struct ring a_to_b, b_to_a;
static uint8_t memory_a[1 << 20], memory_b[1 << 20];

/* A network at 10.0.0.<host> with memory of its own. */
static fnet_err_t host(uint8_t *memory, size_t cap, const fnet_device_t *device, uint8_t n,
                       fnet_net_t **net) {
    fnet_limits_t limits = {.udp_sockets = 1, .udp_packets = 4, .udp_payload_bytes = 2048};
    size_t size;
    fnet_err_t e = fnet_layout(&limits, &size);
    if (e != FNET_OK) {
        return e;
    }
    if (size > cap) {
        return FNET_ERR_MEMORY;
    }
    fnet_config_t config = example_config(n);
    e = fnet_new(memory, size, &config, &limits, device, 0, net);
    if (e != FNET_OK) {
        return e;
    }
    fnet_cidr_t address = {.addr = ipv4(10, 0, 0, n), .prefix_len = 24};
    return fnet_set_addresses(*net, &address, 1);
}

int main(void) {
    struct wire wa = {.rx = &b_to_a, .tx = &a_to_b};
    struct wire wb = {.rx = &a_to_b, .tx = &b_to_a};
    fnet_device_t da = wire_device(&wa), db = wire_device(&wb);
    fnet_net_t *a, *b;
    CHECK(host(memory_a, sizeof memory_a, &da, 1, &a));
    CHECK(host(memory_b, sizeof memory_b, &db, 2, &b));

    /* The echo service on b, port 7; the client on a, port 4000. */
    fnet_endpoint_t port7 = {.port = 7}, port4000 = {.port = 4000};
    fnet_udp_t echo, client;
    CHECK(fnet_bind_udp(b, &port7, &echo));
    CHECK(fnet_bind_udp(a, &port4000, &client));

    /* The client's datagram, written in place. */
    fnet_endpoint_t to = {.addr = ipv4(10, 0, 0, 2), .port = 7};
    uint8_t *room;
    CHECK(fnet_udp_reserve(a, client, 4, &to, &room));
    memcpy(room, "ping", 4);
    CHECK(fnet_udp_commit(a, client));

    char reply[16] = {0};
    for (int64_t ms = 0; ms < 100 && reply[0] == 0; ms++) {
        CHECK(fnet_poll(a, &da, ms * 1000, NULL));
        CHECK(fnet_poll(b, &db, ms * 1000, NULL));

        /* The echo service: send each datagram back to its sender. */
        uint8_t buf[64];
        size_t n;
        fnet_endpoint_t from;
        fnet_err_t e = fnet_udp_recv_from(b, echo, buf, sizeof buf, &n, &from);
        if (e == FNET_OK) {
            CHECK(fnet_udp_send_to(b, echo, buf, n, &from));
        } else if (e != FNET_ERR_WOULD_BLOCK) {
            CHECK(e);
        }

        /* udp_recv on the client. */
        e = fnet_udp_recv_from(a, client, (uint8_t *)reply, sizeof reply - 1, &n, NULL);
        if (e != FNET_OK && e != FNET_ERR_WOULD_BLOCK) {
            CHECK(e);
        }
    }
    if (strcmp(reply, "ping") != 0) {
        fprintf(stderr, "no reply\n");
        return 1;
    }

    /* A's socket on b's network names nothing there. */
    fnet_udp_status_t st;
    if (fnet_udp_status(b, client, &st) != FNET_ERR_INVALID_HANDLE) {
        fprintf(stderr, "a foreign handle was not refused\n");
        return 1;
    }
    CHECK(fnet_udp_close(a, &client));
    CHECK(fnet_udp_close(b, &echo));
    CHECK(fnet_destroy(&a));
    CHECK(fnet_destroy(&b));
    printf("reply: %s\n", reply);
    return 0;
}
