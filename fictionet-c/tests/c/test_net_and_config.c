/*
 * C tests for fictionet-c error messages, layout, lifecycle, polling,
 * interface addresses, default routes, and multicast membership.
 */
#include "harness.h"

static void test_error_messages(struct test_ctx *t) {
    /* Every defined error code 0 and -1 .. -30 has a non-empty message. */
    for (fnet_err_t code = FNET_OK; code >= FNET_ERR_BUSY; code--) {
        const char *msg = fnet_error_message(code);
        EXPECT(t, msg != NULL);
        EXPECT(t, msg[0] != 0);
        EXPECT(t, strcmp(msg, "unknown error") != 0);
    }
    /* Unknown codes return "unknown error", never NULL. */
    const fnet_err_t unknown[] = {1, 42, -31, -999, INT32_MIN, INT32_MAX};
    for (size_t i = 0; i < sizeof unknown / sizeof unknown[0]; i++) {
        const char *msg = fnet_error_message(unknown[i]);
        EXPECT(t, msg != NULL);
        EXPECT(t, strcmp(msg, "unknown error") == 0);
    }
}

static void test_layout_and_new_destroy(struct test_ctx *t) {
    fnet_limits_t empty = {0};
    size_t sz_empty = 0;
    EXPECT_OK(t, fnet_layout(&empty, &sz_empty));
    EXPECT(t, sz_empty > 0);

    fnet_limits_t normal = {
        .tcp_sockets = 2,
        .tcp_rx_bytes = 512,
        .tcp_tx_bytes = 512,
        .udp_sockets = 2,
        .udp_packets = 4,
        .udp_payload_bytes = 2048,
    };
    size_t sz_normal = 0;
    EXPECT_OK(t, fnet_layout(&normal, &sz_normal));
    EXPECT(t, sz_normal > sz_empty);

    /* Overflowing limits are refused with FNET_ERR_LAYOUT. */
    fnet_limits_t huge = {.tcp_sockets = SIZE_MAX, .tcp_rx_bytes = 1024, .tcp_tx_bytes = 1024};
    size_t sz_huge = 12345;
    EXPECT_ERR(t, fnet_layout(&huge, &sz_huge), FNET_ERR_LAYOUT);
    EXPECT_SZ(t, sz_huge, 12345);

    struct ring ring = {0};
    struct wire wire = {.rx = &ring, .tx = &ring};
    fnet_device_t dev_ip = wire_device(&wire, FNET_MEDIUM_IP, 1500);
    fnet_config_t cfg = make_config(1, 1, 1);

    uint8_t *buf = (uint8_t *)malloc(sz_normal + 32);
    EXPECT(t, buf != NULL);

    /* Insufficient memory is refused. */
    fnet_net_t *net = NULL;
    EXPECT_ERR(t, fnet_new(buf, sz_normal - 1, &cfg, &normal, &dev_ip, 0, &net), FNET_ERR_MEMORY);
    EXPECT(t, net == NULL);

    /* Unknown medium is refused. */
    fnet_device_t bad_dev = dev_ip;
    bad_dev.medium = 99;
    EXPECT_ERR(t, fnet_new(buf, sz_normal, &cfg, &normal, &bad_dev, 0, &net), FNET_ERR_ARGUMENT);

    /* Missing UDP port source when UDP sockets are requested is refused. */
    fnet_config_t no_udp_cfg = make_config(2, 0, 0);
    EXPECT_ERR(t, fnet_new(buf, sz_normal, &no_udp_cfg, &normal, &dev_ip, 0, &net),
               FNET_ERR_NO_UDP_PORTS);

    /* Ethernet with multicast MAC is refused. */
    fnet_device_t dev_eth = wire_device(&wire, FNET_MEDIUM_ETHERNET, 1514);
    fnet_config_t bad_mac = make_config(3, 1, 0);
    bad_mac.mac[0] = 0x01;
    EXPECT_ERR(t, fnet_new(buf, sz_normal, &bad_mac, &normal, &dev_eth, 0, &net),
               FNET_ERR_DEVICE);

    /* Unaligned offsets (1, 3, 7) with Ethernet + SYN cookies succeed and destroy cleanly. */
    const size_t offsets[] = {0, 1, 3, 7};
    for (size_t i = 0; i < sizeof offsets / sizeof offsets[0]; i++) {
        fnet_net_t *n = NULL;
        EXPECT_OK(t, fnet_new(buf + offsets[i], sz_normal, &cfg, &normal, &dev_eth, 1000000, &n));
        EXPECT(t, n != NULL);
        fnet_net_t *saved = n;
        EXPECT_OK(t, fnet_destroy(&n));
        EXPECT(t, n == NULL);
        /* Destroyed network pointer fails magic check with FNET_ERR_ARGUMENT. */
        int64_t delay = 0;
        EXPECT_ERR(t, fnet_poll_delay(saved, 1000000, &delay), FNET_ERR_ARGUMENT);
        EXPECT_ERR(t, fnet_destroy(&saved), FNET_ERR_ARGUMENT);
        /* Cleared pointer returns FNET_ERR_NULL. */
        EXPECT_ERR(t, fnet_destroy(&n), FNET_ERR_NULL);
    }

    free(buf);
}

static void test_poll_delay_and_reentry(struct test_ctx *t) {
    struct ring r_ab = {0}, r_ba = {0};
    struct wire wa = {.rx = &r_ba, .tx = &r_ab};
    struct wire wb = {.rx = &r_ab, .tx = &r_ba};
    fnet_limits_t lim = {.tcp_sockets = 2, .tcp_rx_bytes = 256, .tcp_tx_bytes = 256};
    fnet_cidr_t ca = make_cidr(ip4(10, 1, 0, 1), 24);
    fnet_cidr_t cb = make_cidr(ip4(10, 1, 0, 2), 24);
    struct host ha, hb;
    if (!host_create(t, &ha, &wa, 10, FNET_MEDIUM_IP, 1500, &lim, &ca, 1, 5000000) ||
        !host_create(t, &hb, &wb, 11, FNET_MEDIUM_IP, 1500, &lim, &cb, 1, 5000000)) {
        return;
    }

    /* Idle network has no deadline (-1). */
    int64_t delay = 999;
    EXPECT_OK(t, fnet_poll_delay(ha.net, 5000000, &delay));
    EXPECT(t, delay == -1);

    /* Polling with NULL changed pointer succeeds. */
    EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, 5000000, NULL));

    /* fnet_cancel with nothing out is a safe FNET_OK no-op. */
    EXPECT_OK(t, fnet_cancel(ha.net));

    /* Re-entering the network from inside a device callback returns FNET_ERR_BUSY. */
    wa.reenter_net = ha.net;
    wa.reenter_ran = 0;
    wa.reenter_err = FNET_OK;
    uint8_t changed = 9;
    EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, 5001000, &changed));
    EXPECT(t, wa.reenter_ran == 1);
    EXPECT_ERR(t, wa.reenter_err, FNET_ERR_BUSY);
    wa.reenter_net = NULL;

    /* Pending TCP SYN gives a non-negative poll delay. */
    fnet_tcp_stream_t s = {0};
    fnet_endpoint_t remote = ep(ip4(10, 1, 0, 2), 9000);
    EXPECT_OK(t, fnet_connect(ha.net, &remote, NULL, NULL, &s));
    EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, 5002000, &changed));
    delay = -1;
    EXPECT_OK(t, fnet_poll_delay(ha.net, 5002000, &delay));
    EXPECT(t, delay >= 0);

    EXPECT_OK(t, fnet_tcp_abort(ha.net, &s));
    host_destroy(t, &ha);
    host_destroy(t, &hb);
}

static void test_addresses_routes_and_multicast(struct test_ctx *t) {
    struct ring r_ab = {0}, r_ba = {0};
    struct wire wa = {.rx = &r_ba, .tx = &r_ab};
    fnet_limits_t lim = {
        .tcp_sockets = 1,
        .tcp_rx_bytes = 256,
        .tcp_tx_bytes = 256,
        .udp_sockets = 1,
        .udp_packets = 2,
        .udp_payload_bytes = 2048,
    };
    struct host ha;
    if (!host_create(t, &ha, &wa, 20, FNET_MEDIUM_IP, 1500, &lim, NULL, 0, 1000000)) {
        return;
    }

    /* Dual-stack IPv4 + IPv6 address assignment. */
    fnet_cidr_t dual[2] = {
        make_cidr(ip4(192, 0, 2, 10), 24),
        make_cidr(ip6_ula(1, 10), 64),
    };
    EXPECT_OK(t, fnet_set_addresses(ha.net, dual, 2));

    /* Prefix too long is refused for both IPv4 (>32) and IPv6 (>128). */
    fnet_cidr_t bad_v4_plen = make_cidr(ip4(192, 0, 2, 11), 33);
    EXPECT_ERR(t, fnet_set_addresses(ha.net, &bad_v4_plen, 1), FNET_ERR_PREFIX_TOO_LONG);
    fnet_cidr_t bad_v6_plen = make_cidr(ip6_ula(1, 11), 129);
    EXPECT_ERR(t, fnet_set_addresses(ha.net, &bad_v6_plen, 1), FNET_ERR_PREFIX_TOO_LONG);

    /* Missing address (FAMILY_NONE) gives UNADDRESSABLE; unknown family gives ARGUMENT. */
    fnet_cidr_t no_fam = make_cidr(ip_none(), 24);
    EXPECT_ERR(t, fnet_set_addresses(ha.net, &no_fam, 1), FNET_ERR_UNADDRESSABLE);
    fnet_ip_t unk_ip = ip_none();
    unk_ip.family = 99;
    fnet_cidr_t bad_fam = make_cidr(unk_ip, 24);
    EXPECT_ERR(t, fnet_set_addresses(ha.net, &bad_fam, 1), FNET_ERR_ARGUMENT);

    /* Invalid host addresses (loopback, multicast) are refused. */
    fnet_cidr_t loopback_v4 = make_cidr(ip4(127, 0, 0, 1), 8);
    EXPECT_ERR(t, fnet_set_addresses(ha.net, &loopback_v4, 1), FNET_ERR_ADDRESS);
    fnet_cidr_t mcast_v4 = make_cidr(ip4(224, 0, 0, 5), 24);
    EXPECT_ERR(t, fnet_set_addresses(ha.net, &mcast_v4, 1), FNET_ERR_ADDRESS);

    /* Default routes: set, replace, and remove for IPv4 and IPv6. */
    fnet_ip_t gw4_a = ip4(192, 0, 2, 1);
    fnet_ip_t gw4_b = ip4(192, 0, 2, 254);
    fnet_ip_t gw6_a = ip6_ula(1, 1);
    fnet_ip_t gw6_b = ip6_ula(1, 254);
    EXPECT_OK(t, fnet_set_default_route(ha.net, &gw4_a));
    EXPECT_OK(t, fnet_set_default_route(ha.net, &gw4_b));
    EXPECT_OK(t, fnet_set_default_route(ha.net, &gw6_a));
    EXPECT_OK(t, fnet_set_default_route(ha.net, &gw6_b));

    /* Verify off-link IPv4 and IPv6 UDP transmit succeeds with default routes. */
    fnet_udp_t u = {0};
    fnet_endpoint_t any_ep = ep(ip_none(), 5000);
    EXPECT_OK(t, fnet_bind_udp(ha.net, &any_ep, &u));

    fnet_endpoint_t off4 = ep(ip4(198, 51, 100, 7), 9000);
    uint8_t *room = NULL;
    EXPECT_OK(t, fnet_udp_reserve(ha.net, u, 4, &off4, &room));
    memcpy(room, "off4", 4);
    EXPECT_OK(t, fnet_udp_commit(ha.net, u));
    size_t before = wa.tx_frames;
    EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, 1001000, NULL));
    EXPECT(t, wa.tx_frames > before);

    fnet_endpoint_t off6 = ep(ip6_ula(99, 7), 9000);
    room = NULL;
    EXPECT_OK(t, fnet_udp_reserve(ha.net, u, 4, &off6, &room));
    memcpy(room, "off6", 4);
    EXPECT_OK(t, fnet_udp_commit(ha.net, u));
    before = wa.tx_frames;
    EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, 1002000, NULL));
    EXPECT(t, wa.tx_frames > before);

    /* Remove default routes (including idempotent second removal). */
    EXPECT_OK(t, fnet_remove_default_route(ha.net, FNET_IPV4));
    EXPECT_OK(t, fnet_remove_default_route(ha.net, FNET_IPV4));
    EXPECT_OK(t, fnet_remove_default_route(ha.net, FNET_IPV6));
    EXPECT_OK(t, fnet_remove_default_route(ha.net, FNET_IPV6));

    /* Invalid route families / router addresses are refused. */
    fnet_ip_t none = ip_none();
    EXPECT_ERR(t, fnet_set_default_route(ha.net, &none), FNET_ERR_UNADDRESSABLE);
    EXPECT_ERR(t, fnet_set_default_route(ha.net, &unk_ip), FNET_ERR_ARGUMENT);
    EXPECT_ERR(t, fnet_remove_default_route(ha.net, FNET_FAMILY_NONE), FNET_ERR_ARGUMENT);
    EXPECT_ERR(t, fnet_remove_default_route(ha.net, 99), FNET_ERR_ARGUMENT);

    /* Multicast join/leave for IPv4 and IPv6, with non-NULL and NULL outputs. */
    fnet_ip_t g4 = ip4(224, 0, 1, 50);
    fnet_ip_t g6 = ip6_mcast(0x00fb);
    uint8_t flag = 9;
    EXPECT_OK(t, fnet_join_multicast(ha.net, &g4, &flag));
    EXPECT_U8(t, flag, 1);
    /* Second join is idempotent: joined=1 means member now. */
    EXPECT_OK(t, fnet_join_multicast(ha.net, &g4, &flag));
    EXPECT_U8(t, flag, 1);
    EXPECT_OK(t, fnet_leave_multicast(ha.net, &g4, &flag));
    EXPECT_U8(t, flag, 1);
    EXPECT_OK(t, fnet_leave_multicast(ha.net, &g4, &flag));
    EXPECT_U8(t, flag, 0);

    EXPECT_OK(t, fnet_join_multicast(ha.net, &g6, &flag));
    EXPECT_U8(t, flag, 1);
    EXPECT_OK(t, fnet_join_multicast(ha.net, &g6, NULL));
    EXPECT_OK(t, fnet_leave_multicast(ha.net, &g6, NULL));
    EXPECT_OK(t, fnet_leave_multicast(ha.net, &g6, &flag));
    EXPECT_U8(t, flag, 0);

    /* Non-multicast IP returns joined=0; invalid family returns FNET_ERR_ARGUMENT. */
    fnet_ip_t uni4 = ip4(192, 0, 2, 10);
    flag = 9;
    EXPECT_OK(t, fnet_join_multicast(ha.net, &uni4, &flag));
    EXPECT_U8(t, flag, 0);
    EXPECT_ERR(t, fnet_join_multicast(ha.net, &none, &flag), FNET_ERR_UNADDRESSABLE);
    EXPECT_ERR(t, fnet_leave_multicast(ha.net, &none, &flag), FNET_ERR_UNADDRESSABLE);
    EXPECT_ERR(t, fnet_join_multicast(ha.net, &unk_ip, &flag), FNET_ERR_ARGUMENT);
    EXPECT_ERR(t, fnet_leave_multicast(ha.net, &unk_ip, &flag), FNET_ERR_ARGUMENT);

    /* Empty address list with NULL pointer clears interface addresses. */
    EXPECT_OK(t, fnet_udp_close(ha.net, &u));
    EXPECT_OK(t, fnet_set_addresses(ha.net, NULL, 0));

    host_destroy(t, &ha);
}

int main(void) {
    struct test_ctx ctx = {0, 0};
    test_error_messages(&ctx);
    test_layout_and_new_destroy(&ctx);
    test_poll_delay_and_reentry(&ctx);
    test_addresses_routes_and_multicast(&ctx);
    printf("test_net_and_config: %u passed, %u failed\n", ctx.passed, ctx.failed);
    return ctx.failed == 0 ? 0 : 1;
}
