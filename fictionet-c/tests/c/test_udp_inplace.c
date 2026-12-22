/*
 * C tests for all fictionet-c non-copying UDP and bootstrap lifecycle calls:
 * IPv4 and IPv6, bare IP and Ethernet, queue wrap, zero-length datagrams,
 * reserve/cancel/commit, fill_buf/cancel/consume, and bootstrap transitions.
 */
#include "harness.h"

static void run_udp_flow(struct test_ctx *t, int is_ipv6, uint8_t medium) {
    struct ring a_to_b = {0}, b_to_a = {0};
    struct wire wa = {.rx = &b_to_a, .tx = &a_to_b};
    struct wire wb = {.rx = &a_to_b, .tx = &b_to_a};
    size_t mtu = (medium == FNET_MEDIUM_ETHERNET) ? 1514 : 1500;
    /* Small queue to force packet-meta and payload ring wrap. */
    fnet_limits_t lim = {
        .udp_sockets = 3,
        .udp_packets = 2,
        .udp_payload_bytes = 2048,
    };
    fnet_ip_t addr_a = is_ipv6 ? ip6_ula(2, 1) : ip4(10, 20, 0, 1);
    fnet_ip_t addr_b = is_ipv6 ? ip6_ula(2, 2) : ip4(10, 20, 0, 2);
    uint8_t plen = is_ipv6 ? 64 : 24;
    fnet_cidr_t ca = make_cidr(addr_a, plen);
    fnet_cidr_t cb = make_cidr(addr_b, plen);
    int64_t now_us = 2000000;

    struct host ha, hb;
    uint8_t seed_base = (uint8_t)(30 + (is_ipv6 ? 10 : 0) + (medium == FNET_MEDIUM_ETHERNET ? 20 : 0));
    if (!host_create(t, &ha, &wa, seed_base, medium, mtu, &lim, &ca, 1, now_us) ||
        !host_create(t, &hb, &wb, (uint8_t)(seed_base + 1), medium, mtu, &lim, &cb, 1, now_us)) {
        return;
    }
    settle_link(t, &ha, &hb, &now_us, medium);

    /* Bind server on specific address + port, client on ephemeral port 0. */
    fnet_endpoint_t srv_ep = ep(addr_b, 7007);
    fnet_endpoint_t cli_ep = ep(ip_none(), 0);
    fnet_udp_t srv = {0}, cli = {0};
    EXPECT_OK(t, fnet_bind_udp(hb.net, &srv_ep, &srv));
    EXPECT_OK(t, fnet_bind_udp(ha.net, &cli_ep, &cli));

    /* Refused binds: port in use and address not held by interface. */
    fnet_udp_t dup = {0};
    EXPECT_ERR(t, fnet_bind_udp(hb.net, &srv_ep, &dup), FNET_ERR_IN_USE);
    fnet_endpoint_t foreign = ep(is_ipv6 ? ip6_ula(2, 99) : ip4(10, 20, 0, 99), 7008);
    EXPECT_ERR(t, fnet_bind_udp(hb.net, &foreign, &dup), FNET_ERR_NOT_LOCAL);

    /* Status checks on bound sockets. */
    fnet_udp_status_t st_cli, st_srv;
    memset(&st_cli, 0, sizeof st_cli);
    memset(&st_srv, 0, sizeof st_srv);
    EXPECT_OK(t, fnet_udp_status(ha.net, cli, &st_cli));
    EXPECT_OK(t, fnet_udp_status(hb.net, srv, &st_srv));
    EXPECT_U8(t, st_cli.is_open, 1);
    EXPECT_U8(t, st_cli.can_send, 1);
    EXPECT_U8(t, st_cli.can_recv, 0);
    EXPECT(t, st_cli.endpoint.port != 0);
    EXPECT_SZ(t, st_cli.packet_send_capacity, 2);
    EXPECT_SZ(t, st_cli.payload_send_capacity, 2048);
    EXPECT_SZ(t, st_cli.send_queue, 0);
    EXPECT_SZ(t, st_cli.recv_queue, 0);
    EXPECT(t, ep_eq(st_srv.endpoint, srv_ep));
    uint16_t cli_port = st_cli.endpoint.port;

    /* Empty queue fill_buf and consume both return FNET_ERR_WOULD_BLOCK. */
    const uint8_t *rdata = NULL;
    size_t rlen = 999;
    fnet_endpoint_t from;
    memset(&from, 0, sizeof from);
    EXPECT_ERR(t, fnet_udp_fill_buf(hb.net, srv, &rdata, &rlen, &from), FNET_ERR_WOULD_BLOCK);
    EXPECT_ERR(t, fnet_udp_consume(hb.net, srv), FNET_ERR_WOULD_BLOCK);

    /* Reserve + cancel: network stays busy until cancel, nothing queued. */
    uint8_t *room = NULL;
    EXPECT_OK(t, fnet_udp_reserve(ha.net, cli, 12, &srv_ep, &room));
    EXPECT(t, room != NULL);
    memcpy(room, "aborted-data", 12);
    EXPECT_ERR(t, fnet_poll(ha.net, &ha.dev, now_us, NULL), FNET_ERR_BUSY);
    EXPECT_ERR(t, fnet_udp_status(ha.net, cli, &st_cli), FNET_ERR_BUSY);
    EXPECT_ERR(t, fnet_destroy(&ha.net), FNET_ERR_BUSY);
    EXPECT_OK(t, fnet_cancel(ha.net));
    EXPECT_ERR(t, fnet_udp_commit(ha.net, cli), FNET_ERR_INVALID_COUNT);
    EXPECT_OK(t, fnet_udp_status(ha.net, cli, &st_cli));
    EXPECT_SZ(t, st_cli.send_queue, 0);

    /* Unaddressable (port 0) and too-large (>MTU) datagrams refused. */
    fnet_endpoint_t bad_dst = ep(addr_b, 0);
    EXPECT_ERR(t, fnet_udp_reserve(ha.net, cli, 4, &bad_dst, &room), FNET_ERR_UNADDRESSABLE);
    EXPECT_ERR(t, fnet_udp_reserve(ha.net, cli, 2000, &srv_ep, &room), FNET_ERR_TOO_LARGE);

    /* Zero-length datagram round-trip. */
    room = NULL;
    EXPECT_OK(t, fnet_udp_reserve(ha.net, cli, 0, &srv_ep, &room));
    EXPECT_OK(t, fnet_udp_commit(ha.net, cli));
    poll_pair(t, &ha, &hb, &now_us, 8, 1000);
    EXPECT_OK(t, fnet_udp_fill_buf(hb.net, srv, &rdata, &rlen, &from));
    EXPECT_SZ(t, rlen, 0);
    EXPECT(t, ip_eq(from.addr, addr_a));
    EXPECT(t, from.port == cli_port);
    EXPECT_OK(t, fnet_udp_consume(hb.net, srv));

    /* Queue wrap test: 3 batches of 2 datagrams (6 total > udp_packets=2 & 64B payload). */
    for (int batch = 0; batch < 3; batch++) {
        uint8_t msg0[900], msg1[900];
        for (size_t i = 0; i < sizeof msg0; i++) {
            msg0[i] = (uint8_t)(batch * 50 + i);
            msg1[i] = (uint8_t)(batch * 50 + 25 + i);
        }
        EXPECT_OK(t, fnet_udp_reserve(ha.net, cli, sizeof msg0, &srv_ep, &room));
        memcpy(room, msg0, sizeof msg0);
        EXPECT_OK(t, fnet_udp_commit(ha.net, cli));

        EXPECT_OK(t, fnet_udp_reserve(ha.net, cli, sizeof msg1, &srv_ep, &room));
        memcpy(room, msg1, sizeof msg1);
        EXPECT_OK(t, fnet_udp_commit(ha.net, cli));

        /* Third packet exceeds udp_packets=2 queue capacity. */
        EXPECT_ERR(t, fnet_udp_reserve(ha.net, cli, 4, &srv_ep, &room), FNET_ERR_WOULD_BLOCK);

        poll_pair(t, &ha, &hb, &now_us, 8, 1000);

        /* First datagram: peek via fill_buf -> cancel (stays!) -> fill_buf -> consume. */
        EXPECT_OK(t, fnet_udp_fill_buf(hb.net, srv, &rdata, &rlen, &from));
        EXPECT_SZ(t, rlen, sizeof msg0);
        EXPECT(t, memcmp(rdata, msg0, sizeof msg0) == 0);
        EXPECT(t, ip_eq(from.addr, addr_a) && from.port == cli_port);
        EXPECT_ERR(t, fnet_udp_status(hb.net, srv, &st_srv), FNET_ERR_BUSY);
        EXPECT_OK(t, fnet_cancel(hb.net));

        /* Re-read with from == NULL and consume. */
        EXPECT_OK(t, fnet_udp_fill_buf(hb.net, srv, &rdata, &rlen, NULL));
        EXPECT_SZ(t, rlen, sizeof msg0);
        EXPECT(t, memcmp(rdata, msg0, sizeof msg0) == 0);
        EXPECT_OK(t, fnet_udp_consume(hb.net, srv));

        /* Second datagram: verify content, then test drop-without-fill_buf on last batch. */
        EXPECT_OK(t, fnet_udp_fill_buf(hb.net, srv, &rdata, &rlen, &from));
        EXPECT_SZ(t, rlen, sizeof msg1);
        EXPECT(t, memcmp(rdata, msg1, sizeof msg1) == 0);
        if (batch == 2) {
            EXPECT_OK(t, fnet_cancel(hb.net));
            /* Drop oldest datagram with no buffer out. */
            EXPECT_OK(t, fnet_udp_consume(hb.net, srv));
        } else {
            EXPECT_OK(t, fnet_udp_consume(hb.net, srv));
        }
        EXPECT_ERR(t, fnet_udp_fill_buf(hb.net, srv, &rdata, &rlen, NULL), FNET_ERR_WOULD_BLOCK);
    }

    /* Server replies back to client in place. */
    fnet_endpoint_t back_ep = ep(addr_a, cli_port);
    EXPECT_OK(t, fnet_udp_reserve(hb.net, srv, 5, &back_ep, &room));
    memcpy(room, "reply", 5);
    EXPECT_OK(t, fnet_udp_commit(hb.net, srv));
    poll_pair(t, &ha, &hb, &now_us, 8, 1000);
    EXPECT_OK(t, fnet_udp_fill_buf(ha.net, cli, &rdata, &rlen, &from));
    EXPECT_SZ(t, rlen, 5);
    EXPECT(t, memcmp(rdata, "reply", 5) == 0);
    EXPECT(t, ep_eq(from, srv_ep));
    EXPECT_OK(t, fnet_udp_consume(ha.net, cli));

    /* Close clears handles. */
    EXPECT_OK(t, fnet_udp_close(ha.net, &cli));
    EXPECT(t, cli.index == 0 && cli.serial == 0);
    EXPECT_OK(t, fnet_udp_close(hb.net, &srv));
    EXPECT(t, srv.index == 0 && srv.serial == 0);

    host_destroy(t, &ha);
    host_destroy(t, &hb);
}

static void test_bootstrap_lifecycle(struct test_ctx *t) {
    struct ring r = {0};
    struct wire w = {.rx = &r, .tx = &r};
    fnet_limits_t lim = {.udp_sockets = 2, .udp_packets = 2, .udp_payload_bytes = 2048};
    fnet_cidr_t cidr = make_cidr(ip4(10, 30, 0, 1), 24);
    struct host h;
    if (!host_create(t, &h, &w, 80, FNET_MEDIUM_IP, 1500, &lim, &cidr, 1, 0)) {
        return;
    }

    /* Bound to a specific IPv4 address -> FNET_ERR_NOT_ANY_IPV4, handle stays valid. */
    fnet_udp_t spec = {0};
    fnet_endpoint_t spec_ep = ep(ip4(10, 30, 0, 1), 6800);
    EXPECT_OK(t, fnet_bind_udp(h.net, &spec_ep, &spec));
    fnet_bootstrap_t boot = {0};
    fnet_udp_t saved_spec = spec;
    EXPECT_ERR(t, fnet_start_bootstrap(h.net, &spec, &boot), FNET_ERR_NOT_ANY_IPV4);
    EXPECT(t, spec.index == saved_spec.index && spec.serial == saved_spec.serial);
    EXPECT_OK(t, fnet_udp_close(h.net, &spec));

    /* Bound to port alone -> start_bootstrap -> end_bootstrap -> start_bootstrap -> close. */
    fnet_udp_t dhcp = {0};
    fnet_endpoint_t dhcp_ep = ep(ip_none(), 68);
    EXPECT_OK(t, fnet_bind_udp(h.net, &dhcp_ep, &dhcp));
    EXPECT_OK(t, fnet_start_bootstrap(h.net, &dhcp, &boot));
    EXPECT(t, dhcp.index == 0 && dhcp.serial == 0);
    EXPECT(t, boot.serial != 0);

    /* End bootstrap returns a fresh usable UDP handle and clears bootstrap handle. */
    fnet_udp_t back = {0};
    EXPECT_OK(t, fnet_end_bootstrap(h.net, &boot, &back));
    EXPECT(t, boot.index == 0 && boot.serial == 0);
    EXPECT(t, back.serial != 0);
    fnet_udp_status_t st;
    EXPECT_OK(t, fnet_udp_status(h.net, back, &st));
    EXPECT(t, st.endpoint.port == 68);

    /* Start bootstrap again and close directly via fnet_bootstrap_close. */
    EXPECT_OK(t, fnet_start_bootstrap(h.net, &back, &boot));
    EXPECT_OK(t, fnet_bootstrap_close(h.net, &boot));
    EXPECT(t, boot.index == 0 && boot.serial == 0);

    host_destroy(t, &h);
}

int main(void) {
    struct test_ctx ctx = {0, 0};
    run_udp_flow(&ctx, 0, FNET_MEDIUM_IP);
    run_udp_flow(&ctx, 1, FNET_MEDIUM_IP);
    run_udp_flow(&ctx, 0, FNET_MEDIUM_ETHERNET);
    run_udp_flow(&ctx, 1, FNET_MEDIUM_ETHERNET);
    test_bootstrap_lifecycle(&ctx);
    printf("test_udp_inplace: %u passed, %u failed\n", ctx.passed, ctx.failed);
    return ctx.failed == 0 ? 0 : 1;
}
