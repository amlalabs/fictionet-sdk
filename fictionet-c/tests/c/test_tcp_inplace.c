/*
 * C tests for all fictionet-c non-copying TCP calls:
 * IPv4 and IPv6, bare IP and Ethernet, options, ring-buffer wrap on both
 * reserve/commit and fill_buf/consume, cancel, busy rule, shutdown, close,
 * abort/reset, refused, timed out, and listener row exhaustion.
 */
#include "harness.h"

static void send_all_inplace(struct test_ctx *t, struct host *sender, struct host *receiver,
                             fnet_tcp_stream_t s, const uint8_t *src, size_t total,
                             int64_t *now_us) {
    size_t off = 0;
    int guard = 0;
    while (off < total && guard < 200) {
        uint8_t *room = NULL;
        size_t len = 0;
        fnet_err_t e = fnet_tcp_reserve(sender->net, s, &room, &len);
        if (e == FNET_OK) {
            EXPECT(t, room != NULL && len > 0);
            size_t take = (total - off < len) ? (total - off) : len;
            memcpy(room, src + off, take);
            EXPECT_OK(t, fnet_tcp_commit(sender->net, s, take));
            off += take;
        } else {
            EXPECT_ERR(t, e, FNET_ERR_WOULD_BLOCK);
        }
        poll_pair(t, sender, receiver, now_us, 2, 1000);
        guard++;
    }
    EXPECT_SZ(t, off, total);
}

static void recv_all_inplace(struct test_ctx *t, struct host *receiver, struct host *sender,
                             fnet_tcp_stream_t s, uint8_t *dst, size_t total, int64_t *now_us) {
    size_t off = 0;
    int guard = 0;
    while (off < total && guard < 200) {
        const uint8_t *data = NULL;
        size_t len = 0;
        fnet_err_t e = fnet_tcp_fill_buf(receiver->net, s, &data, &len);
        if (e == FNET_OK) {
            EXPECT(t, data != NULL && len > 0);
            size_t take = (total - off < len) ? (total - off) : len;
            memcpy(dst + off, data, take);
            EXPECT_OK(t, fnet_tcp_consume(receiver->net, s, take));
            off += take;
        } else {
            EXPECT_ERR(t, e, FNET_ERR_WOULD_BLOCK);
            poll_pair(t, sender, receiver, now_us, 2, 1000);
        }
        guard++;
    }
    EXPECT_SZ(t, off, total);
}

static void run_tcp_flow(struct test_ctx *t, int is_ipv6, uint8_t medium) {
    struct ring a_to_b = {0}, b_to_a = {0};
    struct wire wa = {.rx = &b_to_a, .tx = &a_to_b};
    struct wire wb = {.rx = &a_to_b, .tx = &b_to_a};
    size_t mtu = (medium == FNET_MEDIUM_ETHERNET) ? 1514 : 1500;
    /* Small 64-byte TCP rings force wrap on both send and receive sides. */
    fnet_limits_t lim = {.tcp_sockets = 4, .tcp_rx_bytes = 64, .tcp_tx_bytes = 64};
    fnet_ip_t addr_a = is_ipv6 ? ip6_ula(3, 1) : ip4(10, 40, 0, 1);
    fnet_ip_t addr_b = is_ipv6 ? ip6_ula(3, 2) : ip4(10, 40, 0, 2);
    uint8_t plen = is_ipv6 ? 64 : 24;
    fnet_cidr_t ca = make_cidr(addr_a, plen);
    fnet_cidr_t cb = make_cidr(addr_b, plen);
    int64_t now_us = 3000000;

    uint8_t seed_base = (uint8_t)(40 + (is_ipv6 ? 10 : 0) + (medium == FNET_MEDIUM_ETHERNET ? 20 : 0));
    struct host ha, hb;
    if (!host_create(t, &ha, &wa, seed_base, medium, mtu, &lim, &ca, 1, now_us) ||
        !host_create(t, &hb, &wb, (uint8_t)(seed_base + 1), medium, mtu, &lim, &cb, 1, now_us)) {
        return;
    }
    settle_link(t, &ha, &hb, &now_us, medium);

    /* Listen with custom options on server b. */
    fnet_tcp_options_t listen_opts = {
        .timeout_us = 5000000,
        .keep_alive_us = 2000000,
        .ack_delay_us = 10000,
        .nagle = 0,
        .hop_limit = 42,
        .tos = 0x28,
        .congestion = FNET_CUBIC,
        .timestamps = 1,
    };
    fnet_endpoint_t srv_ep = ep(addr_b, 8080);
    fnet_tcp_listener_t lst = {0};
    EXPECT_OK(t, fnet_listen(hb.net, &srv_ep, &listen_opts, &lst));

    uint8_t is_lst = 0;
    EXPECT_OK(t, fnet_is_listening(hb.net, lst, &is_lst));
    EXPECT_U8(t, is_lst, 1);

    /* Accept before any client connects returns FNET_ERR_WOULD_BLOCK. */
    fnet_tcp_stream_t srv = {0};
    EXPECT_ERR(t, fnet_accept(hb.net, lst, &srv), FNET_ERR_WOULD_BLOCK);

    /* Connect from client a (ephemeral local port, default options). */
    fnet_tcp_stream_t cli = {0};
    EXPECT_OK(t, fnet_connect(ha.net, &srv_ep, NULL, NULL, &cli));

    /* Handshake. */
    int accepted = 0;
    for (int i = 0; i < 40 && !accepted; i++) {
        poll_pair(t, &ha, &hb, &now_us, 1, 5000);
        fnet_err_t e = fnet_accept(hb.net, lst, &srv);
        if (e == FNET_OK) {
            accepted = 1;
        } else {
            EXPECT_ERR(t, e, FNET_ERR_WOULD_BLOCK);
        }
    }
    EXPECT(t, accepted == 1);
    poll_pair(t, &ha, &hb, &now_us, 4, 5000);

    /* Verify TCP status on both ends. */
    fnet_tcp_status_t st_cli, st_srv;
    EXPECT_OK(t, fnet_tcp_status(ha.net, cli, &st_cli));
    EXPECT_OK(t, fnet_tcp_status(hb.net, srv, &st_srv));
    EXPECT_U8(t, st_cli.state, FNET_ESTABLISHED);
    EXPECT_U8(t, st_cli.is_open, 1);
    EXPECT_U8(t, st_cli.is_active, 1);
    EXPECT_U8(t, st_cli.may_send, 1);
    EXPECT_U8(t, st_cli.may_recv, 1);
    EXPECT_U8(t, st_cli.can_send, 1);
    EXPECT_SZ(t, st_cli.send_capacity, 64);
    EXPECT_SZ(t, st_cli.recv_capacity, 64);
    EXPECT(t, ip_eq(st_cli.local.addr, addr_a));
    EXPECT(t, ep_eq(st_cli.remote, srv_ep));
    EXPECT_U8(t, st_srv.state, FNET_ESTABLISHED);
    EXPECT(t, ep_eq(st_srv.local, srv_ep));
    EXPECT(t, ip_eq(st_srv.remote.addr, addr_a));
    EXPECT(t, st_srv.remote.port == st_cli.local.port);

    /* Verify accepted stream inherited listener options, then test options set/get. */
    fnet_tcp_options_t got_opts;
    EXPECT_OK(t, fnet_tcp_options(hb.net, srv, &got_opts));
    EXPECT(t, got_opts.timeout_us == listen_opts.timeout_us);
    EXPECT(t, got_opts.keep_alive_us == listen_opts.keep_alive_us);
    EXPECT(t, got_opts.ack_delay_us == listen_opts.ack_delay_us);
    EXPECT_U8(t, got_opts.nagle, 0);
    EXPECT_U8(t, got_opts.hop_limit, 42);
    EXPECT_U8(t, got_opts.tos, 0x28);
    EXPECT_U8(t, got_opts.congestion, FNET_CUBIC);
    EXPECT_U8(t, got_opts.timestamps, 1);

    fnet_tcp_options_t new_opts = {
        .timeout_us = -1,
        .keep_alive_us = -1,
        .ack_delay_us = -1,
        .nagle = 0,
        .hop_limit = 64,
        .tos = 0,
        .congestion = FNET_RENO,
        .timestamps = 0,
    };
    EXPECT_OK(t, fnet_tcp_set_options(ha.net, cli, &new_opts));
    EXPECT_OK(t, fnet_tcp_options(ha.net, cli, &got_opts));
    EXPECT(t, got_opts.timeout_us == -1);
    EXPECT_U8(t, got_opts.congestion, FNET_RENO);
    EXPECT_U8(t, got_opts.hop_limit, 64);

    /* Invalid congestion enum is refused; ack_delay > 200 ms clamps to 200 ms. */
    fnet_tcp_options_t bad_opts = new_opts;
    bad_opts.congestion = 99;
    EXPECT_ERR(t, fnet_tcp_set_options(ha.net, cli, &bad_opts), FNET_ERR_ARGUMENT);

    fnet_tcp_options_t clamped = new_opts;
    clamped.ack_delay_us = 250000;
    EXPECT_OK(t, fnet_tcp_set_options(ha.net, cli, &clamped));
    EXPECT_OK(t, fnet_tcp_options(ha.net, cli, &got_opts));
    EXPECT(t, got_opts.ack_delay_us <= 200000);
    EXPECT_OK(t, fnet_tcp_set_options(ha.net, cli, &new_opts));

    /* Empty stream fill_buf returns FNET_ERR_WOULD_BLOCK. */
    const uint8_t *rdata = NULL;
    size_t rlen = 0;
    EXPECT_ERR(t, fnet_tcp_fill_buf(hb.net, srv, &rdata, &rlen), FNET_ERR_WOULD_BLOCK);

    /* Reserve + busy rule + cancel + bad commit + zero commit. */
    uint8_t *room = NULL;
    size_t room_len = 0;
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT(t, room != NULL && room_len == 64);
    memset(room, 0xaa, 10);
    EXPECT_ERR(t, fnet_poll(ha.net, &ha.dev, now_us, NULL), FNET_ERR_BUSY);
    EXPECT_ERR(t, fnet_tcp_status(ha.net, cli, &st_cli), FNET_ERR_BUSY);
    EXPECT_ERR(t, fnet_destroy(&ha.net), FNET_ERR_BUSY);
    EXPECT_OK(t, fnet_cancel(ha.net));
    EXPECT_ERR(t, fnet_tcp_commit(ha.net, cli, 1), FNET_ERR_INVALID_COUNT);
    EXPECT_OK(t, fnet_tcp_status(ha.net, cli, &st_cli));
    EXPECT_SZ(t, st_cli.send_queue, 0);

    /* Commit past reserved room returns FNET_ERR_INVALID_COUNT and releases the room. */
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT_ERR(t, fnet_tcp_commit(ha.net, cli, room_len + 1), FNET_ERR_INVALID_COUNT);
    EXPECT_OK(t, fnet_tcp_status(ha.net, cli, &st_cli));
    EXPECT_SZ(t, st_cli.send_queue, 0);

    /* Commit of 0 bytes succeeds and queues nothing. */
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 0));
    EXPECT_OK(t, fnet_tcp_status(ha.net, cli, &st_cli));
    EXPECT_SZ(t, st_cli.send_queue, 0);

    /*
     * Ring-buffer wrap test on 64-byte TX and RX rings:
     * Keep buffers non-empty when advancing head so the ring genuinely wraps
     * across offset 64 -> 0 (draining to 0 resets head to 0).
     *
     * Step 1: send 32B, poll ha once (in transit), queue 16B more before ACK returns,
     * then poll so 32B are ACKed while 16B remain in TX -> TX head=32, len=16, free=[48..64)+[0..32).
     * Wait: on receiver, 48B arrive at [0..48). Consume ONLY 32B -> RX head=32, len=16.
     */
    uint8_t phase1[48];
    for (size_t i = 0; i < sizeof phase1; i++) {
        phase1[i] = (uint8_t)(i + 1);
    }
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT_SZ(t, room_len, 64);
    memcpy(room, phase1, 48);
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 48));
    poll_pair(t, &ha, &hb, &now_us, 8, 5000);

    /* Receiver has 48 bytes at [0..48); consume only 32 so head=32, len=16 (non-empty). */
    EXPECT_OK(t, fnet_tcp_fill_buf(hb.net, srv, &rdata, &rlen));
    EXPECT_SZ(t, rlen, 48);
    EXPECT(t, memcmp(rdata, phase1, 32) == 0);
    EXPECT_OK(t, fnet_tcp_consume(hb.net, srv, 32));
    EXPECT_OK(t, fnet_tcp_status(hb.net, srv, &st_srv));
    EXPECT_SZ(t, st_srv.recv_queue, 16);

    /*
     * Step 2 (TX wrap + RX wrap):
     * First exercise TX wrap by blocking server ACKs briefly:
     * send 32B (in transit), allow server to ACK 32B while 16B more are held -> or
     * fill 44B to receiver: receiver has head=32, len=16, so 44 new bytes land at
     * [48..64) (16B) and wrap to [0..28) (28B)! Total recv_queue = 60B (32B + 28B).
     */
    uint8_t phase2[44];
    for (size_t i = 0; i < sizeof phase2; i++) {
        phase2[i] = (uint8_t)(100 + i);
    }
    /* Send first 32B of phase2, then before ACK arrives hold 12B, verify TX reserve wraps. */
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT(t, room_len >= 32);
    memcpy(room, phase2, 32);
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 32));
    /* Poll once so 32B go out and server sends ACK, then queue 12B while 32B ACK returns. */
    EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, now_us, NULL));
    EXPECT_OK(t, fnet_poll(hb.net, &hb.dev, now_us, NULL));
    now_us += 5000;
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT(t, room_len >= 12);
    memcpy(room, phase2 + 32, 12);
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 12));

    /* Now let remaining frames settle; receiver gets all 44B of phase2. */
    poll_pair(t, &ha, &hb, &now_us, 12, 5000);
    EXPECT_OK(t, fnet_tcp_status(hb.net, srv, &st_srv));
    EXPECT_SZ(t, st_srv.recv_queue, 60);

    /* First fill_buf returns ONLY the first contiguous run: 32B at [32..64) = phase1[32..48] + phase2[0..16]. */
    EXPECT_OK(t, fnet_tcp_fill_buf(hb.net, srv, &rdata, &rlen));
    EXPECT_SZ(t, rlen, 32);
    EXPECT(t, memcmp(rdata, phase1 + 32, 16) == 0);
    EXPECT(t, memcmp(rdata + 16, phase2, 16) == 0);

    /* Network is busy while fill_buf data is out. */
    EXPECT_ERR(t, fnet_tcp_status(hb.net, srv, &st_srv), FNET_ERR_BUSY);

    /* Consuming past the first contiguous run (33 > 32, even though recv_queue == 60) fails,
     * and leaves the fill_buf buffer out until a valid consume or cancel. */
    EXPECT_ERR(t, fnet_tcp_consume(hb.net, srv, 33), FNET_ERR_INVALID_COUNT);
    EXPECT_ERR(t, fnet_tcp_status(hb.net, srv, &st_srv), FNET_ERR_BUSY);

    /* Cancel out of fill_buf and verify consume with no buffer out also enforces wrap boundary. */
    EXPECT_OK(t, fnet_cancel(hb.net));
    EXPECT_ERR(t, fnet_tcp_consume(hb.net, srv, 33), FNET_ERR_INVALID_COUNT);
    EXPECT_OK(t, fnet_tcp_consume(hb.net, srv, 0));
    EXPECT_OK(t, fnet_tcp_fill_buf(hb.net, srv, &rdata, &rlen));
    EXPECT_SZ(t, rlen, 32);

    /* Consume the exact first run (32 bytes), advancing head across wrap to 0. */
    EXPECT_OK(t, fnet_tcp_consume(hb.net, srv, 32));
    EXPECT_OK(t, fnet_tcp_status(hb.net, srv, &st_srv));
    EXPECT_SZ(t, st_srv.recv_queue, 28);

    /* Second fill_buf returns the wrapped tail: 28B at [0..28) = phase2[16..44]. */
    EXPECT_OK(t, fnet_tcp_fill_buf(hb.net, srv, &rdata, &rlen));
    EXPECT_SZ(t, rlen, 28);
    EXPECT(t, memcmp(rdata, phase2 + 16, 28) == 0);

    /* Partial consume of 10 bytes, then fill_buf -> cancel -> consume without fill_buf. */
    EXPECT_OK(t, fnet_tcp_consume(hb.net, srv, 10));
    EXPECT_OK(t, fnet_tcp_fill_buf(hb.net, srv, &rdata, &rlen));
    EXPECT_SZ(t, rlen, 18);
    EXPECT(t, memcmp(rdata, phase2 + 26, 18) == 0);
    EXPECT_OK(t, fnet_cancel(hb.net));

    /* After cancel, all 18 bytes remain ready and can be consumed directly. */
    EXPECT_OK(t, fnet_tcp_status(hb.net, srv, &st_srv));
    EXPECT_SZ(t, st_srv.recv_queue, 18);
    EXPECT_OK(t, fnet_tcp_consume(hb.net, srv, 18));
    EXPECT_OK(t, fnet_tcp_status(hb.net, srv, &st_srv));
    EXPECT_SZ(t, st_srv.recv_queue, 0);

    /* Also explicitly force TX ring wrap on 64-byte send ring:
     * Disable server delayed ACK so 40B are ACKed on the single b poll below. */
    EXPECT_OK(t, fnet_tcp_set_options(hb.net, srv, &new_opts));
    /* Let b advertise its fresh 64-byte receive window to a after draining phase2. */
    poll_pair(t, &ha, &hb, &now_us, 4, 5000);
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT_SZ(t, room_len, 64);
    uint8_t txw[68];
    for (size_t i = 0; i < sizeof txw; i++) {
        txw[i] = (uint8_t)(200 + i);
    }
    memcpy(room, txw, 40);
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 40));
    /* Let a transmit 40B, then advance past delayed-ACK so b emits ACK before a reads it. */
    EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, now_us, NULL));
    EXPECT_OK(t, fnet_poll(hb.net, &hb.dev, now_us, NULL));
    now_us += 250000;
    EXPECT_OK(t, fnet_poll(hb.net, &hb.dev, now_us, NULL));
    /* Queue 20B more at [40..60) BEFORE a reads the ACK for [0..40). */
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT_SZ(t, room_len, 24);
    memcpy(room, txw + 40, 20);
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 20));
    /* Now poll a once: a reads ACK for first 40B (head advances to 40!) and sends next 20B (still unacked -> head=40, len=20). */
    EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, now_us, NULL));
    now_us += 5000;
    /* Reserve now MUST see ONLY the 4 bytes at [60..64) before wrap! */
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT_SZ(t, room_len, 4);
    memcpy(room, txw + 60, 4);
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 4));
    /* Next reserve wraps to [0..40) and gives 40 bytes! */
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    EXPECT_SZ(t, room_len, 40);
    memcpy(room, txw + 64, 4);
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 4));
    /* Drain all 68 bytes on receiver and verify exact order across TX wrap! */
    uint8_t txw_got[68];
    recv_all_inplace(t, &hb, &ha, srv, txw_got, sizeof txw_got, &now_us);
    EXPECT(t, memcmp(txw, txw_got, sizeof txw) == 0);

    /* Half-close: client sends final bytes and calls fnet_tcp_shutdown. */
    const uint8_t fin_msg[6] = {0x62, 0x79, 0x65, 0x21, 0x21, 0x21};
    send_all_inplace(t, &ha, &hb, cli, fin_msg, sizeof fin_msg, &now_us);
    EXPECT_OK(t, fnet_tcp_shutdown(ha.net, cli));
    poll_pair(t, &ha, &hb, &now_us, 10, 5000);

    /* Server drains remaining bytes, then sees FNET_ERR_FINISHED on fill_buf. */
    uint8_t fin_got[6] = {0};
    recv_all_inplace(t, &hb, &ha, srv, fin_got, sizeof fin_got, &now_us);
    EXPECT(t, memcmp(fin_got, fin_msg, sizeof fin_msg) == 0);
    EXPECT_ERR(t, fnet_tcp_fill_buf(hb.net, srv, &rdata, &rlen), FNET_ERR_FINISHED);

    /* Server sends reply from CLOSE_WAIT and closes gracefully. */
    const uint8_t ack_msg[4] = {0x64, 0x6f, 0x6e, 0x65};
    send_all_inplace(t, &hb, &ha, srv, ack_msg, sizeof ack_msg, &now_us);
    EXPECT_OK(t, fnet_tcp_close(hb.net, &srv));
    EXPECT(t, srv.index == 0 && srv.serial == 0);
    poll_pair(t, &ha, &hb, &now_us, 10, 5000);

    uint8_t ack_got[4] = {0};
    recv_all_inplace(t, &ha, &hb, cli, ack_got, sizeof ack_got, &now_us);
    EXPECT(t, memcmp(ack_got, ack_msg, sizeof ack_msg) == 0);
    EXPECT_ERR(t, fnet_tcp_fill_buf(ha.net, cli, &rdata, &rlen), FNET_ERR_FINISHED);

    EXPECT_OK(t, fnet_tcp_close(ha.net, &cli));
    EXPECT(t, cli.index == 0 && cli.serial == 0);
    EXPECT_OK(t, fnet_listener_close(hb.net, &lst));
    EXPECT(t, lst.index == 0 && lst.serial == 0);

    host_destroy(t, &ha);
    host_destroy(t, &hb);
}

static void run_tcp_end_conditions(struct test_ctx *t, int is_ipv6) {
    struct ring a_to_b = {0}, b_to_a = {0};
    struct wire wa = {.rx = &b_to_a, .tx = &a_to_b};
    struct wire wb = {.rx = &a_to_b, .tx = &b_to_a};
    fnet_limits_t lim = {.tcp_sockets = 4, .tcp_rx_bytes = 256, .tcp_tx_bytes = 256};
    fnet_ip_t addr_a = is_ipv6 ? ip6_ula(4, 1) : ip4(10, 50, 0, 1);
    fnet_ip_t addr_b = is_ipv6 ? ip6_ula(4, 2) : ip4(10, 50, 0, 2);
    uint8_t plen = is_ipv6 ? 64 : 24;
    fnet_cidr_t ca = make_cidr(addr_a, plen);
    fnet_cidr_t cb = make_cidr(addr_b, plen);
    int64_t now_us = 4000000;

    struct host ha, hb;
    uint8_t seed = is_ipv6 ? 92 : 90;
    if (!host_create(t, &ha, &wa, seed, FNET_MEDIUM_IP, 1500, &lim, &ca, 1, now_us) ||
        !host_create(t, &hb, &wb, (uint8_t)(seed + 1), FNET_MEDIUM_IP, 1500, &lim, &cb, 1, now_us)) {
        return;
    }

    settle_link(t, &ha, &hb, &now_us, FNET_MEDIUM_IP);

    /* 1. FNET_ERR_REFUSED: connect to closed port. */
    fnet_endpoint_t closed_ep = ep(addr_b, 9999);
    fnet_tcp_stream_t ref = {0};
    EXPECT_OK(t, fnet_connect(ha.net, &closed_ep, NULL, NULL, &ref));
    /* Before handshake finishes, fill_buf returns FNET_ERR_INVALID_STATE. */
    const uint8_t *rdata = NULL;
    size_t rlen = 0;
    EXPECT_ERR(t, fnet_tcp_fill_buf(ha.net, ref, &rdata, &rlen), FNET_ERR_INVALID_STATE);
    poll_pair(t, &ha, &hb, &now_us, 12, 5000);
    EXPECT_ERR(t, fnet_tcp_fill_buf(ha.net, ref, &rdata, &rlen), FNET_ERR_REFUSED);
    EXPECT_OK(t, fnet_tcp_close(ha.net, &ref));

    /* 2. FNET_ERR_RESET: peer sends data, then calls fnet_tcp_abort. */
    fnet_endpoint_t srv_ep = ep(addr_b, 8181);
    fnet_tcp_listener_t lst = {0};
    EXPECT_OK(t, fnet_listen(hb.net, &srv_ep, NULL, &lst));

    fnet_tcp_stream_t cli = {0}, srv = {0};
    EXPECT_OK(t, fnet_connect(ha.net, &srv_ep, NULL, NULL, &cli));
    poll_pair(t, &ha, &hb, &now_us, 8, 5000);
    EXPECT_OK(t, fnet_accept(hb.net, lst, &srv));

    const uint8_t payload[5] = {0x72, 0x73, 0x74, 0x6f, 0x6b};
    send_all_inplace(t, &hb, &ha, srv, payload, sizeof payload, &now_us);
    EXPECT_OK(t, fnet_tcp_abort(hb.net, &srv));
    EXPECT(t, srv.index == 0 && srv.serial == 0);
    poll_pair(t, &ha, &hb, &now_us, 8, 5000);

    /* Unread bytes arrive before FNET_ERR_RESET. */
    EXPECT_OK(t, fnet_tcp_fill_buf(ha.net, cli, &rdata, &rlen));
    EXPECT_SZ(t, rlen, sizeof payload);
    EXPECT(t, memcmp(rdata, payload, sizeof payload) == 0);
    EXPECT_OK(t, fnet_tcp_consume(ha.net, cli, rlen));
    EXPECT_ERR(t, fnet_tcp_fill_buf(ha.net, cli, &rdata, &rlen), FNET_ERR_RESET);
    EXPECT_OK(t, fnet_tcp_close(ha.net, &cli));

    /* 3. FNET_ERR_TIMED_OUT: short user timeout on blackholed link. */
    fnet_tcp_options_t short_to = {
        .timeout_us = 200000, /* 200 ms */
        .keep_alive_us = -1,
        .ack_delay_us = -1,
        .nagle = 0,
        .hop_limit = 0,
        .tos = 0,
        .congestion = FNET_RENO,
        .timestamps = 0,
    };
    EXPECT_OK(t, fnet_connect(ha.net, &srv_ep, NULL, &short_to, &cli));
    poll_pair(t, &ha, &hb, &now_us, 8, 5000);
    EXPECT_OK(t, fnet_accept(hb.net, lst, &srv));

    /* Drop all packets from client, queue data, advance clock past 200 ms. */
    wa.drop_tx = 1;
    uint8_t *room = NULL;
    size_t room_len = 0;
    EXPECT_OK(t, fnet_tcp_reserve(ha.net, cli, &room, &room_len));
    memcpy(room, "drop", 4);
    EXPECT_OK(t, fnet_tcp_commit(ha.net, cli, 4));
    for (int i = 0; i < 20; i++) {
        EXPECT_OK(t, fnet_poll(ha.net, &ha.dev, now_us, NULL));
        now_us += 50000;
    }
    EXPECT_ERR(t, fnet_tcp_fill_buf(ha.net, cli, &rdata, &rlen), FNET_ERR_TIMED_OUT);
    wa.drop_tx = 0;

    EXPECT_OK(t, fnet_tcp_close(ha.net, &cli));
    EXPECT_OK(t, fnet_tcp_abort(hb.net, &srv));
    EXPECT_OK(t, fnet_listener_close(hb.net, &lst));
    host_destroy(t, &ha);
    host_destroy(t, &hb);
}

static void test_listener_row_exhaustion(struct test_ctx *t) {
    struct ring a_to_b = {0}, b_to_a = {0};
    struct wire wa = {.rx = &b_to_a, .tx = &a_to_b};
    struct wire wb = {.rx = &a_to_b, .tx = &b_to_a};
    fnet_limits_t lim_a = {.tcp_sockets = 2, .tcp_rx_bytes = 256, .tcp_tx_bytes = 256};
    /* Server has only 1 TCP row: accepting a connection pauses listening until freed. */
    fnet_limits_t lim_b = {.tcp_sockets = 1, .tcp_rx_bytes = 256, .tcp_tx_bytes = 256};
    fnet_cidr_t ca = make_cidr(ip4(10, 60, 0, 1), 24);
    fnet_cidr_t cb = make_cidr(ip4(10, 60, 0, 2), 24);
    int64_t now_us = 1000000;

    struct host ha, hb;
    if (!host_create(t, &ha, &wa, 96, FNET_MEDIUM_IP, 1500, &lim_a, &ca, 1, now_us) ||
        !host_create(t, &hb, &wb, 97, FNET_MEDIUM_IP, 1500, &lim_b, &cb, 1, now_us)) {
        return;
    }

    fnet_endpoint_t srv_ep = ep(ip4(10, 60, 0, 2), 8282);
    fnet_tcp_listener_t lst = {0};
    EXPECT_OK(t, fnet_listen(hb.net, &srv_ep, NULL, &lst));
    uint8_t listening = 0;
    EXPECT_OK(t, fnet_is_listening(hb.net, lst, &listening));
    EXPECT_U8(t, listening, 1);

    fnet_tcp_stream_t cli = {0}, srv = {0};
    EXPECT_OK(t, fnet_connect(ha.net, &srv_ep, NULL, NULL, &cli));
    poll_pair(t, &ha, &hb, &now_us, 8, 5000);
    EXPECT_OK(t, fnet_accept(hb.net, lst, &srv));

    /* All 1 server rows occupied -> listener waits for a free row. */
    EXPECT_OK(t, fnet_is_listening(hb.net, lst, &listening));
    EXPECT_U8(t, listening, 0);

    /* Abort connection, poll, and call accept (WOULD_BLOCK) -> listener reclaims row. */
    EXPECT_OK(t, fnet_tcp_abort(hb.net, &srv));
    poll_pair(t, &ha, &hb, &now_us, 4, 5000);
    EXPECT_ERR(t, fnet_accept(hb.net, lst, &srv), FNET_ERR_WOULD_BLOCK);
    EXPECT_OK(t, fnet_is_listening(hb.net, lst, &listening));
    EXPECT_U8(t, listening, 1);

    EXPECT_OK(t, fnet_tcp_close(ha.net, &cli));
    EXPECT_OK(t, fnet_listener_close(hb.net, &lst));
    host_destroy(t, &ha);
    host_destroy(t, &hb);
}

int main(void) {
    struct test_ctx ctx = {0, 0};
    run_tcp_flow(&ctx, 0, FNET_MEDIUM_IP);
    run_tcp_flow(&ctx, 1, FNET_MEDIUM_IP);
    run_tcp_flow(&ctx, 0, FNET_MEDIUM_ETHERNET);
    run_tcp_flow(&ctx, 1, FNET_MEDIUM_ETHERNET);
    run_tcp_end_conditions(&ctx, 0);
    run_tcp_end_conditions(&ctx, 1);
    test_listener_row_exhaustion(&ctx);
    printf("test_tcp_inplace: %u passed, %u failed\n", ctx.passed, ctx.failed);
    return ctx.failed == 0 ? 0 : 1;
}
