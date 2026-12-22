/*
 * Exhaustive C tests for:
 *  1. NULL pointer parameters on every pointer argument of all 37 non-copying calls.
 *  2. Wrong handles (zero, zero serial, out-of-range index, wrong serial, stale
 *     before/after slot reuse, cross-kind same-table, and cross-family) on all
 *     22 handle-taking non-copying calls.
 */
#include "harness.h"

static void test_null_pointers(struct test_ctx *t) {
    struct ring r = {0};
    struct wire w = {.rx = &r, .tx = &r};
    fnet_limits_t lim = {
        .tcp_sockets = 4,
        .tcp_rx_bytes = 256,
        .tcp_tx_bytes = 256,
        .udp_sockets = 4,
        .udp_packets = 4,
        .udp_payload_bytes = 2048,
    };
    fnet_config_t cfg = make_config(101, 1, 0);
    fnet_device_t dev = wire_device(&w, FNET_MEDIUM_IP, 1500);
    size_t sz = 0;

    /* 1. fnet_layout */
    EXPECT_ERR(t, fnet_layout(NULL, &sz), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_layout(&lim, NULL), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_layout(NULL, NULL), FNET_ERR_NULL);
    EXPECT_OK(t, fnet_layout(&lim, &sz));

    uint8_t *mem = (uint8_t *)malloc(sz + 16);
    EXPECT(t, mem != NULL);

    /* 2. fnet_new: every pointer arg NULL, plus each device callback NULL. */
    fnet_net_t *net = NULL;
    EXPECT_ERR(t, fnet_new(NULL, sz, &cfg, &lim, &dev, 0, &net), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_new(mem, sz, NULL, &lim, &dev, 0, &net), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_new(mem, sz, &cfg, NULL, &dev, 0, &net), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_new(mem, sz, &cfg, &lim, NULL, 0, &net), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_new(mem, sz, &cfg, &lim, &dev, 0, NULL), FNET_ERR_NULL);

    for (int cb = 0; cb < 4; cb++) {
        fnet_device_t bad = dev;
        if (cb == 0) bad.receive = NULL;
        if (cb == 1) bad.release = NULL;
        if (cb == 2) bad.transmit = NULL;
        if (cb == 3) bad.send = NULL;
        EXPECT_ERR(t, fnet_new(mem, sz, &cfg, &lim, &bad, 0, &net), FNET_ERR_ARGUMENT);
    }

    EXPECT_OK(t, fnet_new(mem, sz, &cfg, &lim, &dev, 0, &net));
    fnet_cidr_t cidr = make_cidr(ip4(10, 70, 0, 1), 24);
    EXPECT_OK(t, fnet_set_addresses(net, &cidr, 1));

    /* Set up live listener, stream, udp, and bootstrap handles for valid non-NULL peers. */
    fnet_endpoint_t lst_ep = ep(ip4(10, 70, 0, 1), 9001);
    fnet_tcp_listener_t lst = {0};
    EXPECT_OK(t, fnet_listen(net, &lst_ep, NULL, &lst));

    fnet_tcp_stream_t cli = {0};
    EXPECT_OK(t, fnet_connect(net, &lst_ep, NULL, NULL, &cli));
    for (int i = 0; i < 6; i++) {
        EXPECT_OK(t, fnet_poll(net, &dev, (int64_t)i * 1000, NULL));
    }
    fnet_tcp_stream_t srv = {0};
    EXPECT_OK(t, fnet_accept(net, lst, &srv));

    fnet_endpoint_t udp_ep = ep(ip_none(), 9002);
    fnet_udp_t udp = {0};
    EXPECT_OK(t, fnet_bind_udp(net, &udp_ep, &udp));

    fnet_endpoint_t boot_ep = ep(ip_none(), 9003);
    fnet_udp_t boot_seed = {0};
    fnet_bootstrap_t boot = {0};
    EXPECT_OK(t, fnet_bind_udp(net, &boot_ep, &boot_seed));
    EXPECT_OK(t, fnet_start_bootstrap(net, &boot_seed, &boot));

    /* Scratch outputs. */
    uint8_t u8_out = 0;
    int64_t delay_out = 0;
    fnet_ip_t gw = ip4(10, 70, 0, 254);
    fnet_ip_t mcast = ip4(224, 0, 1, 70);
    fnet_tcp_status_t tcp_st;
    fnet_tcp_options_t tcp_opt;
    EXPECT_OK(t, fnet_tcp_options(net, cli, &tcp_opt));
    fnet_udp_status_t udp_st;
    uint8_t *room_out = NULL;
    const uint8_t *data_out = NULL;
    size_t len_out = 0;
    fnet_endpoint_t ep_out;
    fnet_tcp_listener_t lst_out = {0};
    fnet_tcp_stream_t st_out = {0};
    fnet_udp_t udp_out = {0};
    fnet_bootstrap_t boot_out = {0};
    fnet_net_t *null_net = NULL;

    /* 3. fnet_destroy */
    EXPECT_ERR(t, fnet_destroy(NULL), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_destroy(&null_net), FNET_ERR_NULL);

    /* 4. fnet_poll (changed may be NULL; each device callback NULL -> FNET_ERR_ARGUMENT) */
    EXPECT_ERR(t, fnet_poll(NULL, &dev, 0, &u8_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_poll(net, NULL, 0, &u8_out), FNET_ERR_NULL);
    EXPECT_OK(t, fnet_poll(net, &dev, 10000, NULL));
    for (int cb = 0; cb < 4; cb++) {
        fnet_device_t bad = dev;
        if (cb == 0) bad.receive = NULL;
        if (cb == 1) bad.release = NULL;
        if (cb == 2) bad.transmit = NULL;
        if (cb == 3) bad.send = NULL;
        EXPECT_ERR(t, fnet_poll(net, &bad, 10000, &u8_out), FNET_ERR_ARGUMENT);
    }

    /* 5. fnet_poll_delay */
    EXPECT_ERR(t, fnet_poll_delay(NULL, 0, &delay_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_poll_delay(net, 0, NULL), FNET_ERR_NULL);

    /* 6. fnet_set_addresses */
    EXPECT_ERR(t, fnet_set_addresses(NULL, &cidr, 1), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_set_addresses(NULL, NULL, 0), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_set_addresses(net, NULL, 1), FNET_ERR_NULL);

    /* 7-8. fnet_set_default_route, fnet_remove_default_route */
    EXPECT_ERR(t, fnet_set_default_route(NULL, &gw), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_set_default_route(net, NULL), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_remove_default_route(NULL, FNET_IPV4), FNET_ERR_NULL);

    /* 9-10. fnet_join_multicast, fnet_leave_multicast (out flag optional) */
    EXPECT_ERR(t, fnet_join_multicast(NULL, &mcast, &u8_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_join_multicast(net, NULL, &u8_out), FNET_ERR_NULL);
    EXPECT_OK(t, fnet_join_multicast(net, &mcast, NULL));
    EXPECT_ERR(t, fnet_leave_multicast(NULL, &mcast, &u8_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_leave_multicast(net, NULL, &u8_out), FNET_ERR_NULL);
    EXPECT_OK(t, fnet_leave_multicast(net, &mcast, NULL));

    /* 11-14. TCP listener calls */
    EXPECT_ERR(t, fnet_listen(NULL, &lst_ep, NULL, &lst_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_listen(net, NULL, NULL, &lst_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_listen(net, &lst_ep, NULL, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_accept(NULL, lst, &st_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_accept(net, lst, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_is_listening(NULL, lst, &u8_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_is_listening(net, lst, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_listener_close(NULL, &lst), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_listener_close(net, NULL), FNET_ERR_NULL);

    /* 15-21. TCP stream lifecycle/status/options */
    EXPECT_ERR(t, fnet_connect(NULL, &lst_ep, NULL, NULL, &st_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_connect(net, NULL, NULL, NULL, &st_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_connect(net, &lst_ep, NULL, NULL, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_status(NULL, cli, &tcp_st), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_status(net, cli, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_options(NULL, cli, &tcp_opt), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_options(net, cli, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_set_options(NULL, cli, &tcp_opt), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_set_options(net, cli, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_shutdown(NULL, cli), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_close(NULL, &cli), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_close(net, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_abort(NULL, &cli), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_abort(net, NULL), FNET_ERR_NULL);

    /* 22-26. TCP in-place buffers + fnet_cancel */
    EXPECT_ERR(t, fnet_tcp_reserve(NULL, cli, &room_out, &len_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_reserve(net, cli, NULL, &len_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_reserve(net, cli, &room_out, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_commit(NULL, cli, 0), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_fill_buf(NULL, cli, &data_out, &len_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_fill_buf(net, cli, NULL, &len_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_tcp_fill_buf(net, cli, &data_out, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_tcp_consume(NULL, cli, 0), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_cancel(NULL), FNET_ERR_NULL);

    /* 27-33. UDP calls */
    EXPECT_ERR(t, fnet_bind_udp(NULL, &udp_ep, &udp_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_bind_udp(net, NULL, &udp_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_bind_udp(net, &udp_ep, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_udp_status(NULL, udp, &udp_st), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_udp_status(net, udp, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_udp_close(NULL, &udp), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_udp_close(net, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_udp_reserve(NULL, udp, 4, &lst_ep, &room_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_udp_reserve(net, udp, 4, NULL, &room_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_udp_reserve(net, udp, 4, &lst_ep, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_udp_commit(NULL, udp), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_udp_fill_buf(NULL, udp, &data_out, &len_out, &ep_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_udp_fill_buf(net, udp, NULL, &len_out, &ep_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_udp_fill_buf(net, udp, &data_out, NULL, &ep_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_udp_fill_buf(net, udp, &data_out, &len_out, NULL), FNET_ERR_WOULD_BLOCK);

    EXPECT_ERR(t, fnet_udp_consume(NULL, udp), FNET_ERR_NULL);

    /* 34-36. Bootstrap lifecycle calls */
    EXPECT_ERR(t, fnet_start_bootstrap(NULL, &udp, &boot_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_start_bootstrap(net, NULL, &boot_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_start_bootstrap(net, &udp, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_end_bootstrap(NULL, &boot, &udp_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_end_bootstrap(net, NULL, &udp_out), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_end_bootstrap(net, &boot, NULL), FNET_ERR_NULL);

    EXPECT_ERR(t, fnet_bootstrap_close(NULL, &boot), FNET_ERR_NULL);
    EXPECT_ERR(t, fnet_bootstrap_close(net, NULL), FNET_ERR_NULL);

    /* Clean teardown confirms no NULL call corrupted live handles. */
    EXPECT_OK(t, fnet_bootstrap_close(net, &boot));
    EXPECT_OK(t, fnet_udp_close(net, &udp));
    EXPECT_OK(t, fnet_tcp_abort(net, &cli));
    EXPECT_OK(t, fnet_tcp_abort(net, &srv));
    EXPECT_OK(t, fnet_listener_close(net, &lst));
    EXPECT_OK(t, fnet_destroy(&net));
    free(mem);
}

static void test_wrong_handles_all_22_calls(struct test_ctx *t) {
    struct ring r = {0};
    struct wire w = {.rx = &r, .tx = &r};
    fnet_limits_t lim = {
        .tcp_sockets = 6,
        .tcp_rx_bytes = 256,
        .tcp_tx_bytes = 256,
        .udp_sockets = 4,
        .udp_packets = 4,
        .udp_payload_bytes = 2048,
    };
    fnet_cidr_t cidr = make_cidr(ip4(10, 80, 0, 1), 24);
    struct host h;
    if (!host_create(t, &h, &w, 111, FNET_MEDIUM_IP, 1500, &lim, &cidr, 1, 0)) {
        return;
    }

    /* Create and close one handle of each kind to obtain stale handles, then reuse slots. */
    fnet_endpoint_t ep_tmp_l = ep(ip4(10, 80, 0, 1), 7100);
    fnet_tcp_listener_t tmp_lst = {0};
    EXPECT_OK(t, fnet_listen(h.net, &ep_tmp_l, NULL, &tmp_lst));
    fnet_tcp_listener_t stale_lst = tmp_lst;
    EXPECT_OK(t, fnet_listener_close(h.net, &tmp_lst));

    fnet_endpoint_t ep_tmp_u = ep(ip_none(), 7101);
    fnet_udp_t tmp_udp = {0};
    EXPECT_OK(t, fnet_bind_udp(h.net, &ep_tmp_u, &tmp_udp));
    fnet_udp_t stale_udp = tmp_udp;
    EXPECT_OK(t, fnet_udp_close(h.net, &tmp_udp));

    fnet_udp_t tmp_u2 = {0};
    fnet_bootstrap_t tmp_boot = {0};
    EXPECT_OK(t, fnet_bind_udp(h.net, &ep_tmp_u, &tmp_u2));
    EXPECT_OK(t, fnet_start_bootstrap(h.net, &tmp_u2, &tmp_boot));
    fnet_bootstrap_t stale_boot = tmp_boot;
    EXPECT_OK(t, fnet_bootstrap_close(h.net, &tmp_boot));

    /* Now create live handles (reusing freed slots with fresh serials!). */
    fnet_endpoint_t srv_ep = ep(ip4(10, 80, 0, 1), 7200);
    fnet_tcp_listener_t live_lst = {0};
    EXPECT_OK(t, fnet_listen(h.net, &srv_ep, NULL, &live_lst));

    fnet_tcp_stream_t live_cli = {0}, live_srv = {0}, tmp_cli = {0};
    EXPECT_OK(t, fnet_connect(h.net, &srv_ep, NULL, NULL, &tmp_cli));
    fnet_tcp_stream_t stale_stream = tmp_cli;
    EXPECT_OK(t, fnet_tcp_abort(h.net, &tmp_cli));

    EXPECT_OK(t, fnet_connect(h.net, &srv_ep, NULL, NULL, &live_cli));
    for (int i = 0; i < 8; i++) {
        EXPECT_OK(t, fnet_poll(h.net, &h.dev, (int64_t)i * 1000, NULL));
    }
    EXPECT_OK(t, fnet_accept(h.net, live_lst, &live_srv));

    fnet_endpoint_t udp_ep = ep(ip_none(), 7201);
    fnet_udp_t live_udp = {0};
    EXPECT_OK(t, fnet_bind_udp(h.net, &udp_ep, &live_udp));

    fnet_endpoint_t boot_ep = ep(ip_none(), 7202);
    fnet_udp_t boot_src = {0};
    fnet_bootstrap_t live_boot = {0};
    EXPECT_OK(t, fnet_bind_udp(h.net, &boot_ep, &boot_src));
    EXPECT_OK(t, fnet_start_bootstrap(h.net, &boot_src, &live_boot));

    /* Build wrong-handle tables covering all 7 wrong-handle categories. */
    const fnet_tcp_listener_t bad_listeners[] = {
        {0, 0},                                      /* cleared / zero */
        {live_lst.index, 0},                         /* zero serial */
        {999999u, live_lst.serial},                  /* out of range */
        {UINT32_MAX, 1ULL},                          /* max index */
        {live_lst.index, live_lst.serial + 1},       /* wrong serial */
        {live_lst.index, UINT64_MAX},                /* max serial */
        stale_lst,                                   /* stale closed (slot reused) */
        {live_cli.index, live_cli.serial},           /* cross-kind: TCP stream as listener */
        {live_udp.index, live_udp.serial},           /* cross-family: UDP as listener */
        {live_boot.index, live_boot.serial},         /* cross-family: bootstrap as listener */
    };

    const fnet_tcp_stream_t bad_streams[] = {
        {0, 0},                                      /* cleared / zero */
        {live_cli.index, 0},                         /* zero serial */
        {999999u, live_cli.serial},                  /* out of range */
        {UINT32_MAX, 1ULL},                          /* max index */
        {live_cli.index, live_cli.serial + 1},       /* wrong serial */
        {live_cli.index, UINT64_MAX},                /* max serial */
        stale_stream,                                /* stale aborted (slot reused) */
        {live_lst.index, live_lst.serial},           /* cross-kind: listener as stream */
        {live_udp.index, live_udp.serial},           /* cross-family: UDP as stream */
        {live_boot.index, live_boot.serial},         /* cross-family: bootstrap as stream */
    };

    const fnet_udp_t bad_udps[] = {
        {0, 0},                                      /* cleared / zero */
        {live_udp.index, 0},                         /* zero serial */
        {999999u, live_udp.serial},                  /* out of range */
        {UINT32_MAX, 1ULL},                          /* max index */
        {live_udp.index, live_udp.serial + 1},       /* wrong serial */
        {live_udp.index, UINT64_MAX},                /* max serial */
        stale_udp,                                   /* stale closed (slot reused) */
        {live_boot.index, live_boot.serial},         /* cross-kind: bootstrap as UDP */
        {live_lst.index, live_lst.serial},           /* cross-family: listener as UDP */
        {live_cli.index, live_cli.serial},           /* cross-family: stream as UDP */
    };

    const fnet_bootstrap_t bad_boots[] = {
        {0, 0},                                      /* cleared / zero */
        {live_boot.index, 0},                        /* zero serial */
        {999999u, live_boot.serial},                 /* out of range */
        {UINT32_MAX, 1ULL},                          /* max index */
        {live_boot.index, live_boot.serial + 1},     /* wrong serial */
        {live_boot.index, UINT64_MAX},               /* max serial */
        stale_boot,                                  /* stale closed (slot reused) */
        {live_udp.index, live_udp.serial},           /* cross-kind: UDP as bootstrap */
        {live_lst.index, live_lst.serial},           /* cross-family: listener as bootstrap */
        {live_cli.index, live_cli.serial},           /* cross-family: stream as bootstrap */
    };

    fnet_tcp_options_t valid_opts;
    EXPECT_OK(t, fnet_tcp_options(h.net, live_cli, &valid_opts));

    /* 1. All 3 listener calls with every wrong listener handle. */
    for (size_t i = 0; i < sizeof bad_listeners / sizeof bad_listeners[0]; i++) {
        fnet_tcp_listener_t bl = bad_listeners[i];
        fnet_tcp_stream_t out_s = {0};
        uint8_t listening = 9;
        EXPECT_ERR(t, fnet_accept(h.net, bl, &out_s), FNET_ERR_INVALID_HANDLE);
        EXPECT_ERR(t, fnet_is_listening(h.net, bl, &listening), FNET_ERR_INVALID_HANDLE);
        fnet_tcp_listener_t bl_copy = bl;
        EXPECT_ERR(t, fnet_listener_close(h.net, &bl_copy), FNET_ERR_INVALID_HANDLE);
        /* Refused close must leave caller handle unchanged. */
        EXPECT(t, bl_copy.index == bl.index && bl_copy.serial == bl.serial);
    }

    /* 2. All 10 TCP stream calls with every wrong stream handle. */
    for (size_t i = 0; i < sizeof bad_streams / sizeof bad_streams[0]; i++) {
        fnet_tcp_stream_t bs = bad_streams[i];
        fnet_tcp_status_t st;
        fnet_tcp_options_t opt;
        uint8_t *room = NULL;
        const uint8_t *data = NULL;
        size_t len = 0;

        EXPECT_ERR(t, fnet_tcp_status(h.net, bs, &st), FNET_ERR_INVALID_HANDLE);
        EXPECT_ERR(t, fnet_tcp_options(h.net, bs, &opt), FNET_ERR_INVALID_HANDLE);
        EXPECT_ERR(t, fnet_tcp_set_options(h.net, bs, &valid_opts), FNET_ERR_INVALID_HANDLE);
        EXPECT_ERR(t, fnet_tcp_shutdown(h.net, bs), FNET_ERR_INVALID_HANDLE);

        fnet_tcp_stream_t bs_copy = bs;
        EXPECT_ERR(t, fnet_tcp_close(h.net, &bs_copy), FNET_ERR_INVALID_HANDLE);
        EXPECT(t, bs_copy.index == bs.index && bs_copy.serial == bs.serial);

        bs_copy = bs;
        EXPECT_ERR(t, fnet_tcp_abort(h.net, &bs_copy), FNET_ERR_INVALID_HANDLE);
        EXPECT(t, bs_copy.index == bs.index && bs_copy.serial == bs.serial);

        EXPECT_ERR(t, fnet_tcp_reserve(h.net, bs, &room, &len), FNET_ERR_INVALID_HANDLE);
        /*
         * Note: fnet_tcp_commit checks room-out state before handle validation,
         * so with no room out it returns FNET_ERR_INVALID_COUNT rather than
         * FNET_ERR_INVALID_HANDLE.
         */
        EXPECT_ERR(t, fnet_tcp_commit(h.net, bs, 0), FNET_ERR_INVALID_COUNT);
        EXPECT_ERR(t, fnet_tcp_fill_buf(h.net, bs, &data, &len), FNET_ERR_INVALID_HANDLE);
        EXPECT_ERR(t, fnet_tcp_consume(h.net, bs, 0), FNET_ERR_INVALID_HANDLE);
    }

    /* Also check fnet_tcp_commit with wrong handles while live_cli holds a reserved room. */
    {
        uint8_t *room = NULL;
        size_t len = 0;
        EXPECT_OK(t, fnet_tcp_reserve(h.net, live_cli, &room, &len));
        EXPECT_ERR(t, fnet_tcp_commit(h.net, live_srv, 0), FNET_ERR_BUSY);
        EXPECT_ERR(t, fnet_tcp_commit(h.net, bad_streams[0], 0), FNET_ERR_BUSY);
        EXPECT_ERR(t, fnet_tcp_commit(h.net, bad_streams[7], 0), FNET_ERR_BUSY);
        EXPECT_OK(t, fnet_cancel(h.net));
    }

    /* 3. All 7 UDP calls with every wrong UDP handle. */
    fnet_endpoint_t dst = ep(ip4(10, 80, 0, 1), 7201);
    for (size_t i = 0; i < sizeof bad_udps / sizeof bad_udps[0]; i++) {
        fnet_udp_t bu = bad_udps[i];
        fnet_udp_status_t st;
        uint8_t *room = NULL;
        const uint8_t *data = NULL;
        size_t len = 0;
        fnet_endpoint_t from;
        fnet_bootstrap_t boot_out = {0};

        EXPECT_ERR(t, fnet_udp_status(h.net, bu, &st), FNET_ERR_INVALID_HANDLE);

        fnet_udp_t bu_copy = bu;
        EXPECT_ERR(t, fnet_udp_close(h.net, &bu_copy), FNET_ERR_INVALID_HANDLE);
        EXPECT(t, bu_copy.index == bu.index && bu_copy.serial == bu.serial);

        EXPECT_ERR(t, fnet_udp_reserve(h.net, bu, 4, &dst, &room), FNET_ERR_INVALID_HANDLE);
        /*
         * Note: fnet_udp_commit checks room-out state before handle validation,
         * so with no room out it returns FNET_ERR_INVALID_COUNT rather than
         * FNET_ERR_INVALID_HANDLE.
         */
        EXPECT_ERR(t, fnet_udp_commit(h.net, bu), FNET_ERR_INVALID_COUNT);
        EXPECT_ERR(t, fnet_udp_fill_buf(h.net, bu, &data, &len, &from), FNET_ERR_INVALID_HANDLE);
        EXPECT_ERR(t, fnet_udp_consume(h.net, bu), FNET_ERR_INVALID_HANDLE);

        bu_copy = bu;
        EXPECT_ERR(t, fnet_start_bootstrap(h.net, &bu_copy, &boot_out), FNET_ERR_INVALID_HANDLE);
        EXPECT(t, bu_copy.index == bu.index && bu_copy.serial == bu.serial);
    }

    /* Also check fnet_udp_commit with wrong handles while live_udp holds a reserved room. */
    {
        uint8_t *room = NULL;
        EXPECT_OK(t, fnet_udp_reserve(h.net, live_udp, 4, &dst, &room));
        EXPECT_ERR(t, fnet_udp_commit(h.net, bad_udps[0]), FNET_ERR_BUSY);
        EXPECT_ERR(t, fnet_udp_commit(h.net, bad_udps[7]), FNET_ERR_BUSY);
        EXPECT_OK(t, fnet_cancel(h.net));
    }

    /* 4. All 2 bootstrap calls with every wrong bootstrap handle. */
    for (size_t i = 0; i < sizeof bad_boots / sizeof bad_boots[0]; i++) {
        fnet_bootstrap_t bb = bad_boots[i];
        fnet_udp_t udp_out = {0};

        fnet_bootstrap_t bb_copy = bb;
        EXPECT_ERR(t, fnet_end_bootstrap(h.net, &bb_copy, &udp_out), FNET_ERR_INVALID_HANDLE);
        EXPECT(t, bb_copy.index == bb.index && bb_copy.serial == bb.serial);

        bb_copy = bb;
        EXPECT_ERR(t, fnet_bootstrap_close(h.net, &bb_copy), FNET_ERR_INVALID_HANDLE);
        EXPECT(t, bb_copy.index == bb.index && bb_copy.serial == bb.serial);
    }

    /* Verify every live handle is still healthy and untouched after the storm. */
    uint8_t listening = 0;
    fnet_tcp_status_t tcp_st;
    fnet_udp_status_t udp_st;
    EXPECT_OK(t, fnet_is_listening(h.net, live_lst, &listening));
    EXPECT_U8(t, listening, 1);
    EXPECT_OK(t, fnet_tcp_status(h.net, live_cli, &tcp_st));
    EXPECT_U8(t, tcp_st.state, FNET_ESTABLISHED);
    EXPECT_OK(t, fnet_tcp_status(h.net, live_srv, &tcp_st));
    EXPECT_U8(t, tcp_st.state, FNET_ESTABLISHED);
    EXPECT_OK(t, fnet_udp_status(h.net, live_udp, &udp_st));
    EXPECT_U8(t, udp_st.is_open, 1);

    EXPECT_OK(t, fnet_bootstrap_close(h.net, &live_boot));
    EXPECT_OK(t, fnet_udp_close(h.net, &live_udp));
    EXPECT_OK(t, fnet_tcp_abort(h.net, &live_cli));
    EXPECT_OK(t, fnet_tcp_abort(h.net, &live_srv));
    EXPECT_OK(t, fnet_listener_close(h.net, &live_lst));
    host_destroy(t, &h);
}

int main(void) {
    struct test_ctx ctx = {0, 0};
    test_null_pointers(&ctx);
    test_wrong_handles_all_22_calls(&ctx);
    printf("test_handles_and_nulls: %u passed, %u failed\n", ctx.passed, ctx.failed);
    return ctx.failed == 0 ? 0 : 1;
}
