/*
 * An echo server, as an lwIP raw-API program writes it, ported to
 * fictionet.h. lwIP's callbacks become the work after each poll:
 *
 *   on_accept (tcp_accept callback)     -> fnet_accept after fnet_poll
 *   on_recv   (tcp_recv + tcp_recved)   -> fnet_tcp_peek_slice, then
 *                                          fnet_tcp_consume what was sent
 *   tcp_write + tcp_output              -> fnet_tcp_send; the next poll sends
 *   p == NULL in on_recv (peer closed)  -> FNET_ERR_FINISHED
 *   tcp_close                           -> fnet_tcp_close
 *
 * A client on the same network, over a loopback device, sends one line,
 * reads the echo and closes. The client writes its line in place, with
 * fnet_tcp_reserve and fnet_tcp_commit.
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

#define MAX_CONNS 2

/* on_recv, for one connection: echoes what fits and takes only that. Closes
 * the connection once the client has, and then gives FNET_ERR_FINISHED. */
static fnet_err_t serve(fnet_net_t *net, fnet_tcp_stream_t *conn) {
    uint8_t line[256];
    size_t n = 0, sent = 0;
    fnet_err_t e = fnet_tcp_peek_slice(net, *conn, line, sizeof line, &n);
    if (e == FNET_ERR_FINISHED) { /* p == NULL: the client closed */
        fnet_err_t closed = fnet_tcp_close(net, conn); /* tcp_close */
        return closed == FNET_OK ? FNET_ERR_FINISHED : closed;
    }
    if (e == FNET_OK) {
        e = fnet_tcp_send(net, *conn, line, n, &sent); /* tcp_write, tcp_output */
    }
    if (e == FNET_OK) {
        e = fnet_tcp_consume(net, *conn, sent); /* tcp_recved */
    }
    return e; /* FNET_ERR_WOULD_BLOCK: nothing came, or no room */
}

int main(void) {
    struct ring ring = {0};
    /* The network's memory, sized once. fnet_layout says how much. */
    uint8_t memory[1 << 20];
    struct wire wire = {.rx = &ring, .tx = &ring};
    fnet_device_t device = wire_device(&wire);

    /* The listener and both ends of each connection, including one waiting. */
    fnet_tcp_buffers_t buffers = {.receive_bytes = 4096, .send_bytes = 4096};
    fnet_tcp_group_t sockets = {.count = MAX_CONNS + 2 * (MAX_CONNS + 1), .buffers = buffers};
    fnet_limits_t limits = {.tcp = &sockets, .tcp_len = 1};
    size_t size;
    CHECK(fnet_layout(&limits, &size));
    if (size > sizeof memory) {
        fprintf(stderr, "the network needs %zu octets\n", size);
        return 1;
    }
    fnet_config_t config = example_config(1);
    fnet_net_t *net;
    CHECK(fnet_new(memory, size, &config, &limits, &device, 0, &net));
    fnet_cidr_t address = {.addr = ipv4(10, 0, 0, 1), .prefix_len = 24};
    CHECK(fnet_set_addresses(net, &address, 1));

    /* tcp_new, tcp_bind, tcp_listen_with_backlog: port 7 on every address. */
    fnet_endpoint_t local = {.port = 7};
    fnet_tcp_listener_t listener;
    CHECK(fnet_listen(net, &local, MAX_CONNS, &buffers, NULL, &listener));
    fnet_tcp_stream_t conns[MAX_CONNS];
    int nconns = 0;

    fnet_endpoint_t server = {.addr = ipv4(10, 0, 0, 1), .port = 7};
    /* First fill the server. The next client must wait for a place. */
    fnet_tcp_stream_t idle[MAX_CONNS];
    for (int i = 0; i < MAX_CONNS; i++) {
        CHECK(fnet_connect(net, &server, NULL, &buffers, NULL, &idle[i]));
    }

    fnet_tcp_stream_t client;
    int started = 0, sent = 0, closed = 0;
    char echoed[64] = {0};
    size_t got = 0;

    for (int64_t ms = 0; ms < 300; ms++) {
        /* ethernetif_input and sys_check_timeouts. */
        CHECK(fnet_poll(net, &device, ms * 1000, NULL));

        /* on_accept. Leave a waiting connection on the listener until there is room. */
        fnet_err_t e;
        if (nconns < MAX_CONNS) {
            e = fnet_accept(net, listener, &conns[nconns]);
            if (e == FNET_OK) {
                nconns++;
            } else if (e != FNET_ERR_WOULD_BLOCK) {
                CHECK(e);
            }
        }

        /* on_recv, for each connection. */
        for (int i = 0; i < nconns;) {
            e = serve(net, &conns[i]);
            if (e == FNET_ERR_FINISHED) {
                conns[i] = conns[--nconns];
                continue;
            }
            if (e != FNET_ERR_WOULD_BLOCK) {
                CHECK(e);
            }
            i++;
        }

        /* The client: one line, written in place, then read the echo. */
        if (!started) {
            if (nconns == MAX_CONNS) {
                CHECK(fnet_connect(net, &server, NULL, &buffers, NULL, &client));
                started = 1;
            }
            continue;
        }
        fnet_tcp_status_t st;
        CHECK(fnet_tcp_status(net, client, &st));
        if (!sent && st.may_send) {
            uint8_t *room;
            size_t len;
            CHECK(fnet_tcp_reserve(net, client, &room, &len));
            if (len >= 6) {
                memcpy(room, "hello\n", 6);
                CHECK(fnet_tcp_commit(net, client, 6));
                sent = 1;
                /* A reset frees a place for this client's echo. */
                CHECK(fnet_tcp_abort(net, &idle[0]));
            } else {
                CHECK(fnet_cancel(net));
            }
        }
        if (sent && got < sizeof echoed - 1) {
            size_t n = 0;
            e = fnet_tcp_recv(net, client, (uint8_t *)echoed + got, sizeof echoed - 1 - got, &n);
            if (e != FNET_ERR_FINISHED && e != FNET_ERR_WOULD_BLOCK) {
                CHECK(e);
            }
            got += n;
        }
        if (!closed && strcmp(echoed, "hello\n") == 0) {
            CHECK(fnet_tcp_shutdown(net, client));
            for (int i = 1; i < MAX_CONNS; i++) {
                CHECK(fnet_tcp_close(net, &idle[i]));
            }
            closed = 1;
        }
        if (closed && nconns == 0) {
            break;
        }
    }

    if (strcmp(echoed, "hello\n") != 0 || nconns != 0) {
        fprintf(stderr, "echoed \"%s\", %d connections open\n", echoed, nconns);
        return 1;
    }
    CHECK(fnet_tcp_close(net, &client));
    CHECK(fnet_listener_close(net, &listener));
    /* A second close of the same handle is refused: close cleared it. */
    if (fnet_tcp_close(net, &client) != FNET_ERR_INVALID_HANDLE) {
        fprintf(stderr, "a second close was not refused\n");
        return 1;
    }
    CHECK(fnet_destroy(&net));
    printf("echoed: %s", echoed);
    return 0;
}
