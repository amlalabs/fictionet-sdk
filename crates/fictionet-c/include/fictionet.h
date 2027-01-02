/*
 * fictionet.h: Fictionet's sockets for C, in the shape of lwIP's raw API
 * (NO_SYS=1) and smoltcp.
 *
 * One fnet_net_t holds the interface and every socket. Its memory is the
 * program's: either one block handed in once (fnet_new), with which nothing
 * is ever allocated, or blocks from the program's allocator (fnet_create),
 * asked for when the network is made, when a socket opens and, for a TCP
 * connection with many small packets on their way and for ICMP messages that
 * wait, in fnet_poll. The program owns the clock and the loop: fnet_poll takes
 * the frames the device received and sends the frames owed, and the program
 * reads its sockets after each poll.
 * No callback is stored for a socket: lwIP's tcp_accept, tcp_recv,
 * tcp_sent and tcp_err callbacks become fnet_accept, fnet_tcp_recv and
 * fnet_tcp_status, called after a poll.
 *
 * Every call returns fnet_err_t: FNET_OK (zero) or a negative FNET_ERR_*.
 * Results come back through pointers. A refused call changes nothing
 * unless the call says otherwise below. On success, fnet_tcp_recv,
 * fnet_tcp_peek_slice, fnet_udp_recv_from and fnet_bootstrap_recv_from
 * zero the rest of buf after the copied octets, up to cap. On refusal
 * they leave buf untouched.
 *
 * Rules a program keeps (the library checks what it can):
 *  - every pointer is NULL or valid for its type (and length, where one is
 *    given) for the duration of the call;
 *  - a network's memory is used by nothing else, and not moved, from
 *    fnet_new or fnet_create to fnet_destroy;
 *  - after fnet_destroy, no copy of the network's pointer is used: the
 *    block it is in may have gone back to the allocator;
 *  - calls on one network do not run at the same time (different networks
 *    may be used from different threads);
 *  - a pointer fnet_*_reserve or fnet_*_peek gave is used only until
 *    the call that gives it back.
 *
 * Written by hand from the crate fictionet-c; its tests check every
 * struct's size and field offsets, every constant, and that every
 * function the library exports is declared here.
 */
#ifndef FICTIONET_H
#define FICTIONET_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* A count that makes an array or buffer span more than PTRDIFF_MAX
 * octets gives FNET_ERR_INVALID_COUNT before any octet is accessed. */

/* ---- Errors ---------------------------------------------------------- */

typedef int32_t fnet_err_t;

#define FNET_OK 0
#define FNET_ERR_FULL (-1)              /* no memory for the socket: refused by the allocator, or no free one as large in fnet_limits_t */
#define FNET_ERR_INVALID_HANDLE (-2)    /* closed or cleared */
#define FNET_ERR_INVALID_STATE (-3)     /* the socket's state does not take the call */
#define FNET_ERR_UNADDRESSABLE (-4)     /* address or port unspecified or unreachable */
#define FNET_ERR_WOULD_BLOCK (-5)       /* no data, no room, nothing to accept now */
#define FNET_ERR_FINISHED (-6)          /* the peer closed and every octet was read */
#define FNET_ERR_RESET (-7)             /* the peer reset it, and every octet was read */
#define FNET_ERR_REFUSED (-8)           /* ended before its handshake finished */
#define FNET_ERR_TIMED_OUT (-9)         /* it gave up, and every octet was read */
#define FNET_ERR_INVALID_COUNT (-10)    /* a count past the room or data given */
#define FNET_ERR_TRUNCATED (-11)        /* datagram longer than the buffer; kept */
#define FNET_ERR_TOO_LARGE (-12)        /* datagram longer than can go, now or later */
#define FNET_ERR_INVALID_OPTION (-13)   /* a setting, a size or a backlog out of range */
#define FNET_ERR_PORT_SHARED (-14)      /* bootstrap: another socket holds the port */
#define FNET_ERR_IN_USE (-15)           /* bind: another socket holds the port */
#define FNET_ERR_NOT_LOCAL (-16)        /* bind: an address the interface does not hold */
#define FNET_ERR_NOT_BOUND (-17)        /* bootstrap: the socket is not bound */
#define FNET_ERR_NOT_ANY_IPV4 (-18)     /* bootstrap: bound to an address or a remote */
#define FNET_ERR_NOT_ACQUIRING (-19)    /* bootstrap: not allowed on this network */
#define FNET_ERR_LAYOUT (-20)           /* no memory size for these limits or this capacity */
#define FNET_ERR_DEVICE (-21)           /* the stack refused the device */
#define FNET_ERR_HARDWARE_ADDRESS (-22) /* the hardware address was refused */
#define FNET_ERR_ADDRESS (-23)          /* an address a host may not hold */
#define FNET_ERR_ROUTES (-24)           /* more routes than a network holds */
#define FNET_ERR_PREFIX_TOO_LONG (-25)  /* a prefix longer than its addresses */
#define FNET_ERR_MEMORY (-26)           /* memory shorter than fnet_layout said, or more sockets than a network has */
#define FNET_ERR_NULL (-27)             /* a pointer the call needs is NULL */
#define FNET_ERR_ARGUMENT (-28)         /* unknown enum value, missing callback, or not a live network */
#define FNET_ERR_BUSY (-29)             /* a buffer is out, or the network is polling (a device callback called back) */
#define FNET_ERR_ALLOCATION (-30)       /* the program's allocator refused a request */
#define FNET_ERR_ROUTER (-31)           /* a router at an address that no router can have */

/* The sentence for an error code; static, never NULL. */
const char *fnet_error_message(fnet_err_t code);

/* ---- Addresses ------------------------------------------------------- */

#define FNET_FAMILY_NONE 0 /* no address: "any" to listen or bind, "none" in a status */
#define FNET_IPV4 4        /* the first four octets */
#define FNET_IPV6 6        /* all sixteen octets */

/* An IP address, octets in network order, unused octets zero. */
typedef struct {
    uint8_t family;
    uint8_t bytes[16];
} fnet_ip_t;

/* An address and a port (host order). */
typedef struct {
    fnet_ip_t addr;
    uint16_t port;
} fnet_endpoint_t;

/* An address of the interface and its prefix length. */
typedef struct {
    fnet_ip_t addr;
    uint8_t prefix_len;
} fnet_cidr_t;

/* ---- A network ------------------------------------------------------- */

typedef struct fnet_net fnet_net_t;

/* Secret entropy sources and the hardware address. Draw each source
 * separately from the platform's secure randomness, and new ones for every
 * network and every start. Never store them: a network that starts again with
 * the same ones uses the same numbers again, so others can predict them, and
 * fragments of two different packets can be put together into a wrong one. */
typedef struct {
    uint8_t tcp_sequence_numbers[32];      /* TCP initial sequence numbers (RFC 6528) */
    uint8_t tcp_ports[32];                 /* TCP ephemeral ports (RFC 6056) */
    uint8_t udp_ports[32];                 /* UDP ephemeral ports (RFC 6056) */
    uint8_t neighbor_times[32];            /* neighbor discovery (RFC 4861) */
    uint8_t duplicate_address_nonces[32];  /* duplicate address detection (RFC 7527) */
    uint8_t ipv4_identifications[32];      /* IPv4 and IPv6 Identifications (RFC 6864, RFC 7739) */
    uint8_t cookie_key[32];                /* SYN cookies, read when has_cookie_key */
    uint8_t mac[6];                        /* read when the device's medium is Ethernet */
    uint8_t has_cookie_key;                /* 1: SYN cookies on */
} fnet_config_t;

/* The sizes of a TCP socket's buffers. NULL for the defaults: 65536 and
 * 65536. Each socket also holds up to 256 separate pieces of data that arrived
 * before the data in front of them. C can't set that number. */
typedef struct {
    size_t receive_bytes; /* octets received that wait to be read */
    size_t send_bytes;    /* octets that wait to be sent or acknowledged */
} fnet_tcp_buffers_t;

/* The sizes of each of a UDP socket's two queues, one for each direction.
 * NULL for the defaults: 16 and 65536. The least is 1 datagram and 1452
 * octets. A datagram's IP options take their room among the octets too. */
typedef struct {
    size_t datagrams;
    size_t bytes;
} fnet_udp_buffers_t;

/* What a network made by fnet_create has from the start.
 *
 * tcp_sockets and udp_sockets are places for sockets. More are made when they
 * are needed. A place is not a buffer: the call that opens a socket still asks
 * the allocator for its buffers, and can give FNET_ERR_FULL.
 *
 * The other numbers stay; 0 is the default. tcp_resets is how many clients can
 * be refused between two polls, 4 by default. Those beyond it get no answer and
 * ask again a little later. neighbors, packet_bytes and icmp_messages are
 * explained at fnet_limits_t. The memory for the ICMP messages is about 7,500
 * octets at first. When they do not fit, the network asks the allocator for
 * more, up to what fnet_limits_t needs, and keeps it. A message for which the
 * allocator has no more is not sent. */
typedef struct {
    size_t tcp_sockets;
    size_t udp_sockets;
    size_t tcp_resets;
    size_t neighbors;
    size_t packet_bytes;
    size_t icmp_messages;
} fnet_capacity_t;

/* count sockets, each with buffers of these sizes. */
typedef struct {
    size_t count;
    fnet_tcp_buffers_t buffers;
} fnet_tcp_group_t;
typedef struct {
    size_t count;
    fnet_udp_buffers_t buffers;
} fnet_udp_group_t;

/* The sockets of a network made by fnet_new, in groups of one size each.
 *
 * A socket that is opened takes, of the free ones with at least the sizes the
 * call asks for, the one with the fewest octets, and has the sizes of that
 * one. FNET_ERR_FULL when there is none. A listener takes a TCP socket for each
 * client of its backlog, and every open connection has one.
 *
 * A network keeps handles for twice as many TCP sockets as there are, and for
 * as many UDP sockets as there are: past that, too, a call that opens a socket
 * gives FNET_ERR_FULL.
 *
 * tcp_resets is as in fnet_capacity_t. The network knows `neighbors` IPv4 and
 * as many IPv6 neighbors on its link. The default is the largest of 64, the
 * number of sockets, and the most datagrams a UDP queue holds. Set it when the
 * sockets together talk to more hosts on the link than that. More hosts are
 * still reached, but slowly: a new host takes the place of another, which is
 * looked up again, and a place changes hands at most once a second. The least
 * is 3 (FNET_ERR_LAYOUT for 1 and 2): two IPv6 default routers keep their
 * places, and without one more no other IPv6 host on the link could be
 * reached.
 *
 * packet_bytes is the largest IP packet the network sends, where the device
 * takes as much, without the link header. The default is 1500, the least 68.
 * Set it for a device with jumbo frames, or for a smaller network.
 * icmp_messages is how many ICMP messages, such as answers to pings, the
 * network keeps until they can be sent. The default is 16, or 4 in a build with
 * the feature `small` of fictionet-net; the least is 4. Each takes 1,576 octets
 * with packets of up to 1500, so a small device sets a lower number to save
 * memory. While all places are taken, a ping gets no answer. The network keeps
 * four more places than that, of 1,336 octets at most, to tell the senders of
 * the packets it could not put back together: that can be four at once.
 *
 * The arrays are read in the call only. */
typedef struct {
    const fnet_tcp_group_t *tcp;
    size_t tcp_len;            /* how many groups are at tcp */
    const fnet_udp_group_t *udp;
    size_t udp_len;            /* how many groups are at udp */
    size_t tcp_resets;         /* 0: the default */
    size_t neighbors;          /* 0: the default */
    size_t packet_bytes;       /* 0: the default */
    size_t icmp_messages;      /* 0: the default */
} fnet_limits_t;

#define FNET_MEDIUM_IP 0       /* IP packets, no link header (a TUN device) */
#define FNET_MEDIUM_ETHERNET 1 /* Ethernet frames */

/* The device under a network. The network calls the callbacks only
 * inside fnet_poll and keeps none of them after it returns.
 *  receive:  the oldest received frame and its length in *len, valid
 *            until release; NULL for none (no release follows). A frame
 *            longer than PTRDIFF_MAX octets is released unread.
 *  release:  frees the frame receive gave.
 *  transmit: len octets to fill with a frame, valid until send; NULL when
 *            the device cannot take a frame now. Non-NULL promises the
 *            frame will be sent.
 *  send:     sends the frame transmit gave. */
typedef struct {
    void *user;      /* passed to each callback */
    uint8_t medium;  /* FNET_MEDIUM_* */
    uint8_t loopback; /* 1: the device carries this host's frames back to it */
    size_t mtu;      /* the largest frame, link header included */
    const uint8_t *(*receive)(void *user, uint64_t now_us, size_t *len);
    void (*release)(void *user);
    uint8_t *(*transmit)(void *user, uint64_t now_us, size_t len);
    void (*send)(void *user);
} fnet_device_t;

/* The octets of memory fnet_new needs for *limits, any alignment. */
fnet_err_t fnet_layout(const fnet_limits_t *limits, size_t *size);

/* Where a network made by fnet_create takes its memory from: the program's
 * own functions, all three of them. user is the program's; each function
 * gets it back.
 *
 * alloc gives a block of size octets aligned to align, or NULL to refuse.
 * realloc gives the block with its new size, the octets that fit kept, or
 * NULL to refuse, and then the block stays as it was. free takes a block
 * back. realloc and free get the size and the alignment the block has now.
 * No size and no block is ever 0 or NULL. A size may be no multiple of
 * its alignment, which aligned_alloc asks for: round it up for that one.
 *
 * fnet_create, fnet_listen, fnet_accept, fnet_connect and fnet_bind_udp
 * can request memory. So can fnet_poll when TCP needs a larger table of
 * sent packets. If that request fails, TCP keeps its current table.
 * All these calls can free memory. Closing a socket and fnet_destroy
 * can also free memory. A closed connection gives back its memory in
 * the poll that finishes it.
 *
 * The functions and user stay valid until fnet_destroy. They must not call
 * back into the network. */
typedef struct {
    void *user;
    void *(*alloc)(void *user, size_t size, size_t align);
    void *(*realloc)(void *user, void *block, size_t old_size, size_t new_size, size_t align);
    void (*free)(void *user, void *block, size_t size, size_t align);
} fnet_allocator_t;

/* A network on the size octets at memory, writing it in *net.
 *
 * The call needs up to 70,000 octets of stack in a release build, depending
 * on the compiler's flags: give the thread that makes it as much. */
fnet_err_t fnet_new(void *memory, size_t size, const fnet_config_t *config,
                    const fnet_limits_t *limits, const fnet_device_t *device,
                    uint64_t now_us, fnet_net_t **net);

/* A network on memory from *allocator, writing it in *net. It has places for
 * the sockets of *capacity (NULL: none yet) and makes more when they are
 * needed; a socket takes its buffers when it opens. fnet_poll asks for more
 * only for a TCP connection with many small packets on their way and for ICMP
 * messages that wait when their room is full, and goes on without when it is
 * refused. After an open that is
 * refused every socket is as it was, and a table that grew for it stays grown.
 *
 * FNET_ERR_ALLOCATION when a block of this call is refused, and then the
 * others have gone back. FNET_ERR_ARGUMENT when a function is missing. Needs as
 * much stack as fnet_new.
 *
 * With some allocators, glibc's among them, opening and closing a socket with
 * large buffers can take tens of microseconds more, since their memory comes
 * from the operating system and goes back to it each time. Smaller buffers or
 * another allocator avoid that. */
fnet_err_t fnet_create(const fnet_allocator_t *allocator, const fnet_config_t *config,
                       const fnet_capacity_t *capacity, const fnet_device_t *device,
                       uint64_t now_us, fnet_net_t **net);

/* Sets *net to NULL before freeing any memory. The memory fnet_new was given is the
 * program's again; every block fnet_create took goes back through free.
 * Nothing is sent: close the connections and poll until closed first. */
fnet_err_t fnet_destroy(fnet_net_t **net);

/* Brings the network to now_us (microseconds, any fixed start). *changed,
 * when not NULL, is 1 if a socket may have changed. */
fnet_err_t fnet_poll(fnet_net_t *net, const fnet_device_t *device, uint64_t now_us,
                     uint8_t *changed);

/* How long until the network needs a poll; -1 for no deadline. */
fnet_err_t fnet_poll_delay(fnet_net_t *net, uint64_t now_us, int64_t *delay_us);

/* Replaces the interface's addresses (lwIP's netif_set_addr).
 * More than four addresses of either family gives FNET_ERR_ADDRESS.
 * On refusal the old addresses stay. */
fnet_err_t fnet_set_addresses(fnet_net_t *net, const fnet_cidr_t *cidrs, size_t count);
/* Sets the default route of the router's family (netif_set_gw). On refusal the
 * old routes stay. FNET_ERR_ROUTER: the address is a loopback, a multicast or the
 * IPv6 unspecified one. */
fnet_err_t fnet_set_default_route(fnet_net_t *net, const fnet_ip_t *router);
/* Removes the default route of family FNET_IPV4 or FNET_IPV6. */
fnet_err_t fnet_remove_default_route(fnet_net_t *net, uint8_t family);
/* igmp_joingroup / mld6_joingroup; *joined (may be NULL): 1 if joined now,
 * 0 for no group that can be joined, with 8 of its family joined, or with
 * too many left since the last poll. */
fnet_err_t fnet_join_multicast(fnet_net_t *net, const fnet_ip_t *group, uint8_t *joined);
/* *left (may be NULL): 1 if it had joined. */
fnet_err_t fnet_leave_multicast(fnet_net_t *net, const fnet_ip_t *group, uint8_t *left);

/* ---- Handles ----------------------------------------------------------
 * One type per kind, passed by value. All zero is no socket. A close
 * takes a pointer and clears the handle; a cleared handle and a copy of a
 * closed one give FNET_ERR_INVALID_HANDLE and never reach another socket.
 * A handle is a place in its own network's table: using it on another
 * network is the program's mistake, and nothing checks for it. The fields
 * are the library's. */

typedef struct { uint32_t index; uint64_t serial; } fnet_tcp_listener_t;
typedef struct { uint32_t index; uint64_t serial; } fnet_tcp_stream_t;
typedef struct { uint32_t index; uint64_t serial; } fnet_udp_t;
typedef struct { uint32_t index; uint64_t serial; } fnet_bootstrap_t;

/* ---- TCP ------------------------------------------------------------- */

#define FNET_CLOSED 0
#define FNET_LISTEN 1
#define FNET_SYN_SENT 2
#define FNET_SYN_RECEIVED 3
#define FNET_ESTABLISHED 4
#define FNET_FIN_WAIT_1 5
#define FNET_FIN_WAIT_2 6
#define FNET_CLOSE_WAIT 7
#define FNET_CLOSING 8
#define FNET_LAST_ACK 9
#define FNET_TIME_WAIT 10

#define FNET_RENO 0
#define FNET_CUBIC 1

/* A connection as its user reads it, a copy. Flags are 0 or 1; an absent
 * end has family FNET_FAMILY_NONE. */
typedef struct {
    uint8_t state;        /* FNET_CLOSED .. FNET_TIME_WAIT */
    uint8_t is_open;      /* neither CLOSED nor TIME-WAIT */
    uint8_t is_listening; /* in LISTEN */
    uint8_t is_active;    /* neither CLOSED, LISTEN nor TIME-WAIT */
    uint8_t may_send;     /* the handshake is done: lwIP's connected callback */
    uint8_t may_recv;     /* may receive, or holds unread octets */
    uint8_t can_send;     /* may send and the send buffer has room */
    uint8_t can_recv;     /* octets are ready */
    size_t recv_capacity;
    size_t send_capacity;
    size_t recv_queue;    /* octets ready to read */
    size_t send_queue;    /* octets not yet acknowledged or not yet sent; 0 in CLOSED, also after a failure */
    fnet_endpoint_t local;
    fnet_endpoint_t remote;
    fnet_endpoint_t listen;
} fnet_tcp_status_t;

/* A TCP socket's settings, read and written whole. A time below zero is
 * none; zero is a time of zero.
 *
 * A zeroed struct is NOT the defaults: its timeout_us of 0 times a
 * connection out. Pass NULL to fnet_listen and fnet_connect for the
 * defaults, or set every field: timeout_us -1, keep_alive_us -1,
 * ack_delay_us 10000, nagle 1, hop_limit 0, tos 0, congestion FNET_RENO,
 * timestamps 0. */
typedef struct {
    int64_t timeout_us;    /* user timeout (RFC 9293 3.9.1.1); a connection
                              whose packets get no answer ends after about
                              three minutes even when this is longer */
    int64_t keep_alive_us; /* keep-alive interval: SOF_KEEPALIVE */
    int64_t ack_delay_us;  /* delayed ACK, clamped to 200 ms */
    uint8_t nagle;         /* 1: Nagle on; 0: tcp_nagle_disable */
    uint8_t hop_limit;     /* 0: the interface's */
    uint8_t tos;
    uint8_t congestion;    /* FNET_RENO or FNET_CUBIC */
    uint8_t timestamps;    /* 1: RFC 7323 timestamps from the next SYN */
} fnet_tcp_options_t;

/* tcp_new + tcp_bind + tcp_listen_with_backlog. local->addr family
 * FNET_FAMILY_NONE: every address. buffers and options may be NULL (the
 * defaults); every connection made to the port has them.
 *
 * backlog is how many clients can wait for fnet_accept, 1 or more. Each has its
 * own socket, and the memory of all of them is taken here: clients that come
 * take none. With no cookie key, a client that comes when so many wait is
 * refused (FNET_ERR_REFUSED at its end). */
fnet_err_t fnet_listen(fnet_net_t *net, const fnet_endpoint_t *local, size_t backlog,
                       const fnet_tcp_buffers_t *buffers, const fnet_tcp_options_t *options,
                       fnet_tcp_listener_t *listener);
/* After a poll: the next connection whose handshake is done, or
 * FNET_ERR_WOULD_BLOCK. The listener takes a new socket in its place, so
 * another client can wait. */
fnet_err_t fnet_accept(fnet_net_t *net, fnet_tcp_listener_t listener, fnet_tcp_stream_t *stream);
/* Whether the listener can take another client now. *listening: 1 if it can or
 * is just taking one, 0 while as many as its backlog wait for fnet_accept, or
 * there is no memory for more (call fnet_accept again once there is). A closed
 * listener gives FNET_ERR_INVALID_HANDLE. */
fnet_err_t fnet_is_listening(fnet_net_t *net, fnet_tcp_listener_t listener, uint8_t *listening);
/* Closes the listener and clears *listener. */
fnet_err_t fnet_listener_close(fnet_net_t *net, fnet_tcp_listener_t *listener);

/* tcp_connect. local may be NULL (an ephemeral port); buffers and options may
 * be NULL (the defaults). Only the SYN is queued; status may_send turns 1 when open.
 * FNET_ERR_UNADDRESSABLE: the remote port is 0, the address is not one of
 * a single host or is a loopback address, the network has no address of its
 * family, or no route leads there. */
fnet_err_t fnet_connect(fnet_net_t *net, const fnet_endpoint_t *remote,
                        const fnet_endpoint_t *local, const fnet_tcp_buffers_t *buffers,
                        const fnet_tcp_options_t *options, fnet_tcp_stream_t *stream);
/* tcp_write + tcp_output: queues what fits, *sent may be short.
 * FNET_ERR_WOULD_BLOCK when the send buffer is full. */
fnet_err_t fnet_tcp_send(fnet_net_t *net, fnet_tcp_stream_t stream, const uint8_t *data,
                         size_t len, size_t *sent);
/* tcp_recv + tcp_recved: copies and takes ready octets.
 * FNET_ERR_WOULD_BLOCK with none ready, also before the handshake is done.
 * What came in order stays readable after the connection ends; once it was
 * read, each call gives the end, the same each time: FNET_ERR_FINISHED (the
 * peer closed), FNET_ERR_RESET, FNET_ERR_REFUSED or FNET_ERR_TIMED_OUT.
 * FNET_ERR_INVALID_STATE when this end closed the connection before the
 * handshake was done. */
fnet_err_t fnet_tcp_recv(fnet_net_t *net, fnet_tcp_stream_t stream, uint8_t *buf, size_t cap,
                         size_t *received);
/* As fnet_tcp_recv, leaving the octets. With room in buf it gives all that are
 * ready, so it is the call for a message that you can only use whole. */
fnet_err_t fnet_tcp_peek_slice(fnet_net_t *net, fnet_tcp_stream_t stream, uint8_t *buf,
                               size_t cap, size_t *received);
fnet_err_t fnet_tcp_status(fnet_net_t *net, fnet_tcp_stream_t stream, fnet_tcp_status_t *status);
fnet_err_t fnet_tcp_options(fnet_net_t *net, fnet_tcp_stream_t stream, fnet_tcp_options_t *options);
fnet_err_t fnet_tcp_set_options(fnet_net_t *net, fnet_tcp_stream_t stream,
                                const fnet_tcp_options_t *options);
/* FIN after the queued data, keep reading; the handle stays valid. In
 * FNET_SYN_SENT there is no connection yet: this ends the attempt and drops the
 * queued data. Wait until the status says may_send.
 * FNET_ERR_INVALID_STATE: no connection is left. */
fnet_err_t fnet_tcp_shutdown(fnet_net_t *net, fnet_tcp_stream_t stream);
/* tcp_close: FIN after the queued data; clears *stream. In FNET_SYN_SENT it
 * drops the queued data, as fnet_tcp_shutdown does. */
fnet_err_t fnet_tcp_close(fnet_net_t *net, fnet_tcp_stream_t *stream);
/* tcp_abort: reset; clears *stream. */
fnet_err_t fnet_tcp_abort(fnet_net_t *net, fnet_tcp_stream_t *stream);

/* ---- UDP ------------------------------------------------------------- */

#define FNET_DF_WANT 0 /* routers may not cut a datagram, and the network learns the size that fits */
#define FNET_DF_DONT 1 /* routers may cut a datagram */
#define FNET_DF_DO 2   /* routers may never cut a datagram, and one that is too long is refused */

/* A UDP socket's settings, given at fnet_bind_udp or fnet_udp_set_options. A
 * zeroed struct is the defaults, as NULL is. */
typedef struct {
    uint8_t hop_limit;      /* 0: the interface's */
    uint8_t df_mode;        /* FNET_DF_*: Linux's IP_MTU_DISCOVER */
    uint8_t ip_options_len; /* octets of ip_options, at most 40 */
    uint8_t ip_options[40]; /* in the IPv4 header of every datagram (RFC 791 3.1) */
} fnet_udp_options_t;

/* A UDP socket as its user reads it, a copy. */
typedef struct {
    fnet_endpoint_t endpoint; /* what it is bound to */
    uint8_t is_open;
    uint8_t can_send;
    uint8_t can_recv;
    size_t packet_recv_capacity;
    size_t packet_send_capacity;
    size_t payload_recv_capacity;
    size_t payload_send_capacity;
    size_t send_queue;
    size_t recv_queue;
} fnet_udp_status_t;

#define FNET_UDP_ERROR_NONE 0          /* no news */
#define FNET_UDP_ERROR_ICMP 1          /* sent back on the way or by the other side */
#define FNET_UDP_ERROR_ARGUMENTS 2     /* IP does not send between such addresses, or yours is no longer yours */
#define FNET_UDP_ERROR_NO_ROUTE 3      /* the route went away after the send */
#define FNET_UDP_ERROR_TOO_LARGE 4     /* too large for the way to its remote */
#define FNET_UDP_ERROR_LOCAL_NETWORK 5 /* the device or the next hop did not take it */

/* Why a datagram did not arrive. */
typedef struct {
    uint8_t kind;         /* FNET_UDP_ERROR_NONE to FNET_UDP_ERROR_LOCAL_NETWORK */
    uint8_t icmp_type;    /* the ICMP message, with FNET_UDP_ERROR_ICMP, else 0 */
    uint8_t icmp_code;
    uint8_t icmp_rest[4]; /* the four octets after its checksum */
    uint32_t most;        /* with FNET_UDP_ERROR_TOO_LARGE: the most octets that go, */
                          /* the 8 of the UDP header among them; else 0 */
} fnet_udp_error_t;

/* udp_new + udp_bind. local->addr family FNET_FAMILY_NONE: every address.
 * Port 0 takes an ephemeral one. buffers and options may be NULL (the
 * defaults). FNET_ERR_IN_USE: another socket holds the port;
 * FNET_ERR_NOT_LOCAL: the interface does not hold the address. */
fnet_err_t fnet_bind_udp(fnet_net_t *net, const fnet_endpoint_t *local,
                         const fnet_udp_buffers_t *buffers, const fnet_udp_options_t *options,
                         fnet_udp_t *socket);
/* udp_sendto: one datagram, sent at the next poll. FNET_ERR_UNADDRESSABLE:
 * the port is 0, the address names no other machine (0.0.0.0, 127.0.0.1,
 * ::1), the network has no address of its family, no route leads there (ERR_RTE),
 * or it is an IPv6 address and the socket has ip_options.
 * FNET_ERR_TOO_LARGE: longer, with the ip_options, than one packet takes, or than
 * the bytes of the socket's fnet_udp_buffers_t, whichever is less. For the second,
 * bind it with more. FNET_ERR_WOULD_BLOCK: others wait to be sent; try again after
 * a poll. */
fnet_err_t fnet_udp_send_to(fnet_net_t *net, fnet_udp_t socket, const uint8_t *data, size_t len,
                            const fnet_endpoint_t *to);
/* udp_recv: copies and takes the oldest datagram; from may be NULL.
 * FNET_ERR_TRUNCATED: longer than cap, and kept. Taken, buf past it becomes zero. */
fnet_err_t fnet_udp_recv_from(fnet_net_t *net, fnet_udp_t socket, uint8_t *buf, size_t cap,
                              size_t *len, fnet_endpoint_t *from);
/* Copies the IPv4 options of the oldest datagram, padding included, and leaves
 * it. *len is 0 without options and for IPv6; 40 octets hold any. They go with
 * the datagram, so look before you take it. FNET_ERR_TRUNCATED: longer than
 * cap. Read, buf past them becomes zero. */
fnet_err_t fnet_udp_peek_options(fnet_net_t *net, fnet_udp_t socket, uint8_t *buf, size_t cap,
                                 size_t *len);
fnet_err_t fnet_udp_status(fnet_net_t *net, fnet_udp_t socket, fnet_udp_status_t *status);
fnet_err_t fnet_udp_options(fnet_net_t *net, fnet_udp_t socket, fnet_udp_options_t *options);
/* FNET_ERR_INVALID_OPTION, and the settings stay: no datagram may carry those
 * ip_options. They are padded with zeros to a multiple of four, and take their
 * room from the data and in the send buffer. They go with datagrams to IPv4
 * addresses only: until they are taken away, a send to an IPv6 address answers
 * FNET_ERR_UNADDRESSABLE. */
fnet_err_t fnet_udp_set_options(fnet_net_t *net, fnet_udp_t socket,
                                const fnet_udp_options_t *options);
/* Why a datagram that fnet_udp_send_to or fnet_udp_commit took did not
 * arrive, if the network has learned of it: the last such news, given once.
 * FNET_UDP_ERROR_NONE does not mean that all arrived. */
fnet_err_t fnet_udp_take_error(fnet_net_t *net, fnet_udp_t socket, fnet_udp_error_t *error);
/* udp_remove: clears *socket. */
fnet_err_t fnet_udp_close(fnet_net_t *net, fnet_udp_t *socket);

/* IPv4 bootstrap (a DHCP client): the socket, bound to a port alone, may
 * send from 0.0.0.0 to 255.255.255.255 and receive replies to an address
 * the interface does not hold yet. Start clears *socket; end clears
 * *bootstrap. */
fnet_err_t fnet_start_bootstrap(fnet_net_t *net, fnet_udp_t *socket, fnet_bootstrap_t *bootstrap);
/* Turns the bootstrap socket back into a UDP socket. */
fnet_err_t fnet_end_bootstrap(fnet_net_t *net, fnet_bootstrap_t *bootstrap, fnet_udp_t *socket);
/* One datagram to 255.255.255.255 at port. */
fnet_err_t fnet_bootstrap_send_broadcast(fnet_net_t *net, fnet_bootstrap_t bootstrap,
                                         uint16_t port, const uint8_t *data, size_t len);
/* One datagram to *to. */
fnet_err_t fnet_bootstrap_send_to(fnet_net_t *net, fnet_bootstrap_t bootstrap,
                                  const uint8_t *data, size_t len, const fnet_endpoint_t *to);
/* As fnet_udp_recv_from. */
fnet_err_t fnet_bootstrap_recv_from(fnet_net_t *net, fnet_bootstrap_t bootstrap, uint8_t *buf,
                                    size_t cap, size_t *len, fnet_endpoint_t *from);
/* Closes the socket and clears *bootstrap. */
fnet_err_t fnet_bootstrap_close(fnet_net_t *net, fnet_bootstrap_t *bootstrap);

/* ---- In-place buffers -------------------------------------------------
 * A pointer into the socket's own buffer. One is out per network at a
 * time: until the matching second call or fnet_cancel, every other call
 * on the network (fnet_poll too) gives FNET_ERR_BUSY. */

/* The send buffer's free room; commit n octets of it (0: none).
 * Before the handshake is done the octets wait for it, as fnet_tcp_send's.
 * fnet_tcp_reserve gives FNET_ERR_WOULD_BLOCK when the buffer is full.
 * FNET_ERR_INVALID_COUNT past the room or with no room out; any room out is
 * given back either way. */
fnet_err_t fnet_tcp_reserve(fnet_net_t *net, fnet_tcp_stream_t stream, uint8_t **room,
                            size_t *len);
fnet_err_t fnet_tcp_commit(fnet_net_t *net, fnet_tcp_stream_t stream, size_t n);
/* The first run of ready octets, max at most (SIZE_MAX: all of it); consume
 * n of them. The buffer is a ring and the run stops at its end; each call shows
 * the same run until you consume it. So a message that goes on at the front of
 * the ring is never seen whole here: read it with fnet_tcp_peek_slice. FNET_ERR_WOULD_BLOCK with none ready. fnet_tcp_consume also
 * works with no buffer out, after fnet_tcp_peek_slice. FNET_ERR_INVALID_COUNT past
 * the first run, unless fnet_tcp_peek_slice gave as many; any data buffer out is
 * given back either way. */
fnet_err_t fnet_tcp_peek(fnet_net_t *net, fnet_tcp_stream_t stream, size_t max,
                         const uint8_t **data, size_t *len);
fnet_err_t fnet_tcp_consume(fnet_net_t *net, fnet_tcp_stream_t stream, size_t n);
/* The len octets of the next datagram to *to; commit queues it. */
fnet_err_t fnet_udp_reserve(fnet_net_t *net, fnet_udp_t socket, size_t len,
                            const fnet_endpoint_t *to, uint8_t **room);
fnet_err_t fnet_udp_commit(fnet_net_t *net, fnet_udp_t socket);
/* The oldest datagram, from may be NULL; consume takes it (with no
 * buffer out, consume drops the oldest datagram). */
fnet_err_t fnet_udp_peek(fnet_net_t *net, fnet_udp_t socket, const uint8_t **data,
                         size_t *len, fnet_endpoint_t *from);
fnet_err_t fnet_udp_consume(fnet_net_t *net, fnet_udp_t socket);
/* Gives the buffer out back unused: a room sends nothing, data stays. */
fnet_err_t fnet_cancel(fnet_net_t *net);

#ifdef __cplusplus
}
#endif

#endif /* FICTIONET_H */
