/* The call boundary between `src/freertos.rs` and the shim: one entry point,
 * ft_entry, taking the host and a struct ft_call. Pointers in a call are
 * borrowed for the call only. */
#ifndef FICTIONET_FREERTOS_ADAPTER_H
#define FICTIONET_FREERTOS_ADAPTER_H
#include <stddef.h>
#include <stdint.h>

enum ft_operation {
    /* data: a struct ft_config. */
    FT_INIT,
    /* Runs the host up to now_us. */
    FT_POLL,
    /* Hands the host the Ethernet frame in data, len; result: 0, or -1 when
     * no network buffer or room in the IP task's queue was left. */
    FT_INPUT,
    /* result: the length of the next frame the host sent, or -1. */
    FT_FRAME_LEN,
    /* Moves the next frame sent into data (len octets at least). */
    FT_FRAME_POP,
    /* result: when the host next wants to run, in microseconds, or -1. */
    FT_NEXT,
    /* receive_bytes, send_bytes; result: the socket. */
    FT_TCP_SOCKET,
    /* socket, port; result: 0 or a negative FreeRTOS errno. */
    FT_LISTEN,
    /* socket, address, ipv6, port, local_port; result as FT_LISTEN. */
    FT_CONNECT,
    /* socket, data, len; result: the octets taken. */
    FT_SEND,
    /* socket, data, len; result: octets read, 0 for none yet, -1 for the
     * peer's FIN after every octet, -2 when the socket cannot receive. */
    FT_RECV,
    /* socket. */
    FT_CLOSE,
    /* socket. */
    FT_ABORT,
    /* socket; result: the harness's TcpState, in its order. */
    FT_STATE,
    /* socket; result: octets queued and not yet acknowledged. */
    FT_SEND_QUEUE,
    /* port; result: the socket. */
    FT_UDP_SOCKET,
    /* socket, data, len, address, ipv6, port; result: 0 or a negative
     * FreeRTOS errno. */
    FT_UDP_SEND,
    /* socket, data, len; result: the datagram's length, or -1 for none;
     * address, ipv6 and port: its sender. */
    FT_UDP_RECV
};

struct ft_config {
    uint8_t mac[6], ipv4[4], router4[4], ipv6[16];
    uint8_t prefix4, prefix6, has4, has6, has_router4;
    uint16_t mtu;
    uint64_t seed;
};

struct ft_call {
    int operation;
    uint32_t socket;
    uint8_t *data;
    size_t len, receive_bytes, send_bytes;
    int64_t now_us;
    uint8_t address[16];
    uint16_t port, local_port;
    int ipv6;
    int64_t result;
};

/* One host's state (shim.c). The caller allocates ft_host_size() octets,
 * aligned to ft_host_align() and zeroed, passes them to every call, and
 * frees them once it is done with the library. */
struct ft_host;
size_t ft_host_size(void);
size_t ft_host_align(void);

/* 0, or -1 once the host has failed (ft_error says why); a failed host
 * does nothing more. */
int ft_entry(struct ft_host *host, struct ft_call *call);
const char *ft_error(const struct ft_host *host);

#endif
