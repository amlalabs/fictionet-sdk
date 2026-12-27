/* What `src/formal_tcpip.rs` needs of Formal-TCPIP that its headers give
 * only as C expressions or by the layout of its structs. */

#include "host_runtime.h"

/* Octets in the send buffer of a connection: queued and not acknowledged. */
uint16_t formal_tcpip_queued(const fsa_host_stack_t *st, int slot) {
    return fsa_host_raw_system_unsafe(st)->m_tcp_connection[slot].blen[FSA_TCP_BVAR_SND_BUF];
}

/* The octets of a datagram handed to the caller. */
uint32_t formal_tcpip_datagram_bytes(void) {
    return (uint32_t)sizeof(fsa_host_udp_dgram_t);
}
