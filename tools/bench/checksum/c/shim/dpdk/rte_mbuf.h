/* Shim: the fields and accessors of DPDK's struct rte_mbuf that
 * rte_raw_cksum_mbuf uses. The benchmark calls rte_raw_cksum only; this
 * lets the header compile. */
#ifndef SHIM_RTE_MBUF_H
#define SHIM_RTE_MBUF_H
#include <stdint.h>
struct rte_mbuf {
	void *buf_addr;
	uint16_t data_off;
	uint32_t pkt_len;
	uint16_t data_len;
	struct rte_mbuf *next;
};
#define rte_pktmbuf_data_len(m) ((m)->data_len)
#define rte_pktmbuf_pkt_len(m) ((m)->pkt_len)
#define rte_pktmbuf_mtod_offset(m, t, o) \
	((t)(void *)((char *)(m)->buf_addr + (m)->data_off + (o)))
#define rte_pktmbuf_mtod(m, t) rte_pktmbuf_mtod_offset(m, t, 0)
#endif
