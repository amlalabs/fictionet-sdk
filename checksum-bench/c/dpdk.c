/* DPDK's Internet checksum of a buffer, as its users take it: the raw
 * checksum of rte_cksum.h, complemented. */
#include <rte_cksum.h>

uint16_t fictionet_bench_dpdk(const void *buf, size_t len)
{
	return (uint16_t)~rte_raw_cksum(buf, len);
}
