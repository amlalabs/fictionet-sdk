# Bench results

Each section here is one run of every bench in `benches/` on one machine.
A later run on the same machine can be compared with it, case by case. No
bench has a threshold: a slowdown is looked into, not failed.

## Before the Step conversion, November 12, 2026

`main` at `1e9309165`: the audit (`Audit`, its derive, and the harness and
lab checks) and the explorer (`fictionet-explore`) have merged; the
deadline rule has not.

### Method

The three bench binaries were built with
`cargo bench --locked --bench network --bench runtime --bench decoders --no-run`
(the bench profile, Rust 1.99.0). Each binary then ran with `--bench`
from the repository root, three times, one process at a time, under
`perf stat -e instructions:u`. The machine is an AMD Ryzen 9 9900X with 24
threads, a workstation other builds share: the one-minute load average was
10.8 before the first run and 1.1 before the last.

Instruction counts are the steadiest figure, so compare them first. They
repeated within 0.07 percent:

| Bench | Instructions, run 1 | Run 2 | Run 3 | Median |
| --- | ---: | ---: | ---: | ---: |
| `network` | 46,572,918,929 | 46,605,744,348 | 46,581,690,078 | 46.58 G |
| `runtime` | 139,141,842,272 | 139,141,292,713 | 139,116,091,030 | 139.14 G |
| `decoders` | 9,542,525,066,921 | 9,542,515,850,292 | 9,542,518,917,071 | 9,542.52 G |

In the tables, a case is its bench path and its arguments, as `benches/`
names them. Its time is the median of the three runs' Divan medians. Its
allocations are Divan's median count over the case's samples, on the
thread Divan runs on; 0 means Divan saw none.

### `network`

| Case | Median time | Allocations |
| --- | ---: | ---: |
| `delay/(10, 1, 16777216, None)` | 1.673 s | 16,376 |
| `delay/(10, 1, 16777216, Some(1048576))` | 597.5 ms | 18,935 |
| `delay/(10, 10, 4194304, None)` | 579.4 ms | 71,584 |
| `delay/(10, 10, 4194304, Some(1048576))` | 400.8 ms | 70,220 |
| `delay/(50, 1, 8388608, None)` | 4.41 s | 7,127 |
| `delay/(50, 1, 8388608, Some(1048576))` | 2.067 s | 14,155 |
| `idle/0` | 37.4 ms | 25,797 |
| `idle/99` | 39.74 ms | 25,784 |
| `path/(1, 33554432)` | 53.83 ms | 19,340 |
| `path/(10, 4194304)` | 73.17 ms | 38,267 |
| `path/(100, 1048576)` | 248.3 ms | 169,147 |
| `tcp/(1, 33554432)` | 37.64 ms | 25,795 |
| `tcp/(10, 4194304)` | 51.39 ms | 38,108 |
| `tcp/(100, 1048576)` | 186.4 ms | 166,000 |
| `memory/bottleneck` | 17.79 ms | 121,971 |
| `memory/delay` | 11.07 ms | 81,319 |
| `sched/packet_round_trips` | 159.4 ms | 32,265 |
| `sched/tcp_round_trips` | 45.4 ms | 40,659 |

### `runtime`

| Case | Median time | Allocations |
| --- | ---: | ---: |
| `http/false` | 801.6 ms | 2,418,725 |
| `http/true` | 1.589 s | 3,301,376 |
| `timers` | 11.33 ms | 3 |

### `decoders`

| Case | Median time | Allocations |
| --- | ---: | ---: |
| `amqp_frames/50000` | 793.1 µs | 1 |
| `amqp_frames/200000` | 3.163 ms | 1 |
| `asn1_bytewise_element/32768` | 487.1 µs | 2 |
| `asn1_bytewise_element/131072` | 1.929 ms | 2 |
| `asn1_elements/131072` | 2.771 ms | 131,073 |
| `asn1_elements/524288` | 11.11 ms | 524,289 |
| `bgp_frames/50000` | 972.6 µs | 1 |
| `bgp_frames/200000` | 3.885 ms | 1 |
| `coap_frames/50000` | 1.453 ms | 50,001 |
| `coap_frames/200000` | 5.955 ms | 200,001 |
| `coap_options/15000` | 37.16 µs | 0 |
| `coap_options/60000` | 150.6 µs | 0 |
| `cotp_packets/50000` | 882.7 µs | 50,001 |
| `cotp_packets/200000` | 3.522 ms | 200,001 |
| `dcerpc_fragmentation/15000` | 222.2 µs | 15,004 |
| `dcerpc_fragmentation/60000` | 900.5 µs | 60,004 |
| `dcerpc_pdus/50000` | 1.318 ms | 1 |
| `dcerpc_pdus/200000` | 5.303 ms | 1 |
| `diameter_messages/50000` | 1.27 ms | 1 |
| `diameter_messages/200000` | 5.139 ms | 1 |
| `enip_packets/50000` | 509.1 µs | 1 |
| `enip_packets/200000` | 2.057 ms | 1 |
| `fastcgi_records/50000` | 819 µs | 50,001 |
| `fastcgi_records/200000` | 3.351 ms | 200,001 |
| `ftp_commands/125000` | 52.72 ms | 250,002 |
| `ftp_commands/500000` | 211.7 ms | 1,000,002 |
| `ftp_replies/125000` | 5.547 ms | 500,001 |
| `ftp_replies/500000` | 22.28 ms | 2,000,001 |
| `git_packets/50000` | 1.292 ms | 50,001 |
| `git_packets/200000` | 5.17 ms | 200,001 |
| `http1_requests` | 36.19 ms | 262,146 |
| `http2_capture_frames/20000` | 6.541 ms | 460,039 |
| `http2_capture_frames/80000` | 25.54 ms | 1,840,039 |
| `ipp_attributes/7500` | 848.7 µs | 16,171 |
| `ipp_attributes/30000` | 3.627 ms | 64,647 |
| `itch_add_orders` | 2.171 ms | 1 |
| `json_values/65536` | 3.362 ms | 65,537 |
| `json_values/262144` | 13.48 ms | 262,145 |
| `jsonrpc_bytewise_line/131072` | 1.63 ms | 8 |
| `jsonrpc_bytewise_line/524288` | 6.537 ms | 8 |
| `kafka_frames/50000` | 661.4 µs | 50,001 |
| `kafka_frames/200000` | 2.647 ms | 200,001 |
| `kerberos_bytewise_message/32768` | 314.9 µs | 2 |
| `kerberos_bytewise_message/131072` | 1.256 ms | 2 |
| `kerberos_messages/25000` | 384.6 µs | 25,001 |
| `kerberos_messages/100000` | 1.547 ms | 100,001 |
| `ldap_messages/50000` | 4.931 ms | 1 |
| `ldap_messages/200000` | 20.01 ms | 1 |
| `memcache_commands/6250` | 1.05 ms | 50,001 |
| `memcache_commands/25000` | 4.116 ms | 200,001 |
| `memcache_long_lines/5` | 29.49 µs | 6 |
| `memcache_long_lines/20` | 120 µs | 21 |
| `modbus_frames/50000` | 995 µs | 50,001 |
| `modbus_frames/200000` | 4.015 ms | 200,001 |
| `mongodb_messages/25000` | 2.04 ms | 100,001 |
| `mongodb_messages/100000` | 8.133 ms | 400,001 |
| `mqtt_packets/524288` | 15.6 ms | 1 |
| `mqtt_packets/2097152` | 62.13 ms | 1 |
| `multipart_bytewise_headers/2045` | 1.997 ms | 519 |
| `multipart_bytewise_headers/8180` | 7.845 ms | 519 |
| `multipart_parts/64` | 2.628 ms | 262 |
| `multipart_parts/256` | 10.76 ms | 1,030 |
| `nbss_packets/50000` | 754.8 µs | 1 |
| `nbss_packets/200000` | 3.011 ms | 1 |
| `netbios_datagram_fragments/16000` | 6.269 µs | 243 |
| `netbios_datagram_fragments/64000` | 23.09 µs | 949 |
| `onc_rpc_records/262144` | 4.141 ms | 1 |
| `onc_rpc_records/1048576` | 16.66 ms | 1 |
| `opcua_messages/25000` | 1.268 ms | 75,001 |
| `opcua_messages/100000` | 5.12 ms | 300,001 |
| `openvpn_packets/50000` | 639.4 µs | 50,001 |
| `openvpn_packets/200000` | 2.551 ms | 200,001 |
| `pem_bytewise_block/262144` | 6.78 ms | 5 |
| `pem_bytewise_block/1048576` | 27.37 ms | 5 |
| `pop3_lines/12500` | 459.5 µs | 25,001 |
| `pop3_lines/50000` | 1.82 ms | 100,001 |
| `pop3_multiline_reply/12500` | 232.5 µs | 12,504 |
| `pop3_multiline_reply/50000` | 932.5 µs | 50,004 |
| `pop3_refused_values/2097152` | 7.801 ns | 0 |
| `pop3_refused_values/8388608` | 7.723 ns | 0 |
| `protobuf_frames/65536` | 496 µs | 1 |
| `protobuf_frames/262144` | 1.985 ms | 1 |
| `proxy_bytewise_header/16383` | 399.5 µs | 3 |
| `proxy_bytewise_header/65532` | 1.601 ms | 3 |
| `qpack_long_instruction/7500` | 220.1 µs | 6 |
| `qpack_long_instruction/30000` | 895.3 µs | 6 |
| `quic_sparse_reassembly/16384` | 439.7 µs | 16,386 |
| `quic_sparse_reassembly/65536` | 1.769 ms | 65,538 |
| `quic_wire_admission/1200` | 109 ns | 2 |
| `quic_wire_admission/65527` | 615.5 ns | 2 |
| `radius_packets/25000` | 389.3 µs | 1 |
| `radius_packets/100000` | 1.562 ms | 1 |
| `resp_bytewise_lines/16383` | 1.244 ms | 13 |
| `resp_bytewise_lines/65532` | 4.977 ms | 13 |
| `resp_large_values/12500` | 7.746 ms | 12,516 |
| `resp_large_values/50000` | 30.9 ms | 50,016 |
| `rfb_bytewise_update/16383` | 5.852 ms | 16,404 |
| `rfb_bytewise_update/65535` | 23.42 ms | 65,556 |
| `rfb_interleaved_pointer_events/16383` | 982.5 µs | 65,549 |
| `rfb_interleaved_pointer_events/65535` | 3.93 ms | 262,157 |
| `rtp_frames/50000` | 593.7 µs | 50,001 |
| `rtp_frames/200000` | 2.383 ms | 200,001 |
| `rtsp_items/12500` | 2.305 ms | 75,001 |
| `rtsp_items/50000` | 9.307 ms | 300,001 |
| `rtsp_large_body/262144` | 5.047 µs | 6 |
| `rtsp_large_body/1048576` | 34.59 µs | 6 |
| `sftp_packets/50000` | 1.074 ms | 50,001 |
| `sftp_packets/200000` | 4.328 ms | 200,001 |
| `sip_messages/12500` | 2.736 ms | 100,001 |
| `sip_messages/50000` | 10.94 ms | 400,001 |
| `smb2_frames/50000` | 602.4 µs | 50,001 |
| `smb2_frames/200000` | 2.392 ms | 200,001 |
| `snmp_messages/500000` | 8.727 ms | 1 |
| `snmp_messages/2000000` | 34.92 ms | 1 |
| `socks_bytewise_request/63` | 2.298 µs | 3 |
| `socks_bytewise_request/255` | 8.339 µs | 3 |
| `ssh_algorithm_selection/12500` | 183.2 ms | 0 |
| `ssh_algorithm_selection/50000` | 3.218 s | 0 |
| `ssh_packets/100000` | 3.279 ms | 200,001 |
| `ssh_packets/400000` | 13.14 ms | 800,001 |
| `stun_messages/250000` | 3.953 ms | 250,001 |
| `stun_messages/1000000` | 15.89 ms | 1,000,001 |
| `syslog_frames/100000` | 1.922 ms | 100,001 |
| `syslog_frames/400000` | 7.697 ms | 400,001 |
| `tds_messages/50000` | 1.161 ms | 50,001 |
| `tds_messages/200000` | 4.655 ms | 200,001 |
| `thrift_frames/50000` | 692.7 µs | 50,001 |
| `thrift_frames/200000` | 2.778 ms | 200,001 |
| `tpkt_cotp` | 701.3 µs | 31,070 |
| `websocket_frames/524288` | 13.21 ms | 1 |
| `websocket_frames/2097152` | 53.03 ms | 1 |
| `xml_namespace_depth/2500` | 441.9 µs | 12,905 |
| `xml_namespace_depth/10000` | 1.821 ms | 51,675 |
| `xml_namespace_prefixes/262144` | 8.652 ms | 393,244 |
| `xml_namespace_prefixes/1048576` | 35.88 ms | 1,572,889 |
| `xml_shared_namespaces/5000` | 2.804 ms | 90,032 |
| `xml_shared_namespaces/20000` | 10.55 ms | 360,032 |
| `zabbix_packets/50000` | 1.12 ms | 50,001 |
| `zabbix_packets/200000` | 4.495 ms | 200,001 |

## The same-turn rule, November 14, 2026, taken under load

Taken while other builds ran: the one-minute load average was 25 to 41 on 24 threads, so these times are not comparable with the quiet runs above, and a quiet rerun is to replace them. Compare the two columns with each other only.

Before is `main` at `a12b2046e`, where a task the world readies waits for the next turn. After is `eb6d3c524`, where it is polled in the same turn, at most 64 times a turn. Each was one `cargo bench --locked -p fictionet --bench network -- sched::packet_round_trips sched::tcp_round_trips` (Divan, three samples), with the load read by `uptime` before and after.

| Case | Before: median | Allocations | After: median | Allocations |
| --- | ---: | ---: | ---: | ---: |
| `sched/packet_round_trips` | 740.6 ms | 2,000,017 | 415.6 ms | 1,007,830 |
| `sched/tcp_round_trips` | 114.6 ms | 100,021 | 102.7 ms | 80,022 |

Load averages (one, five and fifteen minutes): before, 25.38, 28.41, 31.72 at the start and 35.51, 32.39, 32.65 at the end; after, 41.22, 45.31, 43.41 at the start and 37.46, 42.56, 42.62 at the end. The allocation counts do not depend on load: a packet round trip allocates about half as often as before.
