import TcpWork.Calls.IcmpConnIcmpErrorWithQuote
import TcpWork.Calls.CookieTcpCookieOverflow
import TcpWork.Calls.TcpTimeWaitHandoff
import TcpWork.Calls.TcpFindFiled
import TcpWork.Calls.TcpFile
import TcpWork.Calls.QuotedEnds
import TcpWork.Calls.TcpConnection
import TcpWork.Calls.RingRingCopyIntoFree
import ProtoTcpWork.Calls.SegmentDecodeReceived
import DatagramsWork.Endpoints
import FictionetLayerTcpCounted.Tcp_tick_row_for_take
import FictionetLayerTcpCounted.Tcp_arrive_slow
import FictionetLayerTcpCounted.Tcp_take_general_with_mtu
open fictionet_layer_tcp.Counted
#eval [matches_peer.cost, matches_row.cost, bound_to_peer.cost, flow_of.cost, Tcp.flow_holds.cost,
  Tcp.queue_owed.cost, ends_of.cost, conn.device_mss.cost, cookie.MSS_MASK.cost, cookie.mss_table.cost,
  Tcp.tick_row_for_take.cost, output.Conn.tick.cost, arrive.Conn.may_hand_off_time_wait.cost,
  Tcp.listen_syn_would_owe_reset.cost, Tcp.listen_syn_would_owe_reset_with_mtu.cost,
  Tcp.row_would_owe_reset.cost, Tcp.owe_with_ts.cost, arrive.seg_of.cost, syn_ignored.cost,
  arrive.reset_for.cost, arrive.has.cost, conn.Conn.end_time_wait.cost, conn.Conn.refresh_cold_mask.cost,
  conn.Conn.tx_tos.cost, conn.Conn.reset_tsval.cost, Tcp.step_clock.cost, icmp.reading.cost,
  icmp.Conn.sent_unacknowledged.cost, icmp.Conn.path_mtu.cost, flight.Flight.fin_needs_repair.cost,
  flight.Flight.clear_groups.cost, flight.Flight.cancel_retry.cost, ring.wrap.cost, network_of.cost,
  icmp.Conn.hard_icmp_close.cost, ce_of.cost, be32.cost, arrive.Conn.paws_rejects_fields.cost,
  conn.Conn.receive_window.cost, conn.Conn.room.cost, conn.Conn.unsent.cost, arrive.Conn.take_window.cost,
  arrive.Conn.update_window_scaled.cost, arrive.Conn.text_taken.cost, seq.wire.cost, seq.reached.cost,
  syn_ignored_at.cost]
#eval [fictionet_proto_tcp.Counted.segment.wrong_length.cost, fictionet_proto_tcp.Counted.segment.be16_in.cost,
  fictionet_proto_tcp.Counted.segment.be64_in.cost, fictionet_proto_tcp.Counted.segment.be16.cost,
  fictionet_proto_tcp.Counted.segment.be32.cost, fictionet_proto_tcp.Counted.segment.max_segment_len.cost,
  fictionet_proto_tcp.Counted.segment.fields.cost, fictionet_proto_tcp.Counted.segment.Summary.absent.cost]
#eval [fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.ipv6_endpoints.cost,
  fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.ipv4_endpoints.cost,
  fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.has_ipv6_header.cost,
  fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.datagram.cost,
  fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.too_big.cost,
  fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.message.cost,
  fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.ipv6.cost,
  fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.original_header.cost,
  fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.quoted.cost,
  fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.bytes.cost,
  fictionet_interface_datagrams.Counted.IcmpMessage.too_big.cost,
  fictionet_codec.Counted.checksum.Internet.of_total.cost, fictionet_codec.Counted.checksum.Internet.value.cost]
#check @fictionet_codec.Counted.checksum.internet.work
#check @fictionet_codec.Counted.checksum.Internet.copy.work
#check @fictionet_layer_tcp.Counted.Tcp.step_clock
