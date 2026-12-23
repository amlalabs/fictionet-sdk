import RestsOnFoundations
import NetProofs.Top.DataCalls
import NetProofs.Top.ReadsThrough
import NetProofs.Acceptance.DataCallsWrong

/-! The release theorems on the calls of `net` that move data, the step of the public trace each one that changes the
network is, and the wrong calls they refuse. Each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  NetAccept.data_calls_are_the_stacks
  NetCalls.tcp_consume
  NetCalls.tcp_recv
  NetCalls.tcp_recv_with
  NetCalls.tcp_send
  NetCalls.tcp_reserve
  NetCalls.tcp_commit
  NetCalls.udp_recv_from
  NetCalls.udp_recv_from_with
  NetCalls.udp_send_to
  NetCalls.udp_reserve
  NetCalls.udp_commit
  NetCalls.send_broadcast
  NetAccept.reads_through_are_the_same
  NetAccept.keepsDatagram_refuted
  NetAccept.hidesSender_refuted
  NetAccept.queuesNothing_refuted
  NetAccept.keepsOctets_refuted
  NetAccept.blankBuffer_refuted
  NetAccept.neverEnds_refuted
  NetAccept.allSent_refuted
  NetAccept.portLost_refuted
  NetAccept.swallows_refuted
  NetAccept.stuck_refuted
