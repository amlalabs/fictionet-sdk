import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTcp
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckQueue
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendNative
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_waiting_for_v6

/-! # `SocketSet.pull_transports` with both report histories

The native call pulls every TCP report first, then decides from the UDP sockets
alone whether to pull UDP's. The two lists below are those reads in order. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A report one of the two transports handed up. -/
inductive TransportReport where
  | tcp (notice : TcpNotice)
  | udp (report : Ab)

/-- The native order: TCP's reports, then UDP's. -/
def transportReports (tcp : List TcpNotice) (udp : List Ab) : List TransportReport :=
  tcp.map .tcp ++ udp.map .udp

/-- The two calls inside one native `pull_transports` from `before` to `after`.
`middle` is TCP's table after its last read. -/
inductive TransportPullCalls (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (tick : U64) (before : Sockets)
    (tcpReads : List (TcpNotice × TcpSocks)) (middle : TcpSocks) : Bool → Sockets → Prop
  /-- No SEND error was owed and no row had a datagram: UDP was not pulled. -/
  | quiet (idle : before.udp.udp.send_error = none)
      (empty : sockets.udp.UdpSockets.waiting udp before.udp = ok false) :
      TransportPullCalls tcp udp tick before tcpReads middle true
        { before with
          tcp := { middle with
            touched := middle.touched || !tcpReads.isEmpty
            reported := middle.reported || !tcpReads.isEmpty }
          udp_quiet := true }
  | drained {udpAfter : sockets.udp.UdpSockets UM UE U P Rows Addr}
      {handed : Bool} (pulled : sockets.udp.UdpSockets.pull_all udp before.udp tick = ok (handed, udpAfter))
      (asked : before.udp.udp.send_error ≠ none ∨ sockets.udp.UdpSockets.waiting udp before.udp = ok true) :
      TransportPullCalls tcp udp tick before tcpReads middle false
        { before with
          tcp := { middle with
            touched := middle.touched || !tcpReads.isEmpty
            reported := middle.reported || !tcpReads.isEmpty }
          udp := udpAfter, arrived_changed := handed || before.arrived_changed, udp_quiet := false }

/-- What native `pull_transports` called and returned. -/
theorem socket_pull_transports_calls {before after : Sockets} {tick : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after) :
    ∃ tcpReads middle,
      TcpPullReportReads tcp tick before.tcp tcpReads middle ∧ middle.host.reports_owed = false ∧
      TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst tick before.tcp.host
        (tcpReads.map (fun r => .Up r.1) ++ [.Nothing]) after.tcp.host ∧
      TransportPullCalls tcp udp tick before tcpReads middle after.udp_quiet after := by
  obtain ⟨_, first, rest⟩ := StackEffect.socketSet_pull_transports_iff.mp run
  obtain ⟨_, middle, tcpRun, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp first
  obtain ⟨reads, native, rfl, owed, steps⟩ := tcp_pull_report_reads tcp tcpRun
  rcases rest with ⟨idle, empty, rfl⟩ | ⟨asked, _, _, drain, rfl⟩
  · exact ⟨reads, middle, native, owed, steps, .quiet idle empty⟩
  · exact ⟨reads, middle, native, owed, steps, .drained drain asked⟩

#print axioms socket_pull_transports_calls
end StackGlue.Poll
