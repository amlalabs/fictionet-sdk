import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefix

/-! The same first native poll after a queued wildcard and its exact first sync. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- A first-sync receipt identifies the exact continuation of the same public
poll, including native acquisition, receive, pull, egress, and closing sweep. -/
theorem ColdWildcardFirstPollReached.egress_phases
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {start finish : State} {s1 s2 : iface.InterfaceOf R MB} {timestamp eff : time.Instant} {synced : Socks}
    {slot : Usize} {srcPort : U16} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {occ : ColdWildcardOccurrence} {pos : Nat} {addrs' : Addr} {uPre uSized uDrained uChecked : UdpState}
    {tMtu : fictionet_layer_tcp.Tcp TM B G C O} {preReports postReports : List Ab}
    {k : Nat} {ipReports : List Ab} {answer : iface.PollResult}
    (reached : ColdWildcardFirstPollReached tcp udp c facts n l h start.ifaceState s1 s2
      timestamp eff start.sockets synced slot srcPort data to_ occ pos addrs' uPre uSized
      uDrained uChecked tMtu preReports postReports k ipReports)
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, finish.toTuple)) :
    ∃ input mid changed swept,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      FirstSyncToEgress driver tcp udp s2 eff start.dev synced input ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid
        input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, finish.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = finish.ifaceState ∧ mid.dev = finish.dev := by
  obtain ⟨input, mid, changed, swept, before, native⟩ :=
    (public_poll_run_iff driver tcp udp start finish timestamp answer).mp poll
  exact ⟨input, mid, changed, swept, before,
    pollBeforeEgress_after_first_sync driver tcp udp reached.advance reached.routes
      reached.generation reached.needsSync reached.sync before,
    native⟩

#print axioms ColdWildcardFirstPollReached.egress_phases

end StackGlue.Poll
