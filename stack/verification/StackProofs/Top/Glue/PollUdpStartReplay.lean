import StackProofs.Top.Glue.PollTurnIdleFrame
import StackProofs.Top.Glue.PollUdpRetryLive

/-! Relate a native UDP start to the reachable state before its lower
prepare and any TCP prepare that preceded UDP. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core fictionet_layer_link
open Machines.Storage fictionet_interface_packets fictionet_interface_datagrams
open StackDriven.Prepare (networkTakes ipTakes ipLayer)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The exact writebacks relevant to a UDP prepare, expressed against the
native projection of the earlier joined state. -/
structure UdpPrepareStart (before : Point) (ready : State)
    (idleTcp : fictionet_layer_tcp.Tcp TM B G C O) (pending : layer.Pending (Frame U32)) : Prop where
  turn : ready.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn
  clock : ready.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now
  device : ready.dev = before.concrete.dev
  iface : ready.ifaceState = { before.concrete.ifaceState with stack := ready.ifaceState.stack }
  tcpIdle : ready.ifaceState.stack.turn = .First →
    (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host ready.ifaceState.stack.last_now =
      ok (none, idleTcp)
  tcpWritten : ready.sockets.tcp.host =
    tcp_after_preference ready.ifaceState.stack.turn before.concrete.sockets.tcp.host idleTcp
  udpSame : ready.sockets.udp.udp = before.concrete.sockets.udp.udp
  lower : (networkTakes R MB).LayerInst.prepare
    (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
    ready.ifaceState.stack.last_now =
      ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩)

private theorem tcp_done_writes_idle_host
    {state : State} {control : Control}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {done : sockets.tcp.TcpSockets TM TE B G C O}
    (finished : sockets.tcp.TcpSockets.egress_done tcp
      { state.sockets.tcp with host := idleTcp } false = ok done) :
    done.host = idleTcp := by
  let written := { state.sockets with tcp := { state.sockets.tcp with host := idleTcp } }
  exact (egress_done_frame tcp state.ifaceState written control
    (joinedView state.ifaceState written control) false done rfl finished).1

/-- On a TCP-first turn, the native zero-send TCP turn leaves the idle
prepare's host available to the following UDP step. -/
theorem UdpPrepareStart.of_exact_idle_tcp
    {before : Point} {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {done : sockets.tcp.TcpSockets TM TE B G C O} {pending : layer.Pending (Frame U32)}
    (first : before.concrete.ifaceState.stack.turn = .First)
    (prepared : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, idleTcp))
    (finished : sockets.tcp.TcpSockets.egress_done tcp
      { before.concrete.sockets.tcp with host := idleTcp } false = ok done)
    (lower : (networkTakes R MB).LayerInst.prepare
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      before.concrete.ifaceState.stack.last_now = ok (none, ⟨before.concrete.ifaceState.stack.link,
        before.concrete.ifaceState.stack.ip, pending⟩)) :
    UdpPrepareStart (tcp := tcp) before
      { before.concrete with sockets := { before.concrete.sockets with tcp := done } } idleTcp pending := by
  refine ⟨rfl, rfl, rfl, ?_, fun _ => prepared, ?_, rfl, lower⟩
  · cases before.concrete.ifaceState; rfl
  · exact (tcp_done_writes_idle_host (state := before.concrete) (control := before.control) finished).trans
      (by rw [first]; rfl)

/-- Combine a native idle lower prepare and the actual zero-send TCP
writeback before processing the UDP fallback. -/
theorem UdpPrepareStart.of_lower_idle_tcp
    {before post : Point} {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {done : sockets.tcp.TcpSockets TM TE B G C O}
    (beforeRel : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (postRel : RelatedByRows TcpRows post.concrete.ifaceState post.concrete.sockets
      post.control post.joined)
    (idle : LowerCall driver now Tcp Udp before .Nothing none post)
    (socketsEq : post.concrete.sockets = before.concrete.sockets)
    (ifaceEq : post.concrete.ifaceState =
      { before.concrete.ifaceState with stack := post.concrete.ifaceState.stack })
    (first : post.concrete.ifaceState.stack.turn = .First)
    (prepared : (tcpLayer Tcp).prepare post.concrete.sockets.tcp.host
      post.concrete.ifaceState.stack.last_now = ok (none, idleTcp))
    (finished : sockets.tcp.TcpSockets.egress_done tcp
      { post.concrete.sockets.tcp with host := idleTcp } false = ok done) :
    UdpPrepareStart (tcp := tcp) before
      { post.concrete with sockets := { post.concrete.sockets with tcp := done } }
      idleTcp post.control.networkPending := by
  obtain ⟨turn, clock, dev, lower⟩ := idle_lower_prepare_receipts beforeRel postRel idle
  refine ⟨turn, clock, dev, ifaceEq, ?_, ?_, congrArg (fun ss => ss.udp.udp) socketsEq, lower⟩
  · intro _
    simpa only [socketsEq] using prepared
  · change done.host = _
    rw [first]
    exact tcp_done_writes_idle_host (state := post.concrete) (control := post.control) finished

theorem udp_ip_refused_replay
    {before : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {why : SendRefusal}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (udpLive : udpRel nativeStart.sockets.udp.udp udpLogs udpHistory)
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpPrepareStart (tcp := tcp) before nativeStart idleTcp networkPending)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare nativeStart.sockets.udp.udp
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (refused : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Never why, nativeStart.ifaceState.stack.ip))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨control, joined, frames, matched⟩ := udp_ip_refused_live (start := view) isIp udpSpec udpLive
    rfl start.turn start.clock start.device start.tcpIdle start.tcpWritten start.udpSame
    start.lower udpReady refused lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows related matched
  exact ⟨control, written, frames, replay⟩

theorem udp_ip_link_disabled_replay
    {before : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (udpLive : udpRel nativeStart.sockets.udp.udp udpLogs udpHistory)
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpPrepareStart (tcp := tcp) before nativeStart idleTcp networkPending)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare nativeStart.sockets.udp.udp
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (ipReady : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (destination : LinkEffect.v6DisabledHop nativeStart.ifaceState.stack.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop nativeStart.ifaceState.stack.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨control, joined, frames, matched⟩ := udp_ip_link_disabled_live (start := view) isIp udpSpec udpLive
    rfl start.turn start.clock start.device start.tcpIdle start.tcpWritten start.udpSame
    start.lower udpReady ipReady destination nextHop headerBound lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows related matched
  exact ⟨control, written, frames, replay⟩

theorem udp_ip_wait_replay
    {before : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {waitingIp : StackDriven.IpState R MB}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : Machines.Calls.MeetsRfc (StackDriven.Prepare.ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (udpLive : udpRel nativeStart.sockets.udp.udp udpLogs udpHistory)
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpPrepareStart (tcp := tcp) before nativeStart idleTcp networkPending)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare nativeStart.sockets.udp.udp
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (waiting : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Later, nativeStart.ifaceState.stack.ip))
    (want : (ipLayer R MB).want nativeStart.ifaceState.stack.ip nativeStart.ifaceState.stack.last_now
      offer.requested = ok waitingIp)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6
      ⟨nativeStart.ifaceState.stack.link, waitingIp, networkPending⟩ offer.requested =
        ok (none, ⟨nativeStart.ifaceState.stack.link, waitingIp, networkPending⟩))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨nativeStart.ifaceState.stack.link, waitingIp, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨control, joined, frames, matched⟩ := udp_ip_wait_live (start := view) isIp ipSpec ipLive udpSpec udpLive
    rfl start.turn start.clock start.device start.tcpIdle start.tcpWritten start.udpSame
    start.lower udpReady waiting want noResolution lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows related matched
  exact ⟨control, written, frames, replay⟩

theorem udp_ethernet_link_wait_replay
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpPrepareStart (tcp := tcp) before nativeStart idleTcp networkPending)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare nativeStart.sockets.udp.udp
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (ready : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (unresolved : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Later, link))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨out.ifaceState.stack.link, out.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨control, joined, frames, matched⟩ := udp_ethernet_link_wait_live (start := view)
    rfl start.turn start.clock start.device start.tcpIdle start.tcpWritten start.udpSame
    start.lower udpReady ready unresolved lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows related matched
  exact ⟨control, written, frames, replay⟩

theorem udp_ethernet_link_refused_replay
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {why : SendRefusal} {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : Machines.Calls.MeetsRfc (StackDriven.Prepare.ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (udpLive : udpRel nativeStart.sockets.udp.udp udpLogs udpHistory)
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpPrepareStart (tcp := tcp) before nativeStart idleTcp networkPending)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare nativeStart.sockets.udp.udp
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (ready : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (refused : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Never why, link))
    (sizeBound : ipBound ≤ U32.max)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨control, joined, frames, matched⟩ := udp_ethernet_link_refused_live (start := view) ipSpec ipLive udpSpec udpLive
    rfl start.turn start.clock start.device start.tcpIdle start.tcpWritten start.udpSame
    start.lower udpReady ready refused sizeBound lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows related matched
  exact ⟨control, written, frames, replay⟩

#print axioms UdpPrepareStart.of_exact_idle_tcp
#print axioms UdpPrepareStart.of_lower_idle_tcp

#print axioms udp_ip_refused_replay

#print axioms udp_ip_link_disabled_replay

#print axioms udp_ip_wait_replay

#print axioms udp_ethernet_link_wait_replay

#print axioms udp_ethernet_link_refused_replay

end StackGlue.Poll
