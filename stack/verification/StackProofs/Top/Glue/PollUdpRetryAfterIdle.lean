import StackProofs.Top.Glue.PollTurnIdleFrame
import StackProofs.Top.Glue.PollUdpRetryLive

/-! UDP retries on the pair's UDP turn, including the idle lower prepare
already performed by the native scheduler. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ifacePrepare ipLayer ipTakes networkTakes linkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

theorem udp_ip_refused_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went} (isIp : Bool)
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {why : SendRefusal}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (udpLive : udpRel ready.concrete.sockets.udp.udp udpLogs udpHistory)
    (rows : Machines.Storage.RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (idle : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ownTurn : ready.concrete.ifaceState.stack.turn = .Second)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (refused : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Never why, ready.concrete.ifaceState.stack.ip))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨turn, clock, dev, quiet⟩ := idle_lower_prepare_receipts beforeRelated readyRelated idle
  have skipped : ready.concrete.ifaceState.stack.turn = .First → False := by
    rw [ownTurn]
    intro first
    cases first
  obtain ⟨control, joined, frames, matched⟩ := udp_ip_refused_live (start := view)
    (idleTcp := before.concrete.sockets.tcp.host) isIp udpSpec udpLive rfl turn clock dev
    (fun first => (skipped first).elim)
    (by rw [ownTurn, socketsEq]; rfl) (congrArg (fun set => set.udp.udp) socketsEq)
    quiet udpReady refused lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows beforeRelated matched
  exact ⟨control, written, frames, replay⟩

#print axioms udp_ip_refused_after_idle_lower

/-- The disabled-family refusal consumes the already completed lower
prepare and preserves the live joined row table. -/
theorem udp_ip_link_disabled_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went} (isIp : Bool)
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (udpLive : udpRel ready.concrete.sockets.udp.udp udpLogs udpHistory)
    (rows : Machines.Storage.RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (idle : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ownTurn : ready.concrete.ifaceState.stack.turn = .Second)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (ipReady : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ready.concrete.ifaceState.stack.ip))
    (destination : LinkEffect.v6DisabledHop ready.concrete.ifaceState.stack.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop ready.concrete.ifaceState.stack.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨turn, clock, dev, quiet⟩ := idle_lower_prepare_receipts beforeRelated readyRelated idle
  have skipped : ready.concrete.ifaceState.stack.turn = .First → False := by
    rw [ownTurn]
    intro first
    cases first
  obtain ⟨control, joined, frames, matched⟩ := udp_ip_link_disabled_live (start := view)
    (idleTcp := before.concrete.sockets.tcp.host) isIp udpSpec udpLive rfl turn clock dev
    (fun first => (skipped first).elim)
    (by rw [ownTurn, socketsEq]; rfl) (congrArg (fun set => set.udp.udp) socketsEq)
    quiet udpReady ipReady destination nextHop headerBound lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows beforeRelated matched
  exact ⟨control, written, frames, replay⟩

#print axioms udp_ip_link_disabled_after_idle_lower

theorem udp_ip_wait_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went} (isIp : Bool)
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {waitingIp : StackDriven.IpState R MB}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : Machines.Calls.MeetsRfc (StackDriven.Prepare.ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (udpLive : udpRel ready.concrete.sockets.udp.udp udpLogs udpHistory)
    (rows : Machines.Storage.RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (idle : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ownTurn : ready.concrete.ifaceState.stack.turn = .Second)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (waiting : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Later, ready.concrete.ifaceState.stack.ip))
    (want : (ipLayer R MB).want ready.concrete.ifaceState.stack.ip ready.concrete.ifaceState.stack.last_now
      offer.requested = ok waitingIp)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6
      ⟨ready.concrete.ifaceState.stack.link, waitingIp, ready.control.networkPending⟩ offer.requested =
        ok (none, ⟨ready.concrete.ifaceState.stack.link, waitingIp, ready.control.networkPending⟩))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨ready.concrete.ifaceState.stack.link, waitingIp, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨turn, clock, dev, quiet⟩ := idle_lower_prepare_receipts beforeRelated readyRelated idle
  have skipped : ready.concrete.ifaceState.stack.turn = .First → False := by
    rw [ownTurn]
    intro first
    cases first
  obtain ⟨control, joined, frames, matched⟩ := udp_ip_wait_live (start := view)
    (idleTcp := before.concrete.sockets.tcp.host) isIp ipSpec ipLive udpSpec udpLive rfl turn clock dev
    (fun first => (skipped first).elim)
    (by rw [ownTurn, socketsEq]; rfl) (congrArg (fun set => set.udp.udp) socketsEq)
    quiet udpReady waiting want noResolution lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows beforeRelated matched
  exact ⟨control, written, frames, replay⟩

#print axioms udp_ip_wait_after_idle_lower

theorem udp_ethernet_link_wait_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    (rows : Machines.Storage.RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (idle : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ownTurn : ready.concrete.ifaceState.stack.turn = .Second)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (readyIp : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ready.concrete.ifaceState.stack.ip))
    (unresolved : Link.prepare_header linkMem ready.concrete.ifaceState.stack.link header.requested =
      ok (.Later, link))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨out.ifaceState.stack.link, out.ifaceState.stack.ip, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨turn, clock, dev, quiet⟩ := idle_lower_prepare_receipts beforeRelated readyRelated idle
  have skipped : ready.concrete.ifaceState.stack.turn = .First → False := by
    rw [ownTurn]
    intro first
    cases first
  obtain ⟨control, joined, frames, matched⟩ := udp_ethernet_link_wait_live (start := view)
    (idleTcp := before.concrete.sockets.tcp.host) rfl turn clock dev
    (fun first => (skipped first).elim)
    (by rw [ownTurn, socketsEq]; rfl) (congrArg (fun set => set.udp.udp) socketsEq)
    quiet udpReady readyIp unresolved lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows beforeRelated matched
  exact ⟨control, written, frames, replay⟩

#print axioms udp_ethernet_link_wait_after_idle_lower

theorem udp_ethernet_link_refused_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {why : SendRefusal} {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : Machines.Calls.MeetsRfc (StackDriven.Prepare.ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (udpLive : udpRel ready.concrete.sockets.udp.udp udpLogs udpHistory)
    (rows : Machines.Storage.RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (idle : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ownTurn : ready.concrete.ifaceState.stack.turn = .Second)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (readyIp : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ready.concrete.ifaceState.stack.ip))
    (refused : Link.prepare_header linkMem ready.concrete.ifaceState.stack.link header.requested =
      ok (.Never why, link))
    (sizeBound : ipBound ≤ U32.max)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨link, ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨turn, clock, dev, quiet⟩ := idle_lower_prepare_receipts beforeRelated readyRelated idle
  have skipped : ready.concrete.ifaceState.stack.turn = .First → False := by
    rw [ownTurn]
    intro first
    cases first
  obtain ⟨control, joined, frames, matched⟩ := udp_ethernet_link_refused_live (start := view)
    (idleTcp := before.concrete.sockets.tcp.host) ipSpec ipLive udpSpec udpLive rfl turn clock dev
    (fun first => (skipped first).elim)
    (by rw [ownTurn, socketsEq]; rfl) (congrArg (fun set => set.udp.udp) socketsEq)
    quiet udpReady readyIp refused sizeBound lower returned
  obtain ⟨written, replay⟩ := replay_turn_step_from_exact rows beforeRelated matched
  exact ⟨control, written, frames, replay⟩

#print axioms udp_ethernet_link_refused_after_idle_lower

end StackGlue.Poll
