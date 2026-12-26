import LinkLayer.Top.HeaderWaits
import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollUdpFallback
import StackProofs.Top.Glue.PollUdpStepDecision
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.DeferUdpEth
import LinkLayer.Effect.Discovery.Resolving

/-! Match a returned UDP retry using the live transport and lower receipts. -/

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
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

private theorem udp_retry_matches
    {start : Point} {nativeStart out : State} {went : iface.Went} {isIp : Bool}
    {stackOut : Stack R MB} {next : fictionet_layer_udp.Udp UM U P Rows Addr} {control : Control}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    (related : start.related) (device : nativeStart.dev = start.concrete.dev)
    (cleared : control.transportPending = .Nothing)
    (prep : if isIp then
        tx.Stack.prepare_udp_ip Udp nativeStart.ifaceState.stack nativeStart.sockets.udp.udp = ok (.Retry, stackOut, next)
      else tx.Stack.prepare_udp_eth Udp nativeStart.ifaceState.stack nativeStart.sockets.udp.udp = ok (.Retry, stackOut, next))
    (stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork,
        (joinedView { nativeStart.ifaceState with stack := stackOut }
          { nativeStart.sockets with udp := { nativeStart.sockets.udp with udp := next } } control).upper,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩))
    (lower : (networkTakes R MB).LayerInst.prepare ⟨stackOut.link, stackOut.ip, control.networkPending⟩
      start.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with udp := { nativeStart.sockets.udp with udp := next } }
  let nextJoined := joinedView ifaceOut socketsOut control
  have matched : iface.egress.InterfaceOf.udp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (.Retry, ifaceOut, nativeStart.dev, socketsOut) := by
    exact (udp_step_retry_eq driver tcp udp isIp nativeStart.ifaceState nativeStart.sockets
      control control (joinedView nativeStart.ifaceState nativeStart.sockets control)
      now nativeStart.dev stackOut next rfl prep).1
  rcases out with ⟨state, dev, sockets⟩
  have final := Library.ok_inj (matched.symm.trans returned)
  dsimp only [EgressState.toTuple] at final
  cases final
  rw [← device]
  exact ⟨control, nextJoined, [], .retry related stagedPrep rfl lower
    rfl rfl cleared⟩

/-- IP's refusal drops the live UDP offer before resuming the lower
drain. The original joined prepare retains both preceding idle
writebacks and describes the same next network prepare. -/
theorem udp_ip_refused_live
    {start : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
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
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (tcpIdle : nativeStart.ifaceState.stack.turn = .First →
      (tcpLayer Tcp).prepare start.concrete.sockets.tcp.host
        nativeStart.ifaceState.stack.last_now = ok (none, idleTcp))
    (tcpWrite : nativeStart.sockets.tcp.host =
      tcp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.tcp.host idleTcp)
    (udpSame : nativeStart.sockets.udp.udp = start.concrete.sockets.udp.udp)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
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
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨actualUdp, staged, _, actual, _, _, udpOffers, _⟩ := udpSpec.prepare s.last_now udpLive
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans udpReady))
  subst staged
  obtain ⟨next, _, unsent, _⟩ := (udpOffers offer rfl).2.2.2.2.1 why
  obtain ⟨nativeIp, nativeEth, joinedPrep⟩ := prepare_udp_ip_refused_after_lower Tcp Udp s
    start.concrete.sockets.tcp.host idleTcp nativeStart.sockets.udp.udp offered next
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer why finalNetwork lowerOffer udpReady tcpIdle quiet refused unsent lower
  let stackOut : fictionet_stack.Stack R MB := { s with turn := .First }
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with udp := { nativeStart.sockets.udp with udp := next } }
  let control : Control := { start.control with networkPending, transportPending := .Nothing }
  let nextJoined := joinedView ifaceOut socketsOut control
  have prior : start.joined = ⟨start.joined.lower,
      ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
    rw [related, joinedView, turn]
  have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
    rw [prior, ← clock]
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, joinedView, control, udpSame, tcpWrite] using joinedPrep
  have prep : if isIp then
      tx.Stack.prepare_udp_ip Udp s nativeStart.sockets.udp.udp = ok (.Retry, stackOut, next)
    else tx.Stack.prepare_udp_eth Udp s nativeStart.sockets.udp.udp = ok (.Retry, stackOut, next) := by
    cases isIp
    · exact nativeEth
    · exact nativeIp
  exact udp_retry_matches related device rfl prep stagedPrep (by simpa only [← clock] using lower) returned


/-- The native family check and the joined link refusal return the same
local-network error for a prepared UDP datagram. -/
theorem udp_ip_link_disabled_live
    {start : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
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
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (tcpIdle : nativeStart.ifaceState.stack.turn = .First →
      (tcpLayer Tcp).prepare start.concrete.sockets.tcp.host
        nativeStart.ifaceState.stack.last_now = ok (none, idleTcp))
    (tcpWrite : nativeStart.sockets.tcp.host =
      tcp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.tcp.host idleTcp)
    (udpSame : nativeStart.sockets.udp.udp = start.concrete.sockets.udp.udp)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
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
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨actualUdp, staged, _, actual, _, _, udpOffers, _⟩ := udpSpec.prepare s.last_now udpLive
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans udpReady))
  subst staged
  obtain ⟨next, _, unsent, _⟩ := (udpOffers offer rfl).2.2.2.2.1 .LocalNetwork
  obtain ⟨nativeIp, nativeEth, joinedPrep⟩ := prepare_udp_ip_link_disabled_after_lower Tcp Udp s
    start.concrete.sockets.tcp.host idleTcp nativeStart.sockets.udp.udp offered next
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header finalNetwork lowerOffer udpReady tcpIdle quiet ipReady destination nextHop headerBound unsent lower
  let stackOut : fictionet_stack.Stack R MB := { s with turn := .First }
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with udp := { nativeStart.sockets.udp with udp := next } }
  let control : Control := { start.control with networkPending, transportPending := .Nothing }
  let nextJoined := joinedView ifaceOut socketsOut control
  have prior : start.joined = ⟨start.joined.lower,
      ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
    rw [related, joinedView, turn]
  have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
    rw [prior, ← clock]
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, joinedView, control, udpSame, tcpWrite] using joinedPrep
  have prep : if isIp then
      tx.Stack.prepare_udp_ip Udp s nativeStart.sockets.udp.udp = ok (.Retry, stackOut, next)
    else tx.Stack.prepare_udp_eth Udp s nativeStart.sockets.udp.udp = ok (.Retry, stackOut, next) := by
    cases isIp
    · exact nativeEth
    · exact nativeIp
  exact udp_retry_matches related device rfl prep stagedPrep (by simpa only [← clock] using lower) returned


/-- IP's wait defers the live UDP offer before resuming the lower drain. The original joined prepare retains both preceding idle
writebacks and describes the same next network prepare. -/
theorem udp_ip_wait_live
    {start : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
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
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (tcpIdle : nativeStart.ifaceState.stack.turn = .First →
      (tcpLayer Tcp).prepare start.concrete.sockets.tcp.host
        nativeStart.ifaceState.stack.last_now = ok (none, idleTcp))
    (tcpWrite : nativeStart.sockets.tcp.host =
      tcp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.tcp.host idleTcp)
    (udpSame : nativeStart.sockets.udp.udp = start.concrete.sockets.udp.udp)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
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
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨actualUdp, staged, _, actual, _, _, udpOffers, _⟩ := udpSpec.prepare s.last_now udpLive
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans udpReady))
  subst staged
  obtain ⟨next, _, deferred, _⟩ := (udpOffers offer rfl).2.2.2.2.2
  obtain ⟨wanted, _, didWant, _⟩ := ipSpec.want s.last_now offer.requested ipLive
  have sameIp := Library.ok_inj (didWant.symm.trans want)
  subst wanted
  obtain ⟨nativeIp, nativeEth, joinedPrep⟩ := prepare_udp_ip_wait_after_lower Tcp Udp s
    start.concrete.sockets.tcp.host idleTcp nativeStart.sockets.udp.udp offered next
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer waitingIp finalNetwork lowerOffer udpReady tcpIdle quiet waiting didWant noResolution deferred lower
  let stackOut : fictionet_stack.Stack R MB := { s with ip := waitingIp, turn := .First }
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with udp := { nativeStart.sockets.udp with udp := next } }
  let control : Control := { start.control with networkPending, transportPending := .Nothing }
  let nextJoined := joinedView ifaceOut socketsOut control
  have prior : start.joined = ⟨start.joined.lower,
      ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
    rw [related, joinedView, turn]
  have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
    rw [prior, ← clock]
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, joinedView, control, udpSame, tcpWrite] using joinedPrep
  have prep : if isIp then
      tx.Stack.prepare_udp_ip Udp s nativeStart.sockets.udp.udp = ok (.Retry, stackOut, next)
    else tx.Stack.prepare_udp_eth Udp s nativeStart.sockets.udp.udp = ok (.Retry, stackOut, next) := by
    cases isIp
    · exact nativeEth
    · exact nativeIp
  exact udp_retry_matches related device rfl prep stagedPrep (by simpa only [← clock] using lower) returned


/-- Read the actual lookup outcome, resolution token and both UDP writes from
the native Ethernet deferral. The resolution query itself is read-only. -/
private theorem udp_unresolved_ethernet_receipt
    {stack next : Stack R MB} {offered after : fictionet_layer_udp.Udp UM U P Rows Addr}
    {tick : U64} {frame : Frame U32}
    (returned : tx.Stack.prepare_udp_unresolved_eth Udp stack offered tick frame = ok (next, after)) :
    ∃ asked token marked,
      StackEffect.Tx.ask stack tick frame = ok asked ∧
      linkTakes.LayerInst.resolving_v6 asked.link frame = ok (token, asked.link) ∧
      (match (generalizing := false) token with
        | none => ok offered
        | some resolution => (udpLayer Udp).waiting_for_v6 offered resolution) = ok marked ∧
      (udpLayer Udp).deferred marked tick = ok after ∧
      next = lookupWaitState asked .First := by
  cases StackEffect.Tx.DeferUdpEth.of_run returned with
  | @waits asked _ token marked synced _ asks read recorded sync wrote =>
    obtain ⟨answer, resolving, _⟩ := LinkEffect.resolving_v6_read asked.link frame
    obtain ⟨sameToken, sameLink⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans resolving))
    subst answer
    subst sameLink
    have sameAsked : ({ asked with link := asked.link } : Stack R MB) = asked := by cases asked; rfl
    rw [sameAsked] at sync
    have cache : synced = { asked with
        link_due := if asked.link.due < asked.link.arp_due then asked.link.due else asked.link.arp_due } := by
      rw [StackEffect.sync_link_due_eq] at sync
      by_cases earlier : asked.link.due < asked.link.arp_due <;>
        simp only [earlier, ↓reduceIte] at sync ⊢ <;> exact (Library.ok_inj sync).symm
    subst cache
    exact ⟨asked, token, marked, asks, read, recorded, wrote, rfl⟩

private theorem udp_prepare_ip_retry_network_write
    {before after : Stack R MB} {host updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    (run : tx.Stack.prepare_udp_ip Udp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  unfold tx.Stack.prepare_udp_ip at run
  obtain ⟨⟨offer, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases offer with
  | none => cases (Library.ok_pair_inj run).1
  | some offer =>
    obtain ⟨decision, _, run⟩ := Library.bind_ok_inv run
    cases decision with
    | Now header =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
    | Later =>
      obtain ⟨waiting, want, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, afterEq, _⟩ := by
        simpa only [Prod.mk.injEq] using Library.ok_inj run
      subst after
      exact .ipWant offer.requested rfl (show _ = ok waiting from want)
    | Never why =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, afterEq, _⟩ := by
        simpa only [Prod.mk.injEq] using Library.ok_inj run
      subst after
      exact .unchanged rfl rfl

private theorem udp_prepare_eth_unit_retry_network_write
    {before after : Stack R MB} {host updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)}
    (run : tx.Stack.prepare_udp_eth_unit Udp { before with turn := .Second }
      host before.last_now offer = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  unfold tx.Stack.prepare_udp_eth_unit at run
  obtain ⟨⟨decision, ip⟩, ipRead, run⟩ := Library.bind_ok_inv run
  have sameIp := udp_ip_header_keeps_state (s := before.ip) ipRead
  subst ip
  cases decision with
  | Later =>
    obtain ⟨waiting, want, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, afterEq, _⟩ := by
      simpa only [Prod.mk.injEq] using Library.ok_inj run
    subst after
    exact .ipWant offer.requested rfl (show _ = ok waiting from want)
  | Never why =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, afterEq, _⟩ := by
      simpa only [Prod.mk.injEq] using Library.ok_inj run
    subst after
    exact .unchanged rfl rfl
  | Now header =>
    obtain ⟨⟨sending, link⟩, sent, run⟩ := Library.bind_ok_inv run
    unfold Link.send_to at sent
    obtain ⟨⟨linkAnswer, written⟩, linkRead, sent⟩ := Library.bind_ok_inv sent
    cases linkAnswer with
    | Now header =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj sent
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run <;> cases (Library.ok_pair_inj run).1
    | Later =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj sent
      have sameLink := LinkLayerTop.prepare_header_waits (fun _ eq => by cases eq) linkRead
      subst written
      obtain ⟨⟨written, next⟩, deferred, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, afterEq, _⟩ := by
        simpa only [Prod.mk.injEq] using Library.ok_inj run
      subst after
      obtain ⟨asked, _, _, asks, _, _, _, stack⟩ := udp_unresolved_ethernet_receipt deferred
      rw [stack]
      rcases StackEffect.Tx.ask_ran asks with ⟨_, want, rfl⟩ | rfl
      · exact .linkWant header.requested rfl want
      · exact .unchanged rfl rfl
    | Never why =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj sent
      have sameLink := LinkLayerTop.prepare_header_waits (fun _ eq => by cases eq) linkRead
      subst written
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, afterEq, _⟩ := by
        simpa only [Prod.mk.injEq] using Library.ok_inj run
      subst after
      exact .unchanged rfl rfl

/-- Classify the Link and IP writes in an actual UDP retry, before the
following native lower step executes its prepare. -/
theorem udp_step_retry_network_write
    {isIp : Bool} {before after : State}
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.ifaceState now
      before.dev before.sockets = ok (.Retry, after.toTuple)) :
    TransportRetryNetworkWrite before.ifaceState.stack after.ifaceState.stack := by
  unfold iface.egress.InterfaceOf.udp_step at run
  cases isIp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨action, stack, host⟩, prepared, run⟩ := Library.bind_ok_inv run
    cases action with
    | None => cases (Library.ok_pair_inj run).1
    | Retry =>
      have same := congrArg (fun p => p.2.1.stack) (Library.ok_inj run)
      exact same ▸ udp_prepare_ip_retry_network_write prepared
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> cases (Library.ok_pair_inj run).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨action, stack, host⟩, prepared, run⟩ := Library.bind_ok_inv run
    cases action with
    | None => cases (Library.ok_pair_inj run).1
    | Retry =>
      have same := congrArg (fun p => p.2.1.stack) (Library.ok_inj run)
      unfold tx.Stack.prepare_udp_eth at prepared
      obtain ⟨⟨offer, host⟩, _, prepared⟩ := Library.bind_ok_inv prepared
      cases offer with
      | none => cases (Library.ok_pair_inj prepared).1
      | some offer => exact same ▸ udp_prepare_eth_unit_retry_network_write prepared
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> cases (Library.ok_pair_inj run).1


/-- Recover the exact native Link wait subroutine and its writeback. -/
theorem udp_ethernet_link_wait_run
    {nativeStart out : State} {went : iface.Went}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {link : StackDriven.LinkState}
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare nativeStart.sockets.udp.udp
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (ready : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (unresolved : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Later, link))
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    tx.Stack.prepare_udp_unresolved_eth Udp
      { nativeStart.ifaceState.stack with link, turn := .Second } offered
      nativeStart.ifaceState.stack.last_now header.requested =
        ok (out.ifaceState.stack, out.sockets.udp.udp) := by
  let s := nativeStart.ifaceState.stack
  have actual := returned
  unfold iface.egress.InterfaceOf.udp_step at actual
  simp only [Bool.false_eq_true, ↓reduceIte] at actual
  obtain ⟨⟨action, final, host⟩, nativePrep, actual⟩ := Library.bind_ok_inv actual
  have udpRead : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    Udp nativeStart.sockets.udp.udp nativeStart.ifaceState.stack.last_now = _ := udpReady
  have ipRead : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) nativeStart.ifaceState.stack.ip offer.requested = _ := ready
  have linkRead :=
    (LinkEffect.send_to_header linkMem nativeStart.ifaceState.stack.link header.requested .Later link unresolved).1
  unfold ipMem at ipRead
  unfold linkMem at linkRead
  have shape : tx.Stack.prepare_udp_eth Udp s nativeStart.sockets.udp.udp =
      (do
        let (stack, host) ← tx.Stack.prepare_udp_unresolved_eth Udp
          { s with link, turn := .Second } offered s.last_now header.requested
        ok (.Retry, stack, host)) := by
    unfold s tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
    simp only [udpRead, ipRead, linkRead, Std.bind_ok, uncurry_apply_pair]
    rfl
  rw [shape] at nativePrep
  obtain ⟨⟨stackOut, next⟩, deferredNative, inspect⟩ := Library.bind_ok_inv nativePrep
  have same := Library.ok_inj inspect
  simp only [Prod.mk.injEq] at same
  obtain ⟨actionEq, finalEq, hostEq⟩ := same
  subst action
  subst final
  subst host
  have stackEq : out.ifaceState.stack = stackOut :=
    congrArg (fun result => result.2.1.stack) (Library.ok_inj actual).symm
  have udpEq : out.sockets.udp.udp = next :=
    congrArg (fun result => result.2.2.2.udp.udp) (Library.ok_inj actual).symm
  rwa [stackEq, udpEq]

/-- The lower state reached during a native Ethernet retry is either the Link
state returned by its actual want or the unchanged Link state with the lookup
put off, and always the unchanged IP state. -/
theorem udp_ethernet_link_wait_wants
    {nativeStart out : State} {went : iface.Went}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {link : StackDriven.LinkState}
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare nativeStart.sockets.udp.udp
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (ready : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (unresolved : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Later, link))
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    (linkTakes.LayerInst.want link nativeStart.ifaceState.stack.last_now header.requested =
      ok out.ifaceState.stack.link ∨
     out.ifaceState.stack.link = link ∧
     tx.Stack.lookups_next out.ifaceState.stack = ok (true, { out.ifaceState.stack with lookups := .Now })) ∧
    out.ifaceState.stack.ip = nativeStart.ifaceState.stack.ip := by
  obtain ⟨asked, _, _, asks, _, _, _, stack⟩ :=
    udp_unresolved_ethernet_receipt (udp_ethernet_link_wait_run udpReady ready unresolved returned)
  rw [stack]
  rcases ask_lookup_wait .First unresolved asks with ⟨want, wrote⟩ | ⟨wrote, nextPass⟩
  · exact ⟨.inl want, by rw [wrote]; rfl⟩
  · have sameLink := LinkLayerTop.prepare_header_waits (fun _ eq => by cases eq) unresolved
    exact ⟨.inr ⟨by rw [wrote, sameLink]; rfl, nextPass⟩, by rw [wrote]; rfl⟩

/-- A native Ethernet UDP step put its link lookup off so other output goes
first: Link and IP stayed in place, only UDP's deferral ran, and the lookups
will take their turn next. -/
structure UdpLookupPutOff (start : Point) (nativeStart out : State) (went : iface.Went) : Prop where
  retry : went = .Retry
  dev : out.dev = start.concrete.dev
  ifaceState : out.ifaceState =
    { nativeStart.ifaceState with
      stack := lookupWaitState { nativeStart.ifaceState.stack with turn := .Second, lookups := .PutOff } .First }
  sockets : out.sockets =
    { nativeStart.sockets with udp := { nativeStart.sockets.udp with udp := out.sockets.udp.udp } }
  deferred : ∃ offer offered header token marked,
    (StackDriven.udpTakes Udp).LayerInst.prepare nativeStart.sockets.udp.udp
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered) ∧
    (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip) ∧
    linkTakes.LayerInst.resolving_v6 nativeStart.ifaceState.stack.link header.requested =
      ok (token, nativeStart.ifaceState.stack.link) ∧
    (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (udpLayer Udp).waiting_for_v6 offered resolution) = ok marked ∧
    (udpLayer Udp).deferred marked nativeStart.ifaceState.stack.last_now = ok out.sockets.udp.udp
  nextPass : tx.Stack.lookups_next out.ifaceState.stack = ok (true, { out.ifaceState.stack with lookups := .Now })

/-- An Ethernet Link wait either takes its retry, resolution token and UDP
writeback directly from the returned native step, or puts the lookup off with
only the UDP deferral on the record. -/
theorem udp_ethernet_link_wait_live
    {start : Point} {nativeStart out : State} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offered : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (tcpIdle : nativeStart.ifaceState.stack.turn = .First →
      (tcpLayer Tcp).prepare start.concrete.sockets.tcp.host
        nativeStart.ifaceState.stack.last_now = ok (none, idleTcp))
    (tcpWrite : nativeStart.sockets.tcp.host =
      tcp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.tcp.host idleTcp)
    (udpSame : nativeStart.sockets.udp.udp = start.concrete.sockets.udp.udp)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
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
    (∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined) ∨
    UdpLookupPutOff (udp := udp) start nativeStart out went := by
  let s := nativeStart.ifaceState.stack
  have deferredNative := udp_ethernet_link_wait_run udpReady ready unresolved returned
  obtain ⟨asked, token, marked, asks, resolving, recorded, deferred, stackEq⟩ :=
    udp_unresolved_ethernet_receipt deferredNative
  have askedIp : asked.ip = s.ip := by
    have h := congrArg Stack.ip (StackEffect.Tx.ask_frame asks); exact h
  have downstream : (networkTakes R MB).LayerInst.prepare ⟨asked.link, s.ip, networkPending⟩ s.last_now =
      ok (lowerOffer, finalNetwork) := by
    rw [stackEq] at lower
    simpa only [lookupWaitState, askedIp] using lower
  obtain ⟨native, outcome⟩ := prepare_udp_eth_link_wait_after_lower Tcp Udp s
    start.concrete.sockets.tcp.host idleTcp nativeStart.sockets.udp.udp offered marked out.sockets.udp.udp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header link finalNetwork asked lowerOffer udpReady tcpIdle quiet ready unresolved asks
    token resolving recorded deferred downstream
  let stackOut : Stack R MB := lookupWaitState asked .First
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with udp := { nativeStart.sockets.udp with udp := out.sockets.udp.udp } }
  rcases outcome with ⟨_, _, joinedPrep⟩ | ⟨wrote, nextPass⟩
  · let control : Control := { start.control with networkPending, transportPending := .Nothing }
    let nextJoined := joinedView ifaceOut socketsOut control
    have prior : start.joined = ⟨start.joined.lower,
        ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
          fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
      rw [related, joinedView, turn]
    have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
        ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
      rw [prior, ← clock]
      simpa only [nextJoined, ifaceOut, socketsOut, stackOut, lookupWaitState, joinedView, control, udpSame, tcpWrite] using joinedPrep
    exact .inl (udp_retry_matches (isIp := false) related device rfl native stagedPrep
      (by simpa only [← clock, lookupWaitState, askedIp] using downstream) returned)
  · have matched : iface.egress.InterfaceOf.udp_step false driver tcp udp nativeStart.ifaceState now
        nativeStart.dev nativeStart.sockets = ok (.Retry, ifaceOut, nativeStart.dev, socketsOut) :=
      (udp_step_retry_eq driver tcp udp false nativeStart.ifaceState nativeStart.sockets
        start.control start.control (joinedView nativeStart.ifaceState nativeStart.sockets start.control)
        now nativeStart.dev stackOut out.sockets.udp.udp rfl native).1
    have final := Library.ok_inj (matched.symm.trans returned)
    dsimp only [EgressState.toTuple] at final
    obtain ⟨hWent, hState, hDev, hSockets⟩ :
        .Retry = went ∧ ifaceOut = out.ifaceState ∧ nativeStart.dev = out.dev ∧ socketsOut = out.sockets := by
      simpa [Prod.mk.injEq] using final
    refine .inr ⟨hWent.symm, hDev.symm.trans device, ?_, hSockets.symm,
      ⟨offer, offered, header, token, marked, udpReady, ready, by simpa only [wrote] using resolving,
        recorded, deferred⟩, ?_⟩
    · rw [← hState]; simp only [ifaceOut, stackOut, wrote]; rfl
    · rw [← hState]; simpa only [ifaceOut, stackOut] using nextPass


/-- A Link refusal is translated to transport payload units before
the live transport drops the prepared offer. -/
theorem udp_ethernet_link_refused_live
    {start : Point} {nativeStart out : State} {went : iface.Went}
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
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (tcpIdle : nativeStart.ifaceState.stack.turn = .First →
      (tcpLayer Tcp).prepare start.concrete.sockets.tcp.host
        nativeStart.ifaceState.stack.last_now = ok (none, idleTcp))
    (tcpWrite : nativeStart.sockets.tcp.host =
      tcp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.tcp.host idleTcp)
    (udpSame : nativeStart.sockets.udp.udp = start.concrete.sockets.udp.udp)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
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
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨actualUdp, staged, _, actual, _, _, udpOffers, _⟩ := udpSpec.prepare s.last_now udpLive
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans udpReady))
  subst staged
  obtain ⟨answer, ipOut, actualHeader, _, _, readyHeader, _⟩ := ipSpec.header offer.requested ipLive
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (actualHeader.symm.trans ready))
  have headerBound := (readyHeader header rfl).1.trans sizeBound
  obtain ⟨reported, translated⟩ : ∃ report, tx.transport_refusal why header.len = ok report := by
    cases why <;> simp only [tx.transport_refusal, lift, Std.bind_ok] <;> exact ⟨_, rfl⟩
  obtain ⟨next, _, unsent, _⟩ := (udpOffers offer rfl).2.2.2.2.1 reported
  obtain ⟨native, joinedPrep⟩ := prepare_udp_eth_link_refused_after_lower Tcp Udp s
    start.concrete.sockets.tcp.host idleTcp nativeStart.sockets.udp.udp offered next
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header why reported link finalNetwork lowerOffer udpReady tcpIdle quiet ready refused headerBound translated unsent lower
  let stackOut : fictionet_stack.Stack R MB := { s with link, turn := .First }
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with udp := { nativeStart.sockets.udp with udp := next } }
  let control : Control := { start.control with networkPending, transportPending := .Nothing }
  let nextJoined := joinedView ifaceOut socketsOut control
  have prior : start.joined = ⟨start.joined.lower,
      ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
    rw [related, joinedView, turn]
  have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
    rw [prior, ← clock]
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, joinedView, control, udpSame, tcpWrite] using joinedPrep
  exact udp_retry_matches (isIp := false) related device rfl native stagedPrep
    (by simpa only [← clock] using lower) returned


end StackGlue.Poll
