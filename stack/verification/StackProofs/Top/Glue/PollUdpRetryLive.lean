import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollUdpFallback

/-! Match a returned UDP retry using the live transport and lower receipts. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ifacePrepare ipLayer ipTakes networkTakes)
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

#print axioms udp_ip_refused_live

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

#print axioms udp_ip_wait_live

end StackGlue.Poll
