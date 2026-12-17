import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.TcpRetry
import LinkLayer.Effect.Discovery.Resolving


/-! Match a returned TCP retry using the live transport and lower receipts. -/

open Aeneas Aeneas.Std Result fictionet_stack
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_link
open StackDriven.Prepare (ifacePrepare ipLayer ipTakes networkTakes linkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpTakes" =>
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple Tcp
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

private theorem tcp_retry_matches
    {start : Point} {nativeStart out : State} {went : iface.Went} {isIp : Bool}
    {stackOut : Stack R MB} {next : fictionet_layer_tcp.Tcp TM B G C O} {control : Control}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    (related : start.related) (device : nativeStart.dev = start.concrete.dev)
    (cleared : control.transportPending = .Nothing)
    (prep : if isIp then
        tx.Stack.prepare_tcp_ip Tcp nativeStart.ifaceState.stack nativeStart.sockets.tcp.host = ok (.Retry, stackOut, next)
      else tx.Stack.prepare_tcp_eth Tcp nativeStart.ifaceState.stack nativeStart.sockets.tcp.host = ok (.Retry, stackOut, next))
    (stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork,
        (joinedView { nativeStart.ifaceState with stack := stackOut }
          { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := next } } control).upper,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩))
    (lower : (networkTakes R MB).LayerInst.prepare ⟨stackOut.link, stackOut.ip, control.networkPending⟩
      start.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := next } }
  let nextJoined := joinedView ifaceOut socketsOut control
  have matched : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (.Retry, ifaceOut, nativeStart.dev, socketsOut) := by
    exact (tcp_step_retry_eq driver tcp udp isIp nativeStart.ifaceState nativeStart.sockets
      control control (joinedView nativeStart.ifaceState nativeStart.sockets control)
      now nativeStart.dev stackOut next rfl prep).1
  rcases out with ⟨state, dev, sockets⟩
  have final := Library.ok_inj (matched.symm.trans returned)
  dsimp only [EgressState.toTuple] at final
  cases final
  rw [← device]
  exact ⟨control, nextJoined, [], .retry related stagedPrep rfl lower
    rfl rfl cleared⟩

/-- IP's refusal drops the live TCP offer before resuming the lower
drain. The original joined prepare retains both preceding idle
writebacks and describes the same next network prepare. -/
theorem tcp_ip_refused_live
    {start : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {why : SendRefusal}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    (tcpSpec : Machines.Calls.MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (udpIdle : nativeStart.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare start.concrete.sockets.udp.udp
        nativeStart.ifaceState.stack.last_now = ok (none, idleUdp))
    (udpWrite : nativeStart.sockets.udp.udp =
      udp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.udp.udp idleUdp)
    (tcpSame : nativeStart.sockets.tcp.host = start.concrete.sockets.tcp.host)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (refused : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Never why, nativeStart.ifaceState.stack.ip))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨actualTcp, staged, _, actual, _, _, tcpOffers, _⟩ := tcpSpec.prepare s.last_now tcpLive
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans tcpReady))
  subst staged
  obtain ⟨next, _, unsent, _⟩ := (tcpOffers offer rfl).2.2.2.2.1 why
  obtain ⟨nativeIp, nativeEth, joinedPrep⟩ := prepare_tcp_ip_refused_after_lower Tcp Udp s
    nativeStart.sockets.tcp.host offered next start.concrete.sockets.udp.udp idleUdp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer why finalNetwork lowerOffer tcpReady udpIdle quiet refused unsent lower
  let stackOut : fictionet_stack.Stack R MB := { s with turn := .Second }
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := next } }
  let control : Control := { start.control with networkPending, transportPending := .Nothing }
  let nextJoined := joinedView ifaceOut socketsOut control
  have prior : start.joined = ⟨start.joined.lower,
      ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
    rw [related, joinedView, turn]
  have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
    rw [prior, ← clock]
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, joinedView, control, tcpSame, udpWrite] using joinedPrep
  have prep : if isIp then
      tx.Stack.prepare_tcp_ip Tcp s nativeStart.sockets.tcp.host = ok (.Retry, stackOut, next)
    else tx.Stack.prepare_tcp_eth Tcp s nativeStart.sockets.tcp.host = ok (.Retry, stackOut, next) := by
    cases isIp
    · exact nativeEth
    · exact nativeIp
  exact tcp_retry_matches related device rfl prep stagedPrep (by simpa only [← clock] using lower) returned

#print axioms tcp_ip_refused_live


/-- IP's wait defers the live TCP offer before resuming the lower drain. The original joined prepare retains both preceding idle
writebacks and describes the same next network prepare. -/
theorem tcp_ip_wait_live
    {start : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {waitingIp : StackDriven.IpState R MB}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : Machines.Calls.MeetsRfc (StackDriven.Prepare.ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (tcpSpec : Machines.Calls.MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (udpIdle : nativeStart.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare start.concrete.sockets.udp.udp
        nativeStart.ifaceState.stack.last_now = ok (none, idleUdp))
    (udpWrite : nativeStart.sockets.udp.udp =
      udp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.udp.udp idleUdp)
    (tcpSame : nativeStart.sockets.tcp.host = start.concrete.sockets.tcp.host)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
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
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨actualTcp, staged, _, actual, _, _, tcpOffers, _⟩ := tcpSpec.prepare s.last_now tcpLive
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans tcpReady))
  subst staged
  obtain ⟨next, _, deferred, _⟩ := (tcpOffers offer rfl).2.2.2.2.2
  obtain ⟨wanted, _, didWant, _⟩ := ipSpec.want s.last_now offer.requested ipLive
  have sameIp := Library.ok_inj (didWant.symm.trans want)
  subst wanted
  obtain ⟨nativeIp, nativeEth, joinedPrep⟩ := prepare_tcp_ip_wait_after_lower Tcp Udp s
    nativeStart.sockets.tcp.host offered next start.concrete.sockets.udp.udp idleUdp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer waitingIp finalNetwork lowerOffer tcpReady udpIdle quiet waiting didWant noResolution deferred lower
  let stackOut : fictionet_stack.Stack R MB := { s with ip := waitingIp, turn := .Second }
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := next } }
  let control : Control := { start.control with networkPending, transportPending := .Nothing }
  let nextJoined := joinedView ifaceOut socketsOut control
  have prior : start.joined = ⟨start.joined.lower,
      ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
    rw [related, joinedView, turn]
  have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
    rw [prior, ← clock]
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, joinedView, control, tcpSame, udpWrite] using joinedPrep
  have prep : if isIp then
      tx.Stack.prepare_tcp_ip Tcp s nativeStart.sockets.tcp.host = ok (.Retry, stackOut, next)
    else tx.Stack.prepare_tcp_eth Tcp s nativeStart.sockets.tcp.host = ok (.Retry, stackOut, next) := by
    cases isIp
    · exact nativeEth
    · exact nativeIp
  exact tcp_retry_matches related device rfl prep stagedPrep (by simpa only [← clock] using lower) returned

#print axioms tcp_ip_wait_live


/-- A Link refusal is translated to transport payload units before
the live transport drops the prepared offer. -/
theorem tcp_ethernet_link_refused_live
    {start : Point} {nativeStart out : State} {went : iface.Went}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {why : SendRefusal} {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : Machines.Calls.MeetsRfc (StackDriven.Prepare.ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (tcpSpec : Machines.Calls.MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (udpIdle : nativeStart.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare start.concrete.sockets.udp.udp
        nativeStart.ifaceState.stack.last_now = ok (none, idleUdp))
    (udpWrite : nativeStart.sockets.udp.udp =
      udp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.udp.udp idleUdp)
    (tcpSame : nativeStart.sockets.tcp.host = start.concrete.sockets.tcp.host)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (carried : Link.supports_family linkMem nativeStart.ifaceState.stack.link offer.requested.destination =
      ok true)
    (ready : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (refused : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Never why, link))
    (sizeBound : ipBound ≤ U32.max)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨actualTcp, staged, _, actual, _, _, tcpOffers, _⟩ := tcpSpec.prepare s.last_now tcpLive
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans tcpReady))
  subst staged
  obtain ⟨answer, ipOut, actualHeader, _, _, readyHeader, _⟩ := ipSpec.header offer.requested ipLive
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (actualHeader.symm.trans ready))
  have headerBound := (readyHeader header rfl).1.trans sizeBound
  obtain ⟨reported, translated⟩ : ∃ report, tx.transport_refusal why header.len = ok report := by
    cases why <;> simp only [tx.transport_refusal, lift, Std.bind_ok] <;> exact ⟨_, rfl⟩
  obtain ⟨next, _, unsent, _⟩ := (tcpOffers offer rfl).2.2.2.2.1 reported
  obtain ⟨native, joinedPrep⟩ := prepare_tcp_eth_link_refused_after_lower Tcp Udp s
    nativeStart.sockets.tcp.host offered next start.concrete.sockets.udp.udp idleUdp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header why reported link finalNetwork lowerOffer tcpReady udpIdle quiet carried ready refused headerBound translated unsent lower
  let stackOut : fictionet_stack.Stack R MB := { s with link, turn := .Second }
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := next } }
  let control : Control := { start.control with networkPending, transportPending := .Nothing }
  let nextJoined := joinedView ifaceOut socketsOut control
  have prior : start.joined = ⟨start.joined.lower,
      ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
    rw [related, joinedView, turn]
  have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
    rw [prior, ← clock]
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, joinedView, control, tcpSame, udpWrite] using joinedPrep
  exact tcp_retry_matches (isIp := false) related device rfl native stagedPrep
    (by simpa only [← clock] using lower) returned

#print axioms tcp_ethernet_link_refused_live

/-- Read the actual resolution token and both TCP writes from the
native Ethernet deferral. The resolution query itself is read-only. -/
private theorem tcp_unresolved_ethernet_receipt
    {stack next : Stack R MB} {offered after : fictionet_layer_tcp.Tcp TM B G C O}
    {tick : U64} {frame : Frame U32}
    (returned : tx.Stack.defer_tcp_eth Tcp stack offered tick frame = ok (next, after)) :
    ∃ waiting token marked,
      linkTakes.LayerInst.want stack.link tick frame = ok waiting ∧
      linkTakes.LayerInst.resolving_v6 waiting frame = ok (token, waiting) ∧
      (match (generalizing := false) token with
        | none => ok offered
        | some resolution => (tcpLayer Tcp).waiting_for_v6 offered resolution) = ok marked ∧
      (tcpLayer Tcp).deferred marked tick = ok after ∧
      next = { stack with
        link := waiting
        turn := .Second
        link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due } := by
  unfold tx.Stack.defer_tcp_eth at returned
  obtain ⟨waiting, want, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨token, resolved⟩, read, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨answer, resolving, _⟩ := LinkEffect.resolving_v6_read waiting frame
  obtain ⟨sameToken, sameLink⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans resolving))
  subst answer
  subst resolved
  obtain ⟨marked, recorded, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨cached, synced, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨deferred, wrote, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨stackEq, resultEq⟩ := Prod.mk.inj (Library.ok_inj returned)
  subst deferred
  have cache : cached = { stack with
      link := waiting
      link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due } := by
    unfold Stack.sync_link_due at synced
    by_cases earlier : waiting.due < waiting.arp_due <;>
      simp only [earlier, ↓reduceIte] at synced ⊢ <;> exact (Library.ok_inj synced).symm
  refine ⟨waiting, token, marked, want, read, recorded, wrote, ?_⟩
  exact stackEq.symm.trans (congrArg (fun state : Stack R MB => { state with turn := .Second }) cache)

private theorem tcp_prepare_ip_retry_network_write
    {before after : Stack R MB} {host updated : fictionet_layer_tcp.Tcp TM B G C O}
    (run : tx.Stack.prepare_tcp_ip Tcp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  unfold tx.Stack.prepare_tcp_ip at run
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

private theorem tcp_prepare_eth_retry_network_write
    {before after : Stack R MB} {host updated : fictionet_layer_tcp.Tcp TM B G C O}
    (run : tx.Stack.prepare_tcp_eth Tcp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  unfold tx.Stack.prepare_tcp_eth at run
  obtain ⟨⟨offer, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases offer with
  | none => cases (Library.ok_pair_inj run).1
  | some offer =>
    obtain ⟨decision, _, run⟩ := Library.bind_ok_inv run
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
        have sameLink := link_prepare_nonready_keeps_link (fun _ eq => by cases eq) linkRead
        subst written
        obtain ⟨⟨written, next⟩, deferred, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, afterEq, _⟩ := by
          simpa only [Prod.mk.injEq] using Library.ok_inj run
        subst after
        obtain ⟨_, _, _, want, _, _, _, stack⟩ := tcp_unresolved_ethernet_receipt deferred
        rw [stack]
        exact .linkWant header.requested rfl want
      | Never why =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj sent
        have sameLink := link_prepare_nonready_keeps_link (fun _ eq => by cases eq) linkRead
        subst written
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, afterEq, _⟩ := by
          simpa only [Prod.mk.injEq] using Library.ok_inj run
        subst after
        exact .unchanged rfl rfl

/-- Classify the Link and IP writes in an actual TCP retry, before the
following native lower step executes its prepare. -/
theorem tcp_step_retry_network_write
    {isIp : Bool} {before after : State}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.ifaceState now
      before.dev before.sockets = ok (.Retry, after.toTuple)) :
    TransportRetryNetworkWrite before.ifaceState.stack after.ifaceState.stack := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  cases isIp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨action, stack, host⟩, prepared, run⟩ := Library.bind_ok_inv run
    cases action with
    | None => cases (Library.ok_pair_inj run).1
    | Retry =>
      have same := congrArg (fun p => p.2.1.stack) (Library.ok_inj run)
      exact same ▸ tcp_prepare_ip_retry_network_write prepared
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
      exact same ▸ tcp_prepare_eth_retry_network_write prepared
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> cases (Library.ok_pair_inj run).1

#print axioms tcp_step_retry_network_write

/-- An Ethernet Link wait takes its retry, resolution token and TCP
writeback directly from the returned native step. -/
theorem tcp_ethernet_link_wait_live
    {start : Point} {nativeStart out : State} {went : iface.Went}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (udpIdle : nativeStart.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare start.concrete.sockets.udp.udp
        nativeStart.ifaceState.stack.last_now = ok (none, idleUdp))
    (udpWrite : nativeStart.sockets.udp.udp =
      udp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.udp.udp idleUdp)
    (tcpSame : nativeStart.sockets.tcp.host = start.concrete.sockets.tcp.host)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (carried : Link.supports_family linkMem nativeStart.ifaceState.stack.link offer.requested.destination =
      ok true)
    (ready : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (unresolved : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Later, link))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨out.ifaceState.stack.link, out.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  have actual := returned
  unfold iface.egress.InterfaceOf.tcp_step at actual
  simp only [Bool.false_eq_true, ↓reduceIte] at actual
  obtain ⟨⟨action, final, host⟩, nativePrep, actual⟩ := Library.bind_ok_inv actual
  have tcpRead : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Tcp nativeStart.sockets.tcp.host nativeStart.ifaceState.stack.last_now = _ := tcpReady
  have fastHeader : tx.Stack.tx_ip_header { nativeStart.ifaceState.stack with turn := .First } offer.requested =
      ok (.Now header) := tx_ip_header_now s offer.requested header carried ready
  have linkRead :=
    (LinkEffect.send_to_header linkMem nativeStart.ifaceState.stack.link header.requested .Later link unresolved).1
  unfold linkMem at linkRead
  have shape : tx.Stack.prepare_tcp_eth Tcp s nativeStart.sockets.tcp.host =
      (do
        let (stack, host) ← tx.Stack.defer_tcp_eth Tcp
          { s with link, turn := .First } offered s.last_now header.requested
        ok (.Retry, stack, host)) := by
    unfold s tx.Stack.prepare_tcp_eth
    simp only [tcpRead, fastHeader, linkRead, Std.bind_ok, uncurry_apply_pair]
    rfl
  rw [shape] at nativePrep
  obtain ⟨⟨stackOut, next⟩, deferredNative, inspect⟩ := Library.bind_ok_inv nativePrep
  have same := Library.ok_inj inspect
  simp only [Prod.mk.injEq] at same
  obtain ⟨actionEq, finalEq, hostEq⟩ := same
  subst action
  subst final
  subst host
  have exactStack : out.ifaceState.stack = stackOut :=
    congrArg (fun result => result.2.1.stack) (Library.ok_inj actual).symm
  obtain ⟨waiting, token, marked, want, resolving, recorded, deferred, stackEq⟩ :=
    tcp_unresolved_ethernet_receipt deferredNative
  have downstream : (networkTakes R MB).LayerInst.prepare ⟨waiting, s.ip, networkPending⟩ s.last_now =
      ok (lowerOffer, finalNetwork) := by
    rwa [exactStack, stackEq] at lower
  obtain ⟨native, joinedPrep⟩ := prepare_tcp_eth_link_wait_after_lower Tcp Udp s
    nativeStart.sockets.tcp.host offered marked next start.concrete.sockets.udp.udp idleUdp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header link waiting finalNetwork lowerOffer tcpReady udpIdle quiet carried ready unresolved want
    token resolving recorded deferred downstream
  let stackOut : Stack R MB := { s with
    link := waiting
    turn := .Second
    link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due }
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := next } }
  let control : Control := { start.control with networkPending, transportPending := .Nothing }
  let nextJoined := joinedView ifaceOut socketsOut control
  have prior : start.joined = ⟨start.joined.lower,
      ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
    rw [related, joinedView, turn]
  have stagedPrep : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (lowerOffer, ⟨finalNetwork, nextJoined.upper, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
    rw [prior, ← clock]
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, joinedView, control, tcpSame, udpWrite] using joinedPrep
  exact tcp_retry_matches (isIp := false) related device rfl native stagedPrep
    (by simpa only [← clock] using downstream) returned

#print axioms tcp_ethernet_link_wait_live

end StackGlue.Poll
