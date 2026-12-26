import LinkLayer.Top.HeaderWaits
import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.TcpRetry
import LinkLayer.Effect.Discovery.Resolving
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Stack.SyncLinkDue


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
theorem tcp_defer_eth_operations
    {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {stack next : Stack R MB} {offered after : fictionet_layer_tcp.Tcp TM B G C O}
    {tick : U64} {frame : Frame U32}
    (returned : tx.Stack.defer_tcp_eth mem stack offered tick frame = ok (next, after)) :
    ∃ asked token marked,
      StackEffect.Tx.ask stack tick frame = ok asked ∧
      linkTakes.LayerInst.resolving_v6 asked.link frame = ok (token, asked.link) ∧
      (match (generalizing := false) token with
        | none => ok offered
        | some resolution => (tcpLayer mem).waiting_for_v6 offered resolution) = ok marked ∧
      (tcpLayer mem).deferred marked tick = ok after ∧
      next = lookupWaitState asked .Second := by
  cases StackEffect.Tx.DeferTcpEth.of_run returned with
  | @waits _ _ token marked _ _ asks read recorded synced wrote =>
    obtain ⟨_, resolving, _⟩ := LinkEffect.resolving_v6_read _ frame
    cases Library.ok_inj (read.symm.trans resolving)
    cases Library.ok_inj ((StackEffect.sync_link_due_run _).symm.trans synced)
    exact ⟨_, token, marked, asks, read, recorded, wrote, rfl⟩

/-- A next hop that is not ready leaves the link as it was. -/
theorem link_send_to_later {link after : StackDriven.LinkState} {request : Frame U32}
    (ran : Link.send_to linkMem link request = ok (.Later, after)) :
    after = link ∧ Link.prepare_header linkMem link request = ok (.Later, link) := by
  unfold Link.send_to at ran
  obtain ⟨⟨answer, written⟩, read, ran⟩ := Library.bind_ok_inv ran
  cases answer <;> cases (Library.ok_pair_inj ran).1
  obtain rfl := (Library.ok_pair_inj ran).2
  obtain rfl := LinkLayerTop.prepare_header_waits (fun _ eq => by cases eq) read
  exact ⟨rfl, read⟩

/-- A next hop the link can never reach leaves the link as it was. -/
theorem link_send_to_never {link after : StackDriven.LinkState} {request : Frame U32} {why : SendRefusal}
    (ran : Link.send_to linkMem link request = ok (.Never why, after)) :
    after = link ∧ Link.prepare_header linkMem link request = ok (.Never why, link) := by
  unfold Link.send_to at ran
  obtain ⟨⟨answer, written⟩, read, ran⟩ := Library.bind_ok_inv ran
  cases answer <;> cases (Library.ok_pair_inj ran).1
  obtain rfl := (Library.ok_pair_inj ran).2
  obtain rfl := LinkLayerTop.prepare_header_waits (fun _ eq => by cases eq) read
  exact ⟨rfl, read⟩

private theorem tcp_prepare_ip_retry_network_write
    {before after : Stack R MB} {host updated : fictionet_layer_tcp.Tcp TM B G C O}
    (run : tx.Stack.prepare_tcp_ip Tcp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  cases StackEffect.Tx.PrepareTcpIp.of_run run with
  | later _ _ asked _ => exact .ipWant _ rfl asked
  | never _ _ _ => exact .unchanged rfl rfl

private theorem tcp_prepare_eth_retry_network_write
    {before after : Stack R MB} {host updated : fictionet_layer_tcp.Tcp TM B G C O}
    (run : tx.Stack.prepare_tcp_eth Tcp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  cases StackEffect.Tx.PrepareTcpEth.of_run run with
  | later _ _ asked _ => exact .ipWant _ rfl asked
  | never _ _ _ => exact .unchanged rfl rfl
  | unresolved _ _ hop waits =>
    obtain ⟨rfl, _⟩ := link_send_to_later hop
    obtain ⟨_, _, _, asks, _, _, _, rfl⟩ := tcp_defer_eth_operations waits.run
    rcases StackEffect.Tx.ask_ran asks with ⟨_, want, rfl⟩ | rfl
    · exact .linkWant _ rfl want
    · exact .unchanged rfl rfl
  | refused _ _ hop _ _ =>
    obtain ⟨rfl, _⟩ := link_send_to_never hop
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

/-- A lookup put off is a native transport retry with no Link or IP operation. -/
structure TcpLookupPutOff (memory : sockets.TcpMemory TM TE B G C O)
    (before after : State) (went : iface.Went) : Prop where
  retry : went = .Retry
  device : after.dev = before.dev
  stack : after.ifaceState.stack =
    lookupWaitState { before.ifaceState.stack with lookups := .PutOff } .Second
  transport : ∃ offer offered token marked,
    (tcpLayer memory.fictionet_layer_tcpmemoryMemoryInst).prepare before.sockets.tcp.host before.ifaceState.stack.last_now =
      ok (some offer, offered) ∧
    (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (tcpLayer memory.fictionet_layer_tcpmemoryMemoryInst).waiting_for_v6 offered resolution) = ok marked ∧
    (tcpLayer memory.fictionet_layer_tcpmemoryMemoryInst).deferred marked before.ifaceState.stack.last_now = ok after.sockets.tcp.host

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
    (∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined) ∨ TcpLookupPutOff tcp nativeStart out went := by
  let s := nativeStart.ifaceState.stack
  have actual := returned
  unfold iface.egress.InterfaceOf.tcp_step at actual
  simp only [Bool.false_eq_true, ↓reduceIte] at actual
  obtain ⟨⟨action, final, next⟩, nativePrep, actual⟩ := Library.bind_ok_inv actual
  have tcpRead : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Tcp nativeStart.sockets.tcp.host nativeStart.ifaceState.stack.last_now = _ := tcpReady
  have fastHeader : tx.Stack.tx_ip_header { nativeStart.ifaceState.stack with turn := .First } offer.requested =
      ok (.Now header) := tx_ip_header_now s offer.requested header carried ready
  have linkRead :=
    (LinkEffect.send_to_header linkMem nativeStart.ifaceState.stack.link header.requested .Later link unresolved).1
  unfold linkMem at linkRead
  obtain ⟨rfl, waits⟩ := StackEffect.Tx.PrepareTcpEth.unresolved_of_run nativePrep tcpRead
    ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fastHeader) linkRead
  have exactStack : out.ifaceState.stack = final :=
    congrArg (fun result => result.2.1.stack) (Library.ok_inj actual).symm
  obtain ⟨asked, token, marked, asks, resolving, recorded, deferred, stackEq⟩ :=
    tcp_defer_eth_operations waits.run
  have ipKept : asked.ip = s.ip := congrArg (·.ip) (StackEffect.Tx.ask_frame asks)
  have downstream : (networkTakes R MB).LayerInst.prepare ⟨asked.link, s.ip, networkPending⟩ s.last_now =
      ok (lowerOffer, finalNetwork) := by
    simpa only [exactStack, stackEq, lookupWaitState, ipKept] using lower
  obtain ⟨native, joined | putOff⟩ := prepare_tcp_eth_link_wait_after_lower Tcp Udp s
    nativeStart.sockets.tcp.host offered marked next start.concrete.sockets.udp.udp idleUdp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header link finalNetwork asked lowerOffer tcpReady udpIdle quiet carried ready unresolved asks
    token resolving recorded deferred downstream
  swap
  · have write := Library.ok_inj actual
    have hw : (.Retry : iface.Went) = went := congrArg Prod.fst write
    have hd : nativeStart.dev = out.dev := congrArg (fun r => r.2.2.1) write
    have ht : next = out.sockets.tcp.host := congrArg (fun r => r.2.2.2.tcp.host) write
    exact .inr ⟨hw.symm, hd.symm, by rw [exactStack, stackEq, putOff.1]; rfl,
      ⟨offer, offered, token, marked, tcpReady, recorded, ht ▸ deferred⟩⟩
  obtain ⟨_, _, joinedPrep⟩ := joined
  let stackOut := lookupWaitState asked .Second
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
    simpa only [nextJoined, ifaceOut, socketsOut, stackOut, lookupWaitState, joinedView, control, tcpSame, udpWrite]
      using joinedPrep
  exact .inl (tcp_retry_matches (isIp := false) related device rfl native stagedPrep
    (by simpa only [stackOut, lookupWaitState, ipKept, control, ← clock] using downstream) returned)

#print axioms tcp_ethernet_link_wait_live

end StackGlue.Poll
