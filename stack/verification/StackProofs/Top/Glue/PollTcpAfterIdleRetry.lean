import StackProofs.Top.Glue.PollTurnIdleFrame
import IpLayer.Top.Ready
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollTcpRetryLive
import StackProofs.Top.Glue.TcpBareRetry
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

/-! Internal TCP `Retry` steps after a quiet `LowerCall.idle` prepare, plus the
missing `v6DisabledHop` link-disabled prepare and live step receipts across both
bare IP and Ethernet media. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (chainPrepare ifacePrepare ipLayer ipTakes ipLearns linkTakes linkTold networkTakes)
open StackEffect.Tx (linkMem)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "TcpTakes" =>
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple Tcp

private def exactPoint (point : Point) : Point :=
  { point with joined := joinedView point.concrete.ifaceState point.concrete.sockets point.control }

/-! ## Section 1: TCP step clock preservation -/

/-- Unconditionally, every returned `InterfaceOf.tcp_step` preserves `stack.last_now`. -/
theorem tcp_step_keeps_last_now (isIp : Bool)
    {s : iface.InterfaceOf R MB} {dev : D}
    {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : State} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (went, out.toTuple)) :
    out.ifaceState.stack.last_now = s.stack.last_now :=
  (tcp_step_keeps_udp isIp driver tcp udp returned).2

/-! ## Section 2: Link-disabled (`v6DisabledHop`) prepare and live retry receipts -/

private theorem network_link_disabled_refused (s : Stack R MB) (pending : layer.Pending (Frame U32))
    (request : IpSend U32 Unit) (header : layer.Header (Frame U32))
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip))
    (nextHop : LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (limit : header.len.val ≤ U32.max) :
    (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, pending⟩ request =
      ok (.Never .LocalNetwork, ⟨s.link, s.ip, pending⟩) := by
  obtain ⟨_, _, decision⟩ := LinkEffect.decide_of_header linkMem (.disabledV6 nextHop)
  have prepared : Link.prepare_header linkMem s.link header.requested = ok (.Never .LocalNetwork, s.link) := by
    unfold Link.prepare_header
    rw [LinkEffect.decide_of_run linkMem decision, bind_ok]
    rfl
  obtain ⟨_, called⟩ := LinkEffect.send_to_header linkMem s.link header.requested (.Never .LocalNetwork) s.link prepared
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested =
    ok (.Never .LocalNetwork, s.link) at called
  have converts := ip_prepared_refusal_eq s.ip .LocalNetwork header.len limit
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, pending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
  rw [ipReady, bind_ok]
  simp only [called, converts, tx.transport_refusal, bind_ok, uncurry_apply_pair]

/-- On either medium and after any quiet lower prepare, if the destination and
next hop are disabled on the link, both the fused TCP prepare and the joined
prepare report `.LocalNetwork` and turn to `.Second`. -/
theorem prepare_tcp_link_disabled_after_lower (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp TM B G C O) (u uIdle : fictionet_layer_udp.Udp UM U P Rows Addr)
    (holder : layer.Turn) (startNetwork : Network R MB) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (finalNetwork : Network R MB)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer Tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer Udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (destination : LinkEffect.v6DisabledHop s.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (unsent : (tcpLayer Tcp).unsent offered s.last_now .LocalNetwork = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_ip Tcp s t = ok (.Retry, { s with turn := .Second }, next) ∧
    tx.Stack.prepare_tcp_eth Tcp s t = ok (.Retry, { s with turn := .Second }, next) ∧
    ifacePrepare Tcp Udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have noFamily := LinkEffect.unsupported_family linkMem s.link offer.requested.destination destination
  have fast : tx.Stack.tx_ip_header { s with turn := .First } offer.requested = ok (.Never .LocalNetwork) :=
    tx_ip_header_from_ready s offer.requested header false noFamily ipReady
  have joined := network_link_disabled_refused s nextInner offer.requested header ipReady nextHop headerBound
  have prepared := iface_prepare_tcp_refused_after_lower Tcp Udp s t offered next u uIdle holder startNetwork outer
    offer .LocalNetwork _ _ _ lowerOffer tcpReady udpIdle quiet joined unsent lower
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    Tcp t s.last_now = _ at tcpReady
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    Tcp offered s.last_now .LocalNetwork = _ at unsent
  exact ⟨(StackEffect.Tx.PrepareTcpIp.never tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fast) unsent).run,
    (StackEffect.Tx.PrepareTcpEth.never tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fast) unsent).run,
    prepared⟩

private theorem tcp_retry_matches_local
    {start : Point} {nativeStart out : State} {went : iface.Went} {isIp : Bool}
    {stackOut : Stack R MB} {next : fictionet_layer_tcp.Tcp TM B G C O} {control : Control}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    (related : start.related) (device : nativeStart.dev = start.concrete.dev) (cleared : control.transportPending = .Nothing)
    (prep : if isIp then tx.Stack.prepare_tcp_ip Tcp nativeStart.ifaceState.stack nativeStart.sockets.tcp.host = ok (.Retry, stackOut, next)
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
        start.concrete.sockets start.control start.joined went frames out.ifaceState out.dev out.sockets control joined := by
  let ifaceOut : iface.InterfaceOf R MB := { nativeStart.ifaceState with stack := stackOut }
  let socketsOut := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := next } }
  let nextJoined := joinedView ifaceOut socketsOut control
  have matched : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (.Retry, ifaceOut, nativeStart.dev, socketsOut) :=
    (tcp_step_retry_eq driver tcp udp isIp nativeStart.ifaceState nativeStart.sockets
      control control (joinedView nativeStart.ifaceState nativeStart.sockets control) now nativeStart.dev stackOut next rfl prep).1
  rcases out with ⟨state, dev, sockets⟩
  have final := Library.ok_inj (matched.symm.trans returned)
  dsimp only [EgressState.toTuple] at final; cases final; rw [← device]
  exact ⟨control, nextJoined, [], .retry related stagedPrep rfl lower rfl rfl cleared⟩

/-- Disabled-family (`v6DisabledHop`) TCP refusal drops the live TCP offer with `.LocalNetwork`, on either medium and pair turn. -/
theorem tcp_link_disabled_live
    {start : Point} {nativeStart out : State} {went : iface.Went} (isIp : Bool)
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {networkPending : layer.Pending (Frame U32)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (udpIdle : nativeStart.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare start.concrete.sockets.udp.udp nativeStart.ifaceState.stack.last_now = ok (none, idleUdp))
    (udpWrite : nativeStart.sockets.udp.udp =
      udp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.udp.udp idleUdp)
    (tcpSame : nativeStart.sockets.tcp.host = start.concrete.sockets.tcp.host)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (ipReady : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (destination : LinkEffect.v6DisabledHop nativeStart.ifaceState.stack.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop nativeStart.ifaceState.stack.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨actualTcp, staged, _, actual, _, _, tcpOffers, _⟩ := tcpSpec.prepare s.last_now tcpLive
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans tcpReady))
  subst staged
  obtain ⟨next, _, unsent, _⟩ := (tcpOffers offer rfl).2.2.2.2.1 .LocalNetwork
  obtain ⟨nativeIp, nativeEth, joinedPrep⟩ := prepare_tcp_link_disabled_after_lower s
    nativeStart.sockets.tcp.host offered next start.concrete.sockets.udp.udp idleUdp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header finalNetwork lowerOffer tcpReady udpIdle quiet ipReady destination nextHop
    headerBound unsent lower
  let stackOut : Stack R MB := { s with turn := .Second }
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
  exact tcp_retry_matches_local related device rfl prep stagedPrep (by simpa only [← clock] using lower) returned

/-! ## Section 3: All 5 TCP-first (`turn = .First`) retry cases after `LowerCall.idle` -/

/-- IP refusal on TCP's turn after an idle lower step replays onto the actual joined TCP row table. -/
theorem tcp_ip_refused_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went} (isIp : Bool)
    {offered : fictionet_layer_tcp.Tcp TM B G C O} {offer : layer.Header (IpSend U32 Unit)} {why : SendRefusal}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel ready.concrete.sockets.tcp.host tcpLogs tcpHistory)
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (tcpFirst : ready.concrete.ifaceState.stack.turn = .First)
    (tcpReady : (tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (refused : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Never why, ready.concrete.ifaceState.stack.ip))
    (nextLower : (networkTakes R MB).LayerInst.prepare
      ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_prepare_receipts beforeRelated readyRelated lower
  have udpSecond (second : ready.concrete.ifaceState.stack.turn = .Second) : False := by rw [tcpFirst] at second; cases second
  obtain ⟨control, joined, frames, step⟩ := tcp_ip_refused_live (start := exactPoint before) isIp
    (idleUdp := before.concrete.sockets.udp.udp) tcpSpec tcpLive rfl turn clock device
    (fun second => (udpSecond second).elim) (by rw [tcpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.tcp.host) socketsEq)
    prepared tcpReady refused nextLower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- IP wait on TCP's turn after an idle lower step replays onto the actual joined TCP row table. -/
theorem tcp_ip_wait_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went} (isIp : Bool)
    {offered : fictionet_layer_tcp.Tcp TM B G C O} {offer : layer.Header (IpSend U32 Unit)}
    {waitingIp : StackDriven.IpState R MB} {finalNetwork : Network R MB}
    {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel ready.concrete.sockets.tcp.host tcpLogs tcpHistory)
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (tcpFirst : ready.concrete.ifaceState.stack.turn = .First)
    (tcpReady : (tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (waiting : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Later, ready.concrete.ifaceState.stack.ip))
    (want : (ipLayer R MB).want ready.concrete.ifaceState.stack.ip ready.concrete.ifaceState.stack.last_now
      offer.requested = ok waitingIp)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6
      ⟨ready.concrete.ifaceState.stack.link, waitingIp, ready.control.networkPending⟩ offer.requested =
      ok (none, ⟨ready.concrete.ifaceState.stack.link, waitingIp, ready.control.networkPending⟩))
    (nextLower : (networkTakes R MB).LayerInst.prepare
      ⟨ready.concrete.ifaceState.stack.link, waitingIp, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_prepare_receipts beforeRelated readyRelated lower
  have udpSecond (second : ready.concrete.ifaceState.stack.turn = .Second) : False := by rw [tcpFirst] at second; cases second
  obtain ⟨control, joined, frames, step⟩ := tcp_ip_wait_live (start := exactPoint before) isIp
    (idleUdp := before.concrete.sockets.udp.udp) ipSpec ipLive tcpSpec tcpLive rfl turn clock device
    (fun second => (udpSecond second).elim) (by rw [tcpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.tcp.host) socketsEq)
    prepared tcpReady waiting want noResolution nextLower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- Disabled-family (`v6DisabledHop`) TCP refusal on TCP's turn after an idle lower step, on either medium. -/
theorem tcp_link_disabled_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went} (isIp : Bool)
    {offered : fictionet_layer_tcp.Tcp TM B G C O} {offer : layer.Header (IpSend U32 Unit)}
    {header : layer.Header (Frame U32)} {finalNetwork : Network R MB}
    {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel ready.concrete.sockets.tcp.host tcpLogs tcpHistory)
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (tcpFirst : ready.concrete.ifaceState.stack.turn = .First)
    (tcpReady : (tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (ipReady : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ready.concrete.ifaceState.stack.ip))
    (destination : LinkEffect.v6DisabledHop ready.concrete.ifaceState.stack.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop ready.concrete.ifaceState.stack.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (nextLower : (networkTakes R MB).LayerInst.prepare
      ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_prepare_receipts beforeRelated readyRelated lower
  have udpSecond (second : ready.concrete.ifaceState.stack.turn = .Second) : False := by rw [tcpFirst] at second; cases second
  obtain ⟨control, joined, frames, step⟩ := tcp_link_disabled_live (start := exactPoint before) isIp
    (idleUdp := before.concrete.sockets.udp.udp) tcpSpec tcpLive rfl turn clock device
    (fun second => (udpSecond second).elim) (by rw [tcpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.tcp.host) socketsEq)
    prepared tcpReady ipReady destination nextHop headerBound nextLower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- Ethernet Link refusal on TCP's turn after an idle lower step replays onto the actual joined TCP row table. -/
theorem tcp_ethernet_link_refused_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went}
    {offered : fictionet_layer_tcp.Tcp TM B G C O} {offer : layer.Header (IpSend U32 Unit)}
    {header : layer.Header (Frame U32)} {why : SendRefusal} {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel ready.concrete.sockets.tcp.host tcpLogs tcpHistory)
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (tcpFirst : ready.concrete.ifaceState.stack.turn = .First)
    (tcpReady : (tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (carried : Link.supports_family linkMem ready.concrete.ifaceState.stack.link offer.requested.destination = ok true)
    (readyIp : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ready.concrete.ifaceState.stack.ip))
    (refused : Link.prepare_header linkMem ready.concrete.ifaceState.stack.link header.requested = ok (.Never why, link))
    (sizeBound : ipBound ≤ U32.max)
    (nextLower : (networkTakes R MB).LayerInst.prepare ⟨link, ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_prepare_receipts beforeRelated readyRelated lower
  have udpSecond (second : ready.concrete.ifaceState.stack.turn = .Second) : False := by rw [tcpFirst] at second; cases second
  obtain ⟨control, joined, frames, step⟩ := tcp_ethernet_link_refused_live (start := exactPoint before)
    (idleUdp := before.concrete.sockets.udp.udp) ipSpec ipLive tcpSpec tcpLive rfl turn clock device
    (fun second => (udpSecond second).elim) (by rw [tcpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.tcp.host) socketsEq)
    prepared tcpReady carried readyIp refused sizeBound nextLower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- Ethernet Link wait on TCP's turn after an idle lower step replays onto the actual joined TCP row table. -/
theorem tcp_ethernet_link_wait_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went}
    {offered : fictionet_layer_tcp.Tcp TM B G C O} {offer : layer.Header (IpSend U32 Unit)}
    {header : layer.Header (Frame U32)} {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (tcpFirst : ready.concrete.ifaceState.stack.turn = .First)
    (tcpReady : (tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (some offer, offered))
    (carried : Link.supports_family linkMem ready.concrete.ifaceState.stack.link offer.requested.destination = ok true)
    (readyIp : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ready.concrete.ifaceState.stack.ip))
    (unresolved : Link.prepare_header linkMem ready.concrete.ifaceState.stack.link header.requested = ok (.Later, link))
    (nextLower : (networkTakes R MB).LayerInst.prepare
      ⟨out.ifaceState.stack.link, out.ifaceState.stack.ip, ready.control.networkPending⟩
      ready.concrete.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    (∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames out.ifaceState out.dev out.sockets control joined) ∨ TcpLookupPutOff tcp ready.concrete out went := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_prepare_receipts beforeRelated readyRelated lower
  have udpSecond (second : ready.concrete.ifaceState.stack.turn = .Second) : False := by rw [tcpFirst] at second; cases second
  have wait := tcp_ethernet_link_wait_live (start := exactPoint before)
    (idleUdp := before.concrete.sockets.udp.udp) rfl turn clock device
    (fun second => (udpSecond second).elim) (by rw [tcpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.tcp.host) socketsEq)
    prepared tcpReady carried readyIp unresolved nextLower returned
  rcases wait with ⟨control, joined, frames, step⟩ | putOff
  · obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw beforeRelated step
    exact .inl ⟨control, joined', frames, replayed⟩
  · exact .inr putOff

#print axioms tcp_step_keeps_last_now
#print axioms prepare_tcp_link_disabled_after_lower
#print axioms tcp_link_disabled_live
#print axioms tcp_ip_refused_after_idle_lower
#print axioms tcp_ip_wait_after_idle_lower
#print axioms tcp_link_disabled_after_idle_lower
#print axioms tcp_ethernet_link_refused_after_idle_lower
#print axioms tcp_ethernet_link_wait_after_idle_lower

end StackGlue.Poll
