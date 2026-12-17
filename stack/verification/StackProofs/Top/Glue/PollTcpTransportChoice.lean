import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollTcpEgressConcreteSteps
import StackProofs.Top.Glue.PollTcpEgressSpec

/-! A prepared TCP segment fixes its turn before any network action. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (networkTakes)
open StackGlue (tcpLayer udp_after_preference)
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- When TCP has an offer, its step has the same output with TCP already selected. -/
theorem tcp_step_with_preferred_turn (isIp : Bool) (driver : device.Device D)
    (s : iface.InterfaceOf R MB) (now : time.Instant) (dev : D)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    {offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {next : fictionet_layer_tcp.Tcp TM B G C O}
    (ready : (StackGlue.tcpLayer Tcp).prepare set.tcp.host s.stack.last_now =
      ok (some offer, next)) :
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp
      { s with stack := { s.stack with turn := .First } } now dev set =
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set := by
  have read : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Tcp set.tcp.host s.stack.last_now = ok (some offer, next) := ready
  have ip : tx.Stack.prepare_tcp_ip Tcp { s.stack with turn := .First } set.tcp.host =
      tx.Stack.prepare_tcp_ip Tcp s.stack set.tcp.host := by
    unfold tx.Stack.prepare_tcp_ip
    dsimp only
    simp only [read, bind_ok, uncurry_apply_pair]
  have eth : tx.Stack.prepare_tcp_eth Tcp { s.stack with turn := .First } set.tcp.host =
      tx.Stack.prepare_tcp_eth Tcp s.stack set.tcp.host := by
    unfold tx.Stack.prepare_tcp_eth
    dsimp only
    simp only [read, bind_ok, uncurry_apply_pair]
  cases s
  cases isIp <;> simp only [iface.egress.InterfaceOf.tcp_step, Bool.false_eq_true, ↓reduceIte, ip, eth]

/-- The live facts of a TCP step read the component states and device. -/
theorem TcpStepLiveAt.chooseTransport
    {isIp : Bool}
    {tcpLogsTy tcpHistTy ipLogsTy ipHistTy linkLogsTy linkHistTy : Type}
    {tcpRel : fictionet_layer_tcp.Tcp TM B G C O → tcpLogsTy → tcpHistTy → Prop}
    {ipRel : StackDriven.IpState R MB → ipLogsTy → ipHistTy → Prop}
    {linkRel : StackDriven.LinkState → linkLogsTy → linkHistTy → Prop}
    {s : State} (live : TcpStepLiveAt driver now isIp tcpRel ipRel linkRel s)
    (turn : layer.Turn) :
    TcpStepLiveAt driver now isIp tcpRel ipRel linkRel (s.chooseTransport turn) where
  medium := live.medium
  tcpLive := live.tcpLive
  ipLive := live.ipLive
  linkLive := live.linkLive
  bareLive := fun h => by
    obtain ⟨own, ip⟩ := live.bareLive h
    exact ⟨⟨own.link_due, own.link_clock, own.ip_fits_link, own.ip_clock⟩, ip⟩
  ethLive := live.ethLive
  deviceSize := live.deviceSize

/-- Replay active TCP when native poll skipped UDP, framing the exact UDP state. -/
theorem tcp_active_step_after_udp_skip
    {isIp : Bool} {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (live : TcpStepLiveAt driver now isIp tcpRel ipRel linkRel nativeStart)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (clockEq : nativeStart.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (deviceEq : nativeStart.dev = before.concrete.dev)
    (facadeEq : nativeStart.ifaceState =
      { before.concrete.ifaceState with stack := nativeStart.ifaceState.stack })
    (tcpSame : nativeStart.sockets.tcp.host = before.concrete.sockets.tcp.host)
    (udpSame : nativeStart.sockets.udp.udp = before.concrete.sockets.udp.udp)
    (quiet : (networkTakes R MB).LayerInst.prepare
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip,
        networkPending⟩))
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    let selected := before.chooseTransport .First
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined went ops
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨_, _, tcpLive⟩ := live.tcpLive
  obtain ⟨offer, next, _, prepared, _, _, _, _⟩ :=
    specs.tcpSpec.prepare nativeStart.ifaceState.stack.last_now tcpLive
  cases offer with
  | none =>
    have idle := tcp_step_nothing_eq driver tcp udp isIp nativeStart.ifaceState nativeStart.sockets
      now nativeStart.dev next prepared
    exact (active (congrArg Prod.fst (Library.ok_inj (returned.symm.trans idle)))).elim
  | some offer =>
    have selected := tcp_step_with_preferred_turn (udp := udp) isIp driver
      nativeStart.ifaceState now nativeStart.dev nativeStart.sockets prepared
    have facade : (nativeStart.chooseTransport .First).ifaceState =
        { (before.chooseTransport .First).concrete.ifaceState with
          stack := (nativeStart.chooseTransport .First).ifaceState.stack } := by
      exact congrArg (fun s : iface.InterfaceOf R MB =>
        { s with stack := { nativeStart.ifaceState.stack with turn := .First } }) facadeEq
    exact tcp_active_step_by_rows (before := before.chooseTransport .First)
      (nativeStart := nativeStart.chooseTransport .First)
      (idleUdp := before.concrete.sockets.udp.udp) specs (live.chooseTransport .First)
      (beforeRelated.chooseTransport .First) rfl clockEq deviceEq facade tcpSame
      (fun impossible => nomatch impossible) udpSame quiet active (selected.trans returned)

/-- The exact and idle-lower cursor cases both select TCP without reading UDP. -/
theorem lift_tcp_active_skip_from_cursor
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready out : State} {went : iface.Went}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (selectTcp : ∀ (point : Layers) (_tick : U64),
      PollReach tcp udp api point (chooseTransport point .First))
    (related : ∀ pt : Point, inv pt →
      RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (liveAt : ∀ pt : Point, inv pt → TcpStepLiveAt driver now isIp tcpRel ipRel linkRel pt.concrete)
    (quietAt : ∀ pt : Point, inv pt → ∃ networkPending,
      (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip,
          networkPending⟩))
    (advance : ∀ {before readyPt : Point} {control joined ops},
      let selected := before.chooseTransport .First
      inv before → inv readyPt → readyPt.concrete = ready →
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined went ops
        out.ifaceState out.dev out.sockets control joined →
      inv ⟨out, control, joined⟩)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, out.toTuple)) :
    ∃ (selected : Point), ∃ priorOps control joined ops,
      PollReach tcp udp api initial selected.joined ∧
      TxDeviceTrace driver now dev0 priorOps selected.concrete.dev ∧
      selected.concrete.ifaceState.stack.last_now = ready.ifaceState.stack.last_now ∧
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined went ops
        out.ifaceState out.dev out.sockets control joined ∧ inv ⟨out, control, joined⟩ := by
  have inputs : ∃ (before readyPt : Point), ∃ priorOps networkPending,
      readyPt.concrete = ready ∧ inv before ∧ inv readyPt ∧
      PollReach tcp udp api initial before.joined ∧
      TxDeviceTrace driver now dev0 priorOps readyPt.concrete.dev ∧
      readyPt.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now ∧
      readyPt.concrete.dev = before.concrete.dev ∧
      readyPt.concrete.ifaceState =
        { before.concrete.ifaceState with stack := readyPt.concrete.ifaceState.stack } ∧
      readyPt.concrete.sockets = before.concrete.sockets ∧
      (networkTakes R MB).LayerInst.prepare
        (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
        readyPt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨readyPt.concrete.ifaceState.stack.link, readyPt.concrete.ifaceState.stack.ip,
          networkPending⟩) := by
    cases cursor with
    | @exact pt priorOps reach tx live =>
      obtain ⟨pending, quiet⟩ := quietAt pt live
      exact ⟨pt, pt, priorOps, pending, rfl, live, live, reach, tx, rfl, rfl,
        by cases pt.concrete.ifaceState; rfl, rfl, quiet⟩
    | @afterLowerIdle before readyPt priorOps reach tx lower sockets ifaceEq liveBefore liveReady =>
      obtain ⟨_, clock, device, quiet⟩ :=
        idle_lower_prepare_receipts (related before liveBefore) (related readyPt liveReady) lower
      exact ⟨before, readyPt, priorOps, readyPt.control.networkPending, rfl, liveBefore,
        liveReady, reach, tx, clock, device, ifaceEq, sockets, quiet⟩
  obtain ⟨before, readyPt, priorOps, pending, rfl, liveBefore, liveReady, reach, tx,
    clock, device, ifaceEq, sockets, quiet⟩ := inputs
  obtain ⟨control, joined, ops, replayed⟩ := tcp_active_step_after_udp_skip
    (before := before) (nativeStart := readyPt.concrete) (networkPending := pending)
    specs (liveAt readyPt liveReady) (related before liveBefore) clock device ifaceEq
    (congrArg (fun s => s.tcp.host) sockets) (congrArg (fun s => s.udp.udp) sockets)
    quiet active returned
  let selected := before.chooseTransport .First
  have reached : PollReach tcp udp api initial selected.joined :=
    reach.append (selectTcp before.joined readyPt.concrete.ifaceState.stack.last_now)
  have selectedTx : TxDeviceTrace driver now dev0 priorOps selected.concrete.dev := device ▸ tx
  exact ⟨selected, priorOps, control, joined, ops, reached, selectedTx, clock.symm, replayed,
    advance (before := before) (readyPt := readyPt) liveBefore liveReady rfl replayed⟩

/-- The active TCP witness continues from the reached point selected for the native call. -/
abbrev TcpActiveReplayAtCursor
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop)
    (isIp : Bool) (dev0 : D) : Prop :=
  ∀ {start out : State} {w : iface.Went},
    EgressCursor driver now tcp udp api initial inv dev0 start → w ≠ .Nothing →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
      ok (w, out.toTuple) →
    ∃ (selected : Point), ∃ priorOps control joined ops,
      PollReach tcp udp api initial selected.joined ∧
      TxDeviceTrace driver now dev0 priorOps selected.concrete.dev ∧
      selected.concrete.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined w ops
        out.ifaceState out.dev out.sockets control joined ∧ inv ⟨out, control, joined⟩

/-- Record the outcome of each active TCP step at its returned cursor. -/
abbrev TcpActiveOutcomeAtCursor
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop)
    (isIp : Bool) (dev0 : D) : Prop :=
  ∀ {start out : State} {went : iface.Went}, EgressCursor driver now tcp udp api initial inv dev0 start →
    went ≠ .Nothing →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
      start.dev start.sockets = ok (went, out.toTuple) →
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went out

/-- The successful-send callback needed by terminal idle replay. -/
abbrev TcpSentOutcomeAtCursor
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop)
    (isIp : Bool) (dev0 : D) : Prop :=
  ∀ {start out : State}, EgressCursor driver now tcp udp api initial inv dev0 start →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
      start.dev start.sockets = ok (.Sent, out.toTuple) →
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Sent out

/-- The original joined active receipt supplies the same cursor outcome. -/
theorem TcpActiveReplayAtCursor.activeOutcome
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} (replay : TcpActiveReplayAtCursor driver now tcp udp api initial inv isIp dev0) :
    TcpActiveOutcomeAtCursor driver now tcp udp api initial inv isIp dev0 := by
  intro start out went cursor active step
  obtain ⟨selected, _, control, joined, _, reached, tx, clock, witness, live⟩ :=
    replay cursor active step
  exact turnHistoryOutcome_of_turnStepJoined (before := selected) (after := ⟨out, control, joined⟩)
    reached tx witness (fun _ => (tcp_step_keeps_udp isIp driver tcp udp step).2.trans clock.symm)
    (fun impossible => (active impossible).elim) live

/-- Replay a native TCP turn using addressed active prepares and the observed idle writeback. -/
theorem tcp_turn_with_addressed_replay
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {udpMay changed marked : Bool} {went : iface.Went}
    (wakeInv : LiveTcpWakeInv tcp inv) (doneInv : LiveTcpDoneInv tcp inv)
    (replayOutcome : TcpActiveOutcomeAtCursor driver now tcp udp api initial inv isIp dev0)
    (replayIdle : ∀ {start : State} {active : Bool}
      {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
      {tcpDone : sockets.tcp.TcpSockets TM TE B G C O},
      EgressCursor driver now tcp udp api initial inv dev0 start →
      (tcpLayer Tcp).prepare start.sockets.tcp.host start.ifaceState.stack.last_now = ok (none, idleTcp) →
      sockets.tcp.TcpSockets.egress_done tcp
        { start.sockets.tcp with host := idleTcp } active = ok tcpDone →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing
        { start with sockets := { start.sockets with tcp := tcpDone } })
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  refine tcp_turn_of_replay wakeInv doneInv
    (fun _ _ active step => replayOutcome cursor active step)
    (fun _ _ _ idle done => replayIdle cursor idle done) ?_ returned
  intro _ _ _ _ _ _ _ _ _ _ _ run pt _ _ same reach tx live _ _ done output
  refine tcp_turn_run_tail_of_guard wakeInv doneInv (fun _ _ => True) (fun _ _ => trivial)
    (fun reach tx live _ active step => replayOutcome (.exact reach tx live) active step)
    ?_ run (pt := pt) same reach tx live trivial done output
  intro pt _ _ _ _ reach tx live _ idle done
  exact replayIdle (start := pt.concrete) (.exact reach tx live) idle done

#print axioms tcp_step_with_preferred_turn
#print axioms tcp_active_step_after_udp_skip
#print axioms lift_tcp_active_skip_from_cursor
#print axioms tcp_turn_with_addressed_replay

end StackGlue.Poll
