import StackProofs.Top.Glue.PollTcpEgressSpecCore

/-! Top-level TCP egress turn composition theorems directly usable by
`EgressHistorySpec.turn` (`PollHistoryAssemblyCore`). Covers:
- TCP selected first (`turn = .First`, bare IP and Ethernet, `exact` and
  `afterLowerIdle` cursors),
- TCP fallback on UDP's turn (`turn = .Second`) after both skipped UDP
  (`waits = false`, with explicit localized idle UDP prepare) and actual idle
  `udp_turn` returning `Went.Nothing` (exact UDP writeback, zero stale-selection
  assumption, multi-frame burst steps closed by `udp_prepare_none_idempotent`),
- All native outcomes (`Sent`, `Full`, `Nothing`, internal `Retry`) carried into
  `TurnHistoryOutcome`, strictly polymorphic over the joined call API `api`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (chainPrepare ifacePrepare)
open StackGlue (tcpLayer udpLayer)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

section Helpers

/-- Compose the first TCP step and the continuing native burst through their replay receipts. -/
theorem tcp_turn_of_replay
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {nativeStart after : State} {udpMay changed marked : Bool} {went : iface.Went}
    (wakeInv : LiveTcpWakeInv tcp inv) (doneInv : LiveTcpDoneInv tcp inv)
    (firstActive : ∀ (out : State) (w : iface.Went), w ≠ .Nothing →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
        nativeStart.dev nativeStart.sockets = ok (w, out.toTuple) →
      ∃ (pre : Point), ∃ ops0 c j ops1,
        PollReach tcp udp api initial pre.joined ∧
        TxDeviceTrace driver now dev0 ops0 pre.concrete.dev ∧
        pre.concrete.ifaceState.stack.last_now = nativeStart.ifaceState.stack.last_now ∧
        TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
          pre.concrete.sockets pre.control pre.joined w ops1
          out.ifaceState out.dev out.sockets c j ∧
        inv ⟨out, c, j⟩)
    (firstIdle : ∀ (idleTcp : fictionet_layer_tcp.Tcp TM B G C O)
      (tcpDone : sockets.tcp.TcpSockets TM TE B G C O),
      went = .Nothing →
      (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
        nativeStart.ifaceState.stack.last_now = ok (none, idleTcp) →
      sockets.tcp.TcpSockets.egress_done tcp
        { nativeStart.sockets.tcp with host := idleTcp } false = ok tcpDone →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing
        { nativeStart with sockets := { nativeStart.sockets with tcp := tcpDone } })
    (tail : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
      {sent finalSent : Bool} {firstSet : Sockets}, udpMay = false →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
        nativeStart.dev nativeStart.sockets = ok (.Sent, s, dev, firstSet) →
      TcpTurnRun isIp driver tcp udp now false s dev set sent s' dev' set' finalSent went →
      ∀ {pt : Point} {ops : List (FrameOp D)} {tcpDone : sockets.tcp.TcpSockets TM TE B G C O},
      pt.concrete = ⟨s, dev, set⟩ →
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 ops pt.concrete.dev → inv pt →
      set.udp = nativeStart.sockets.udp →
      s.stack.last_now = nativeStart.ifaceState.stack.last_now →
      sockets.tcp.TcpSockets.egress_done tcp set'.tcp (finalSent || wentActive went) = ok tcpDone →
      after = ⟨s', dev', { set' with tcp := tcpDone }⟩ →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets udpMay changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  obtain ⟨setMid, finalSent, tcpDone, run, swept, hSetOut, _⟩ := tcp_turn_to_run returned
  have hAfterEq : after = ⟨after.ifaceState, after.dev, { setMid with tcp := tcpDone }⟩ := by
    rcases after with ⟨sA, devA, setA⟩; exact congrArg (EgressState.mk sA devA) hSetOut
  cases run with
  | stop notSent step =>
    cases went with
    | Sent => exact (notSent rfl).elim
    | Nothing =>
      obtain ⟨hS, hD, idleTcp, hTcpIdle, hSet⟩ := tcp_step_nothing_inv step
      have hSwept : sockets.tcp.TcpSockets.egress_done tcp
          { nativeStart.sockets.tcp with host := idleTcp } false = ok tcpDone := by
        simpa only [hSet, Bool.false_or, wentActive] using swept
      have hOut : after = { nativeStart with sockets := { nativeStart.sockets with tcp := tcpDone } } := by
        rw [hAfterEq]; rcases nativeStart with ⟨sN, devN, setN⟩
        dsimp only at hS hD hSet ⊢; rw [hS, hD, hSet]
      rw [hOut]; exact firstIdle idleTcp tcpDone rfl hTcpIdle hSwept
    | Full | Retry =>
      let mid : State := ⟨after.ifaceState, after.dev, setMid⟩
      obtain ⟨pre, ops0, c, j, ops1, reach, tx0, hPreClock, witness, liveMid⟩ :=
        firstActive mid _ (by simp) step
      have hClock := (tcp_step_keeps_udp isIp driver tcp udp step).2.trans hPreClock.symm
      exact outcome_of_active_stop doneInv reach tx0 notSent (by simp) witness hClock liveMid swept hAfterEq
  | @sentIdle _ _ _ _ _ setRaw _ wake step idle nz _ =>
    let mid : State := ⟨after.ifaceState, after.dev, setRaw⟩
    obtain ⟨pre, ops0, c, j, ops1, reach, tx0, _, witness, liveMid⟩ :=
      firstActive mid .Sent (fun h => by cases h) step
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (before := pre) (after := ⟨mid, c, j⟩)
      reach witness (Or.inl rfl)
    let wakedPt : Point :=
      ⟨⟨after.ifaceState, after.dev, { setRaw with tcp := { setRaw.tcp with due_at := wake } }⟩, c, j⟩
    rw [hAfterEq]
    exact .settled (pt := { wakedPt with concrete := { wakedPt.concrete with
        sockets := { wakedPt.concrete.sockets with tcp := tcpDone } } })
      (fun h => by cases h) hReach' (tx0.append hTx1)
      (doneInv wakedPt _ tcpDone (wakeInv ⟨mid, c, j⟩ wake liveMid idle nz) swept)
  | @sentYieldWake _ _ _ _ _ setRaw _ wake step idle nz _ _ =>
    let mid : State := ⟨after.ifaceState, after.dev, setRaw⟩
    obtain ⟨pre, ops0, c, j, ops1, reach, tx0, _, witness, liveMid⟩ :=
      firstActive mid .Sent (fun h => by cases h) step
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (before := pre) (after := ⟨mid, c, j⟩)
      reach witness (Or.inl rfl)
    let wakedPt : Point :=
      ⟨⟨after.ifaceState, after.dev, { setRaw with tcp := { setRaw.tcp with due_at := wake } }⟩, c, j⟩
    rw [hAfterEq]
    exact .settled (pt := { wakedPt with concrete := { wakedPt.concrete with
        sockets := { wakedPt.concrete.sockets with tcp := tcpDone } } })
      (fun h => by cases h) hReach' (tx0.append hTx1)
      (doneInv wakedPt _ tcpDone (wakeInv ⟨mid, c, j⟩ wake liveMid idle nz) swept)
  | sentYield step _ _ =>
    let mid : State := ⟨after.ifaceState, after.dev, setMid⟩
    obtain ⟨pre, ops0, c, j, ops1, reach, tx0, _, witness, liveMid⟩ :=
      firstActive mid .Sent (fun h => by cases h) step
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (before := pre) (after := ⟨mid, c, j⟩)
      reach witness (Or.inl rfl)
    let wakedPt : Point := ⟨mid, c, j⟩
    rw [hAfterEq]
    exact .settled (pt := { wakedPt with concrete := { wakedPt.concrete with
        sockets := { wakedPt.concrete.sockets with tcp := tcpDone } } })
      (fun h => by cases h) hReach' (tx0.append hTx1) (doneInv wakedPt _ tcpDone liveMid swept)
  | @sentMoreWake _ sMid _ _ devMid _ _ setMid' _ _ _ wake _ step idle nz _ noYield rest =>
    subst noYield
    let mid : State := ⟨sMid, devMid, setMid'⟩
    obtain ⟨pre, ops0, c, j, ops1, reach, tx0, _, witness, liveMid⟩ :=
      firstActive mid .Sent (fun h => by cases h) step
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (before := pre) (after := ⟨mid, c, j⟩)
      reach witness (Or.inl rfl)
    have hKeeps := tcp_step_keeps_udp isIp driver tcp udp step
    let wakedPt : Point :=
      ⟨⟨sMid, devMid, { setMid' with tcp := { setMid'.tcp with due_at := wake } }⟩, c, j⟩
    exact tail rfl step rest (pt := wakedPt) rfl hReach' (tx0.append hTx1)
      (wakeInv ⟨mid, c, j⟩ wake liveMid idle nz) hKeeps.1 hKeeps.2 swept hAfterEq
  | @sentMore _ sMid _ _ devMid _ _ setMid' _ _ _ _ step _ noYield rest =>
    subst noYield
    let mid : State := ⟨sMid, devMid, setMid'⟩
    obtain ⟨pre, ops0, c, j, ops1, reach, tx0, _, witness, liveMid⟩ :=
      firstActive mid .Sent (fun h => by cases h) step
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (before := pre) (after := ⟨mid, c, j⟩)
      reach witness (Or.inl rfl)
    have hKeeps := tcp_step_keeps_udp isIp driver tcp udp step
    exact tail rfl step rest (pt := ⟨mid, c, j⟩) rfl hReach' (tx0.append hTx1) liveMid
      hKeeps.1 hKeeps.2 swept hAfterEq

/-- Replay the original joined-pair burst when the UDP prepare preserves its state. -/
private theorem tcp_turn_of_first_and_tail
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {nativeStart after : State} {udpMay changed marked : Bool} {went : iface.Went}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (firstActive : ∀ (out : State) (w : iface.Went), w ≠ .Nothing →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
        nativeStart.dev nativeStart.sockets = ok (w, out.toTuple) →
      ∃ (pre : Point), ∃ ops0 c j ops1,
        PollReach tcp udp api initial pre.joined ∧
        TxDeviceTrace driver now dev0 ops0 pre.concrete.dev ∧
        pre.concrete.ifaceState.stack.last_now = nativeStart.ifaceState.stack.last_now ∧
        TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
          pre.concrete.sockets pre.control pre.joined w ops1
          out.ifaceState out.dev out.sockets c j ∧
        inv ⟨out, c, j⟩)
    (firstIdle : ∀ (idleTcp : fictionet_layer_tcp.Tcp TM B G C O)
      (tcpDone : sockets.tcp.TcpSockets TM TE B G C O),
      went = .Nothing →
      (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
        nativeStart.ifaceState.stack.last_now = ok (none, idleTcp) →
      sockets.tcp.TcpSockets.egress_done tcp
        { nativeStart.sockets.tcp with host := idleTcp } false = ok tcpDone →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing
        { nativeStart with sockets := { nativeStart.sockets with tcp := tcpDone } })
    (udpIdem : udpMay = false →
      (udpLayer Udp).prepare nativeStart.sockets.udp.udp nativeStart.ifaceState.stack.last_now =
        ok (none, nativeStart.sockets.udp.udp))
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets udpMay changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  refine tcp_turn_of_replay spec.wakeInv spec.doneInv firstActive firstIdle ?_ returned
  intro s _ _ _ set _ _ _ _ noYield _ run pt _ _ starts reach tx live udpSame clock done afterEq
  have idle : (udpLayer Udp).prepare set.udp.udp s.stack.last_now = ok (none, set.udp.udp) := by
    rw [udpSame, clock]
    exact udpIdem noYield
  exact tcp_turn_run_tail_udp_idle spec run (pt := pt) starts reach tx live idle done afterEq

private theorem tcp_fallback_turn_of_prep
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ops0 : List (FrameOp D)}
    {before readyPt : Point} {nativeStart after : State} {changed marked : Bool} {went : iface.Went}
    {networkPending : layer.Pending (fictionet_interface_packets.Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (reach : PollReach tcp udp api initial before.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 nativeStart.dev)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (livePre : inv before)
    (readyIface : readyPt.concrete.ifaceState = nativeStart.ifaceState)
    (readyDev : readyPt.concrete.dev = nativeStart.dev)
    (readyTcp : readyPt.concrete.sockets.tcp = nativeStart.sockets.tcp)
    (readyUdpSocks : { readyPt.concrete.sockets with
        udp := { readyPt.concrete.sockets.udp with udp := idleUdp } } = nativeStart.sockets)
    (liveReady : inv readyPt)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets false changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  have hIdleIdem : (udpLayer Udp).prepare idleUdp nativeStart.ifaceState.stack.last_now =
      ok (none, idleUdp) := udp_prepare_none_idempotent Udp prep.udpIdle
  have hReadyEx : ∃ r : Point,
      r.concrete.ifaceState = nativeStart.ifaceState ∧ r.concrete.dev = nativeStart.dev ∧
      r.concrete.sockets.tcp = nativeStart.sockets.tcp ∧ inv r :=
    ⟨readyPt, readyIface, readyDev, readyTcp, liveReady⟩
  refine tcp_turn_of_first_and_tail spec ?_ ?_ ?_ returned
  · intro out w hAct hStep
    obtain ⟨c, j, ops1, witness, liveOut⟩ := spec.stepTcpFallback prep hAct livePre hReadyEx hStep
    exact ⟨before, ops0, c, j, ops1, reach, prep.deviceEq ▸ tx, prep.clockEq.symm, witness, liveOut⟩
  · intro idleTcp tcpDone _ hTcpIdle hSwept
    let outRaw : State :=
      { nativeStart with sockets := { nativeStart.sockets with
          tcp := { nativeStart.sockets.tcp with host := idleTcp } } }
    have hStepEq := tcp_step_nothing_eq (driver := driver) (tcpMem := tcp) (udpMem := udp) isIp
      nativeStart.ifaceState nativeStart.sockets now nativeStart.dev idleTcp hTcpIdle
    obtain ⟨joined', -, hPrep, hWitness⟩ :=
      tcp_nothing_fallback isIp (out := outRaw) spec.rowsLaw prep hTcpIdle hStepEq
    have hPostRel := hWitness.post_related
    have hTcpReady : (tcpLayer Tcp).prepare readyPt.concrete.sockets.tcp.host
        readyPt.concrete.ifaceState.stack.last_now = ok (none, idleTcp) := by
      rw [readyIface, congrArg (fun t => t.host) readyTcp]; exact hTcpIdle
    have hUdpReady : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
        readyPt.concrete.ifaceState.stack.last_now = ok (none, idleUdp) := by
      rw [readyIface]; exact prep.udpIdle
    have hSetEq :
        { readyPt.concrete.sockets with
          tcp := { readyPt.concrete.sockets.tcp with host := idleTcp },
          udp := { readyPt.concrete.sockets.udp with udp := idleUdp } } = outRaw.sockets := by
      dsimp only [outRaw]; rw [← readyUdpSocks, readyTcp]
    have hConcreteEq : { readyPt.concrete with sockets := outRaw.sockets } = outRaw := by
      rcases readyPt with ⟨⟨_, _, _⟩, _, _⟩
      dsimp only [outRaw] at readyIface readyDev ⊢; rw [readyIface, readyDev]
    have hLiveRaw : inv ⟨outRaw,
        { before.control with networkPending := networkPending, transportPending := .Nothing },
        joined'⟩ := by
      have h := spec.invQuietPair before readyPt idleTcp idleUdp networkPending joined'
        livePre liveReady hTcpReady hUdpReady (by simpa only [hSetEq, readyIface] using hPostRel)
      simpa only [hSetEq, hConcreteEq] using h
    let rawPt : Point := ⟨outRaw,
      { before.control with networkPending := networkPending, transportPending := .Nothing }, joined'⟩
    exact .settled (pt := { rawPt with concrete := { rawPt.concrete with
        sockets := { rawPt.concrete.sockets with tcp := tcpDone } } })
      (fun h => by cases h) (Reach.prepare reach hPrep) tx (spec.doneInv rawPt false tcpDone hLiveRaw hSwept)
  · intro _; rw [prep.udpWrite]; exact hIdleIdem

end Helpers

/-! ## Top-level TCP theorems directly usable by `EgressHistorySpec.turn` -/

section TopTheorems

/-- **TCP selected first (`turn = .First`), UDP skipped (`waits = false`).**
Covers all four outcomes (`Sent`, `Full`, `Nothing`, `Retry`), both cursors
(`exact` and `afterLowerIdle`), both media (bare IP and Ethernet), and
multi-frame TCP bursts, with the state-preserving idle UDP prepare hypothesis
localized explicitly to this skipped-UDP branch. -/
theorem tcp_first_turn_udp_skipped_outcome
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {changed marked : Bool} {went : iface.Went}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (tcpFirst : ready.ifaceState.stack.turn = .First)
    (udpQuiet : (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
      ok (none, ready.sockets.udp.udp))
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets false changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after :=
  tcp_turn_of_first_and_tail spec
    (fun _ _ hAct hStep => lift_tcp_first_active_step spec cursor tcpFirst hAct hStep)
    (fun _ _ _ hTcpIdle hSwept => close_tcp_first_zero_send_quiet spec cursor hTcpIdle udpQuiet hSwept)
    (fun _ => udpQuiet) returned

/-- **TCP selected first (`turn = .First`), active outcome (`went ≠ .Nothing`).**
Handles `Sent`, `Full`, and `Retry` for both `waits = true` (zero UDP idle
hypothesis!) and `waits = false` (explicit localized `udpQuiet`), both cursors,
and both media. -/
theorem tcp_first_turn_active_outcome
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {waits changed marked : Bool} {went : iface.Went}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (tcpFirst : ready.ifaceState.stack.turn = .First) (active : went ≠ .Nothing)
    (udpQuiet : waits = false →
      (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
        ok (none, ready.sockets.udp.udp))
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets waits changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after :=
  tcp_turn_of_first_and_tail spec
    (fun _ _ hAct hStep => lift_tcp_first_active_step spec cursor tcpFirst hAct hStep)
    (fun _ _ hNothing _ _ => (active hNothing).elim) udpQuiet returned

/-- **TCP selected first (`turn = .First`), UDP eligible (`waits = true`),
`tcp_turn` returns `Went.Nothing`.** Produces the exact `TcpFirstNothingFallback`
handoff (`afterSent` if `sentIdle`, `afterIdle` if zero sends) with zero UDP
idle assumptions. -/
theorem tcp_first_turn_nothing_handoff
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready mid : State} {changed marked : Bool}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (tcpFirst : ready.ifaceState.stack.turn = .First)
    (tcpClock : ready.sockets.tcp.now = ready.ifaceState.stack.last_now)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets true changed =
      ok (.Nothing, mid.ifaceState, mid.dev, mid.sockets, marked)) :
    TcpFirstNothingFallback driver now tcp udp api initial inv dev0 ready mid := by
  obtain ⟨setMid, finalSent, tcpDone, run, swept, hSetOut, _⟩ := tcp_turn_to_run returned
  have hMidEq : mid = ⟨mid.ifaceState, mid.dev, { setMid with tcp := tcpDone }⟩ := by
    rcases mid with ⟨sM, devM, setM⟩; exact congrArg (EgressState.mk sM devM) hSetOut
  cases run with
  | stop _ step =>
    obtain ⟨hS, hD, idleTcp, hTcpIdle, hSet⟩ := tcp_step_nothing_inv step
    have hSwept : sockets.tcp.TcpSockets.egress_done tcp
        { ready.sockets.tcp with host := idleTcp } false = ok tcpDone := by
      simpa only [hSet, Bool.false_or, wentActive] using swept
    have hConcrete : mid = { ready with sockets := { ready.sockets with tcp := tcpDone } } := by
      rw [hMidEq]; rcases ready with ⟨sR, devR, setR⟩
      dsimp only at hS hD hSet ⊢; rw [hS, hD, hSet]
    exact .afterIdle cursor hTcpIdle hSwept hConcrete
  | @sentIdle _ _ _ _ _ setRaw _ wake step idle nz future =>
    let midRaw : State := ⟨mid.ifaceState, mid.dev, setRaw⟩
    obtain ⟨pre, ops0, c, j, ops1, reach, tx0, _, witness, liveMid⟩ :=
      lift_tcp_first_active_step (after := midRaw) (went := .Sent) spec cursor tcpFirst
        (fun h => by cases h) step
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (before := pre) (after := ⟨midRaw, c, j⟩)
      reach witness (Or.inl rfl)
    let wakedPt : Point :=
      ⟨⟨mid.ifaceState, mid.dev, { setRaw with tcp := { setRaw.tcp with due_at := wake } }⟩, c, j⟩
    let outPt : Point :=
      { wakedPt with concrete := { wakedPt.concrete with sockets := { wakedPt.concrete.sockets with tcp := tcpDone } } }
    have deadline : mid.ifaceState.stack.last_now < mid.sockets.tcp.due_at := by
      obtain ⟨⟨_, stackClock⟩, socketClock⟩ := tcp_step_frames isIp driver tcp udp step
      have sameClock : mid.ifaceState.stack.last_now = setRaw.tcp.now :=
        stackClock.trans (tcpClock.symm.trans socketClock.symm)
      have wrote := swept
      simp only [Bool.true_or, sockets.tcp.TcpSockets.egress_done, ↓reduceIte, ok.injEq] at wrote
      rw [sameClock, hMidEq]
      change setRaw.tcp.now < tcpDone.due_at
      rw [← wrote]
      exact future
    exact .afterSent (pt := outPt) hMidEq.symm hReach' (tx0.append hTx1) deadline
      (spec.doneInv wakedPt _ tcpDone (spec.wakeInv ⟨midRaw, c, j⟩ wake liveMid idle nz) swept)
  | sentMoreWake _ _ _ _ noYield _ | sentMore _ _ noYield _ => cases noYield

/-- **TCP fallback on UDP's turn (`turn = .Second`), UDP skipped (`waits = false`).**
Covers all four outcomes (`Sent`, `Full`, `Nothing`, `Retry`), both cursors
(`exact` and `afterLowerIdle`), both media (bare IP and Ethernet), and
multi-frame bursts, with `udpQuiet` kept explicit and localized. -/
theorem tcp_fallback_turn_skipped_udp_outcome
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {changed marked : Bool} {went : iface.Went}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (udpFirst : ready.ifaceState.stack.turn = .Second)
    (udpQuiet : (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
      ok (none, ready.sockets.udp.udp))
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets false changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  cases cursor with
  | @exact pt ops reach tx livePt =>
    obtain ⟨netPend, hQuiet⟩ := spec.exactLowerQuiet pt livePt
    have hPrep := TcpFallbackPrep.ofExactSkipped (spec.invRelated pt livePt) udpFirst udpQuiet hQuiet
    have hUdpSocks : { pt.concrete.sockets with
        udp := { pt.concrete.sockets.udp with udp := pt.concrete.sockets.udp.udp } } =
        pt.concrete.sockets := by rcases pt with ⟨⟨_, _, ⟨_, ⟨_, _, _⟩, _⟩⟩, _, _⟩; rfl
    exact tcp_fallback_turn_of_prep spec reach tx hPrep livePt (readyPt := pt)
      rfl rfl rfl hUdpSocks livePt returned
  | @afterLowerIdle pre post ops reach tx lower socketsEq ifaceEq livePre livePost =>
    have hPrep := TcpFallbackPrep.ofAfterLowerSkipped (spec.invRelated pre livePre)
      (spec.invRelated post livePost) lower socketsEq ifaceEq udpFirst udpQuiet
    have hUdpSocks : { post.concrete.sockets with
        udp := { post.concrete.sockets.udp with udp := post.concrete.sockets.udp.udp } } =
        post.concrete.sockets := by rcases post with ⟨⟨_, _, ⟨_, ⟨_, _, _⟩, _⟩⟩, _, _⟩; rfl
    exact tcp_fallback_turn_of_prep spec reach tx hPrep livePre (readyPt := post)
      rfl rfl rfl hUdpSocks livePost returned

/-- **TCP fallback on UDP's turn (`turn = .Second`), actual idle `udp_turn`
returning `Went.Nothing` (`waits = true`).** Covers all four outcomes (`Sent`,
`Full`, `Nothing`, `Retry`), both cursors (`exact` and `afterLowerIdle`), both
media (bare IP and Ethernet), and multi-frame TCP bursts with zero
stale-selection assumption. -/
theorem tcp_fallback_turn_after_udp_nothing_outcome
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    {changed changed1 marked : Bool} {went : iface.Went}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (udpFirst : ready.ifaceState.stack.turn = .Second)
    (udpRan : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets true changed = ok (.Nothing, s1, dev1, set1, changed1))
    (tcpRan : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s1 now dev1 set1 false changed1 =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  obtain ⟨rfl, rfl, rfl, _, _, _⟩ := udp_turn_nothing_when_tcp_due udpRan
  cases cursor with
  | @exact pt ops reach tx livePt =>
    obtain ⟨netPend, hQuiet⟩ := spec.exactLowerQuiet pt livePt
    obtain ⟨idleUdp, hSet1, hPrep⟩ := TcpFallbackPrep.ofExactUdpIdle (spec.invRelated pt livePt)
      udpFirst udpRan hQuiet
    exact tcp_fallback_turn_of_prep (nativeStart := ⟨pt.concrete.ifaceState, pt.concrete.dev, set1⟩)
      spec reach tx hPrep livePt (readyPt := pt) rfl rfl (by rw [hSet1]) hSet1.symm livePt tcpRan
  | @afterLowerIdle pre post ops reach tx lower socketsEq ifaceEq livePre livePost =>
    obtain ⟨idleUdp, hSet1, hPrep⟩ := TcpFallbackPrep.ofAfterLowerUdpIdle
      (spec.invRelated pre livePre) (spec.invRelated post livePost) lower socketsEq ifaceEq
      udpFirst udpRan
    exact tcp_fallback_turn_of_prep (nativeStart := ⟨post.concrete.ifaceState, post.concrete.dev, set1⟩)
      spec reach tx hPrep livePre (readyPt := post) rfl rfl (by rw [hSet1]) hSet1.symm livePost tcpRan

/-- Dispatch one egress round with an explicit replay for a TCP-only turn. -/
theorem egress_turn_of_transport_replay
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went}
    (tcpSpec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (tcpOnly : waits = false →
      iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
        ready.dev ready.sockets false changed =
        ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after)
    (udpHooks : UdpActiveTurnHooks driver now tcp udp isIp udpEmpty tcpIdle api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets (due, waits) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked))
    (tcpAfterUdp : ∀ {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets} {changed1 : Bool},
      ready.ifaceState.stack.turn = .Second →
      iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
        ready.dev ready.sockets true changed = ok (.Nothing, s1, dev1, set1, changed1) →
      iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s1 now dev1 set1 false changed1 =
        ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after :=
        fun first udpStep tcpStep =>
          tcp_fallback_turn_after_udp_nothing_outcome tcpSpec cursor first udpStep tcpStep) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  cases hTurn : ready.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
      due waits changed hTurn] at returned
    cases due with
    | false =>
      cases waits with
      | false => cases active
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at returned
        exact udpHooks.udpOnlyOnTcpTurn cursor eligibility hTurn returned
    | true =>
      simp only [↓reduceIte] at returned
      obtain ⟨⟨first, s1, dev1, set1, c1⟩, hTcp, hRest⟩ := Library.bind_ok_inv returned
      cases first with
      | Nothing =>
        cases waits with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hRest
          have hEq := Library.ok_inj hRest
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨rfl, hS, hD, hSet, rfl⟩ := hEq
          exact tcpOnly rfl (by simpa only [hS, hD, hSet] using hTcp)
        | true =>
          simp only [↓reduceIte] at hRest
          exact udpHooks.udpFallbackAfterTcpNothing eligibility hTurn
            (tcp_first_turn_nothing_handoff (mid := ⟨s1, dev1, set1⟩) tcpSpec cursor hTurn eligibility.tcpClock hTcp)
            hRest
      | Sent | Full | Retry =>
        have hEq := Library.ok_inj hRest
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, hS, hD, hSet, rfl⟩ := hEq
        cases waits with
        | false => exact tcpOnly rfl (by simpa only [hS, hD, hSet] using hTcp)
        | true =>
          exact tcp_first_turn_active_outcome (waits := true) tcpSpec cursor hTurn (by simp)
            (fun impossible => nomatch impossible) (by simpa only [hS, hD, hSet] using hTcp)
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
      due waits changed hTurn] at returned
    cases waits with
    | false =>
      cases due with
      | false => cases active
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at returned
        exact tcpOnly rfl returned
    | true =>
      simp only [↓reduceIte] at returned
      obtain ⟨⟨first, s1, dev1, set1, c1⟩, hUdp, hRest⟩ := Library.bind_ok_inv returned
      cases first with
      | Nothing =>
        cases due with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hRest
          have hEq := Library.ok_inj hRest
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨rfl, hS, hD, hSet, rfl⟩ := hEq
          exact udpHooks.udpFirstActiveOrOnly cursor eligibility hTurn (Or.inr rfl)
            (by simpa only [hS, hD, hSet] using hUdp)
        | true =>
          simp only [↓reduceIte] at hRest
          exact tcpAfterUdp hTurn hUdp hRest
      | Sent | Full | Retry =>
        have hEq := Library.ok_inj hRest
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, hS, hD, hSet, rfl⟩ := hEq
        exact udpHooks.udpFirstActiveOrOnly cursor eligibility hTurn (Or.inl (by simp))
          (by simpa only [hS, hD, hSet] using hUdp)

/-- Follow native transport dispatch by composing the returned turns.
A fallback starts at the exact settled state of the idle first turn. -/
theorem egress_turn_of_native_turns
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went}
    (tcpTurn : ∀ {start out : State} {udpMay changed marked : Bool} {went : iface.Went},
      EgressCursor driver now tcp udp api initial inv dev0 start →
      iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp start.ifaceState now
        start.dev start.sockets udpMay changed = ok (went, out.ifaceState, out.dev, out.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went out)
    (udpTurn : ∀ {start out : State} {tcpDue changed marked : Bool} {went : iface.Went},
      EgressCursor driver now tcp udp api initial inv dev0 start →
      iface.egress.InterfaceOf.udp_turn isIp driver tcp udp start.ifaceState now
        start.dev start.sockets tcpDue changed = ok (went, out.ifaceState, out.dev, out.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went out)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets (due, waits) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  cases turn : ready.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
      due waits changed turn] at returned
    cases due with
    | false =>
      cases waits with
      | false => cases active
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at returned
        exact udpTurn cursor returned
    | true =>
      simp only [↓reduceIte] at returned
      obtain ⟨⟨first, s1, dev1, set1, changed1⟩, tcpReturned, rest⟩ := Library.bind_ok_inv returned
      cases first with
      | Nothing =>
        cases waits with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at rest
          have eq := Library.ok_inj rest
          simp only [Prod.mk.injEq] at eq
          obtain ⟨rfl, state, device, sockets, rfl⟩ := eq
          exact tcpTurn cursor (by simpa only [state, device, sockets] using tcpReturned)
        | true =>
          simp only [↓reduceIte] at rest
          have idle := tcpTurn (out := ⟨s1, dev1, set1⟩) cursor tcpReturned
          exact udpTurn (idle.exactCursor (fun impossible => nomatch impossible)) rest
      | Sent | Full | Retry =>
        have eq := Library.ok_inj rest
        simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl, state, device, sockets, rfl⟩ := eq
        exact tcpTurn cursor (by simpa only [state, device, sockets] using tcpReturned)
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
      due waits changed turn] at returned
    cases waits with
    | false =>
      cases due with
      | false => cases active
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at returned
        exact tcpTurn cursor returned
    | true =>
      simp only [↓reduceIte] at returned
      obtain ⟨⟨first, s1, dev1, set1, changed1⟩, udpReturned, rest⟩ := Library.bind_ok_inv returned
      cases first with
      | Nothing =>
        cases due with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at rest
          have eq := Library.ok_inj rest
          simp only [Prod.mk.injEq] at eq
          obtain ⟨rfl, state, device, sockets, rfl⟩ := eq
          exact udpTurn cursor (by simpa only [state, device, sockets] using udpReturned)
        | true =>
          simp only [↓reduceIte] at rest
          have idle := udpTurn (out := ⟨s1, dev1, set1⟩) cursor udpReturned
          exact tcpTurn (idle.exactCursor (fun impossible => nomatch impossible)) rest
      | Sent | Full | Retry =>
        have eq := Library.ok_inj rest
        simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl, state, device, sockets, rfl⟩ := eq
        exact udpTurn cursor (by simpa only [state, device, sockets] using udpReturned)

/-- Replay the original joined scheduler when the skipped UDP prepare is state-preserving. -/
theorem egress_turn_of_tcp_and_udp
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went}
    (tcpSpec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (skippedUdpPrepare : waits = false →
      (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
        ok (none, ready.sockets.udp.udp))
    (udpHooks : UdpActiveTurnHooks driver now tcp udp isIp udpEmpty tcpIdle api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets (due, waits) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  refine egress_turn_of_transport_replay tcpSpec ?_ udpHooks cursor eligibility active returned
  intro skipped returned
  cases hTurn : ready.ifaceState.stack.turn with
  | First =>
    exact tcp_first_turn_udp_skipped_outcome tcpSpec cursor hTurn (skippedUdpPrepare skipped) returned
  | Second =>
    exact tcp_fallback_turn_skipped_udp_outcome tcpSpec cursor hTurn (skippedUdpPrepare skipped) returned

end TopTheorems

#print axioms tcp_first_turn_udp_skipped_outcome
#print axioms tcp_first_turn_active_outcome
#print axioms tcp_first_turn_nothing_handoff
#print axioms tcp_turn_of_replay
#print axioms tcp_fallback_turn_skipped_udp_outcome
#print axioms tcp_fallback_turn_after_udp_nothing_outcome
#print axioms egress_turn_of_transport_replay
#print axioms egress_turn_of_native_turns
#print axioms egress_turn_of_tcp_and_udp

end StackGlue.Poll
