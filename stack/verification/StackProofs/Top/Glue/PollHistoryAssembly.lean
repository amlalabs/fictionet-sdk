import StackProofs.Top.Glue.PollHistoryAssemblyCore
import StackProofs.Top.Glue.PollInterfaceApart
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst

/-! Ordered history assembly across `egressRound`, `UntilRun`, `UntilBlockedRun`,
`ResumeRun`, `EgressLoopRun`, and `InterfaceOf.poll`, pairing `PollReach` with
the exact ordered `TxDeviceTrace` (reusing the same joined prepare across each
transport retry and its first lower step) and `RxDeviceTrace`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Updating `sockets.tcp.now := stack.last_now` inside `egressRound` preserves
`EgressCursor` without touching `joined` or `dev`. -/
private theorem cursor_setTcpNow
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool} {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {start : State}
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (cur : EgressCursor driver now tcp udp api initial inv dev0 start) :
    EgressCursor driver now tcp udp api initial inv dev0
      { start with sockets := { start.sockets with
        tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now } } } := by
  cases cur with
  | @exact pt ops hReach hTx hInv =>
    let pt' : Point :=
      { pt with concrete := { pt.concrete with sockets := { pt.concrete.sockets with
        tcp := { pt.concrete.sockets.tcp with now := pt.concrete.ifaceState.stack.last_now } } } }
    exact .exact (pt := pt') hReach hTx (spec.setTcpNow pt hInv)
  | @afterLowerIdle pre post ops hReach hTx hIdle hSock hIface hPre hPost =>
    let newSock : Sockets := { post.concrete.sockets with
      tcp := { post.concrete.sockets.tcp with now := post.concrete.ifaceState.stack.last_now } }
    have hClk : post.concrete.ifaceState.stack.last_now = pre.concrete.ifaceState.stack.last_now :=
      LowerCall.idle_keeps_last_now hIdle
    let pre' : Point := { pre with concrete := { pre.concrete with sockets := newSock } }
    let post' : Point := { post with concrete := { post.concrete with sockets := newSock } }
    have hPreInv : inv pre' := by
      simpa only [pre', newSock, hSock, hClk] using spec.setTcpNow pre hPre
    have hPostInv : inv post' := spec.setTcpNow post hPost
    exact .afterLowerIdle (pre := pre') (post := post') hReach hTx
      (LowerCall.withSockets hIdle newSock) rfl hIface hPreInv hPostInv

/-- Lift UDP's pull into `PollReach` without adding any device operations. -/
theorem udp_pulled_history
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {pt : Point} {ready : Sockets}
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (hReach : PollReach tcp udp api initial pt.joined)
    (hInv : inv pt)
    (pulled : udpPulled udp pt.concrete = ok ready) :
    ∃ next : Point,
      next.concrete = { pt.concrete with sockets := ready } ∧
      PollReach tcp udp api initial next.joined ∧
      inv next := by
  obtain ⟨_, _, us', clock, hPull, rfl⟩ := udpPulled_ran pulled
  obtain rfl := Library.ok_inj ((StackEffect.last_now_eq _).symm.trans clock)
  obtain ⟨control', joined', hPullReach, hInv'⟩ := spec.udpPullAll pt us' hInv hPull
  exact ⟨⟨{ pt.concrete with sockets := { pt.concrete.sockets with udp := us' } },
    control', joined'⟩, rfl, PollReach.append hReach hPullReach, hInv'⟩

/-- Lift `pullAfterRetry` (a pull of UDP, or none) into
`PollReach` without adding any device operations. -/
theorem pull_after_retry_history
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {pt : Point} {ready : Sockets}
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (hReach : PollReach tcp udp api initial pt.joined)
    (hInv : inv pt)
    (pulled : pullAfterRetry udp pt.concrete = ok ready) :
    ∃ next : Point,
      next.concrete = { pt.concrete with sockets := ready } ∧
      PollReach tcp udp api initial next.joined ∧
      inv next := by
  obtain ⟨_, rfl⟩ | ⟨_, pulled⟩ := pullAfterRetry_pulled pulled
  · exact ⟨pt, rfl, hReach, hInv⟩
  · exact udp_pulled_history spec hReach hInv pulled

/-- Fold one `egressRound` from an `EgressCursor`:
- continuing rounds produce the next `EgressCursor` (reusing the same joined
  prepare across `.Retry` + first `lower_step`, folding any subsequent
  `lower_drain`, and commuting post-drain `UdpSockets.pull_all`),
- stopping rounds produce a settled `PollReach`, ordered `TxDeviceTrace`,
  and live final point. -/
theorem egress_round_history
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {start : State} {before : Bool} {adv : EgressAdvance State}
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (cur : EgressCursor driver now tcp udp api initial inv dev0 start)
    (ran : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok adv)
    (phaseReady : evidenceOk phase start := by trivial) :
    match adv with
    | .next out _ =>
      EgressCursor driver now tcp udp api initial inv dev0 out
    | .stop out _ _ =>
      ∃ final ops,
        final.concrete = out ∧
        PollReach tcp udp api initial final.joined ∧
        TxDeviceTrace driver now dev0 ops out.dev ∧
        inv final := by
  unfold egressRound egressRoundBody at ran
  simp only [StackEffect.last_now_eq] at ran
  simp only [Std.bind_ok] at ran
  obtain ⟨due, hDue, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨udpState, waits⟩, hWait, ran⟩ := Library.bind_ok_inv ran
  have hUdpFacts : udpState = start.sockets.udp ∧
      (if udpEmpty then ok false
        else if core.option.Option.is_none start.sockets.udp.udp.send_error
          then sockets.udp.UdpSockets.waiting udp start.sockets.udp else ok false) = ok waits := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hWait
      exact ⟨hWait.1.symm, congrArg ok hWait.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hWait ⊢
      obtain ⟨waiting, waitingRun, pairRun⟩ := Library.bind_ok_inv hWait
      obtain ⟨hUdpEq, hWaitEq⟩ := Prod.mk.inj (Library.ok_inj pairRun)
      exact ⟨hUdpEq.symm, hWaitEq ▸ waitingRun⟩
  obtain ⟨hUdpEq, hWaiting⟩ := hUdpFacts
  subst hUdpEq
  simp only [uncurry_apply_pair] at ran
  let ready : State := { start with sockets := { start.sockets with
    tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now } } }
  have curReady : EgressCursor driver now tcp udp api initial inv dev0 ready :=
    cursor_setTcpNow spec cur
  have eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits :=
    ⟨rfl, hDue, hWaiting⟩
  by_cases hEn : (due || waits) = true
  · simp only [hEn, ↓reduceIte] at ran
    obtain ⟨⟨went, s1, dev1, set1, marked1⟩, hTurn, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    have readyAtTurn := spec.readyAfterSetTcpNow start phaseReady
    have hOutcome := withArrivalEvidence_apply readyAtTurn
      (spec.turn (ready := ready) (after := ⟨s1, dev1, set1⟩) curReady eligibility hEn hTurn)
    generalize hAfter : (⟨s1, dev1, set1⟩ : State) = afterState at hOutcome
    cases hOutcome with
    | @settled went pt ops hNotRetry hReach hTx hInv =>
      have hDevEq : dev1 = pt.concrete.dev := congrArg EgressState.dev hAfter
      cases went with
      | Sent =>
        have hEq := Library.ok_inj ran
        subst adv
        have hSt : (⟨s1, dev1, set1⟩ : State) = pt.concrete := hAfter
        dsimp only
        rw [hSt]
        exact EgressCursor.exact hReach hTx hInv
      | Nothing =>
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        have hEq := Library.ok_inj ran
        subst adv
        exact ⟨pt, ops, hAfter.symm, hReach, hDevEq.symm ▸ hTx, hInv⟩
      | Full =>
        have hEq := Library.ok_inj ran
        subst adv
        exact ⟨pt, ops, hAfter.symm, hReach, hDevEq.symm ▸ hTx, hInv⟩
      | Retry =>
        exact (hNotRetry rfl).elim
    | @retry preRetry mid turnOps hReachPre hTxTurn hHandoff hInvMid =>
      have hS1 : mid.concrete.ifaceState = s1 := (congrArg EgressState.ifaceState hAfter).symm
      have hDev1 : mid.concrete.dev = dev1 := (congrArg EgressState.dev hAfter).symm
      have hSet1 : mid.concrete.sockets = set1 := (congrArg EgressState.sockets hAfter).symm
      obtain ⟨⟨lower, stack2, dev2⟩, hLow, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      have hLow' : iface.egress.InterfaceOf.lower_step driver mid.concrete.ifaceState.stack now
          mid.concrete.dev = ok (lower, stack2, dev2) := by
        simpa only [hS1, hDev1] using hLow
      obtain ⟨control2, joined2, frame2, lowerCall, hInv2⟩ :=
        spec.lowerStep mid lower stack2 dev2 hInvMid hLow'
      obtain ⟨lowerOps, hReach2, hTxLower, _⟩ := hHandoff hReachPre lowerCall
      let pt2 : Point := ⟨{ mid.concrete with
        ifaceState := { mid.concrete.ifaceState with stack := stack2 }, dev := dev2 },
        control2, joined2⟩
      have hTx2 : TxDeviceTrace driver now dev0 (turnOps ++ lowerOps) pt2.concrete.dev :=
        hTxTurn.append hTxLower
      have hPt2Conc : pt2.concrete = ⟨{ s1 with stack := stack2 }, dev2, set1⟩ := by
        dsimp only [pt2]; rw [hS1, hSet1]
      cases lower with
      | Retry =>
        exact (lower_step_not_retry driver now _ _ _ _ hLow).elim
      | Nothing =>
        have hEq := Library.ok_inj ran
        subst adv
        exact ⟨pt2, turnOps ++ lowerOps, hPt2Conc, hReach2, hTx2, hInv2⟩
      | Full =>
        obtain ⟨set, pulled, ran⟩ := Library.bind_ok_inv ran
        have hEq := Library.ok_inj ran
        subst adv
        obtain ⟨final, hConc, hReach3, hInv3⟩ :=
          pull_after_retry_history spec hReach2 hInv2 (hPt2Conc.symm ▸ pulled)
        rw [hPt2Conc] at hConc
        exact ⟨final, turnOps ++ lowerOps, hConc, hReach3, hTx2, hInv3⟩
      | Sent =>
        obtain ⟨⟨continues, s3, dev3, marked3⟩, hDrain, ran⟩ := Library.bind_ok_inv ran
        simp only [uncurry_apply_pair] at ran
        have hDrainRun := lower_drain_to_run hDrain
        have hFrame : { s1 with stack := s3.stack } = s3 := by
          have hEq := Library.ok_inj ((lower_drain_of_run hDrainRun).symm.trans hDrain)
          exact congrArg (fun r => r.2.1) hEq
        have hDrainHist := lower_drain_reaches_and_tx inv spec.lowerStep hDrainRun pt2 rfl rfl hReach2 hTx2 hInv2
        generalize hDrainOut :
          ({ pt2.concrete with
             ifaceState := { pt2.concrete.ifaceState with stack := s3.stack },
             dev := dev3 } : State) = drainState at hDrainHist
        have hDrainConc : drainState = ⟨s3, dev3, set1⟩ := by
          rw [← hDrainOut]; dsimp only [pt2]; rw [hS1, hSet1, hFrame]
        cases hDrainHist with
        | @blocked final drainOps hReach3 hTx3 hInv3 =>
          obtain ⟨set, pulled, ran⟩ := Library.bind_ok_inv ran
          have hEq := Library.ok_inj ran
          subst adv
          have hFinConc : final.concrete = ⟨s3, dev3, set1⟩ := hDrainConc
          have hFinDev : final.concrete.dev = dev3 := congrArg EgressState.dev hFinConc
          obtain ⟨last, hConc, hReach4, hInv4⟩ :=
            pull_after_retry_history spec hReach3 hInv3 (hFinConc.symm ▸ pulled)
          rw [hFinConc] at hConc
          exact ⟨last, drainOps, hConc, hReach4, hFinDev ▸ hTx3, hInv4⟩
        | @idle pre3 post3 drainOps hReach3 hTx3 hIdle3 hSock3 hIface3 hPre3 hPost3 =>
          have hPost3Conc : post3.concrete = ⟨s3, dev3, set1⟩ := hDrainConc
          obtain ⟨_, pulled, ran⟩ := Library.bind_ok_inv ran
          have hEq := Library.ok_inj ran
          subst adv
          rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, handed, us', _, clock, hPull, rfl⟩
          · dsimp only
            rw [← hPost3Conc]
            exact EgressCursor.afterLowerIdle hReach3 hTx3 hIdle3 hSock3 hIface3 hPre3 hPost3
          · obtain rfl := Library.ok_inj clock
            have hPull' : sockets.udp.UdpSockets.pull_all udp post3.concrete.sockets.udp
                post3.concrete.ifaceState.stack.last_now = ok (handed, us') := by
              simpa only [hPost3Conc] using hPull
            obtain ⟨pre4, post4, hReachPull, hIdle4, hPreConc4, hConc4, hSock4, hPre4, hPost4⟩ :=
              spec.udpPullAfterIdle pre3 post3 us' hIdle3 hSock3 hPre3 hPost3 hPull'
            have hReach4 : PollReach tcp udp api initial pre4.joined :=
              PollReach.append hReach3 hReachPull
            have hPost4Conc : post4.concrete = ⟨s3, dev3, { set1 with udp := us' }⟩ := by
              rw [hConc4, hPost3Conc]
            have hTx4 : TxDeviceTrace driver now dev0 drainOps post4.concrete.dev := by
              rw [hConc4]; exact hTx3
            dsimp only
            rw [← hPost4Conc]
            have hIface4 : post4.concrete.ifaceState =
                { pre4.concrete.ifaceState with stack := post4.concrete.ifaceState.stack } := by
              rw [hConc4, hPreConc4]
              exact hIface3
            exact EgressCursor.afterLowerIdle hReach4 hTx4 hIdle4 hSock4 hIface4 hPre4 hPost4
  · simp only [hEn, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran
    subst adv
    exact spec.quietRound curReady eligibility (Bool.eq_false_of_not_eq_true hEn)

/-- Fold an arbitrary finite `UntilRun (egressRound ...)` from an `EgressCursor`
into a single `PollReach`, ordered `TxDeviceTrace`, and final live point. -/
theorem until_run_history
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {entry finish : State} {marked after : Bool} {ended : EgressEnd}
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
      entry marked finish after ended)
    (cur : EgressCursor driver now tcp udp api initial inv dev0 entry)
    (phaseReady : evidenceOk phase entry := by trivial) :
    ∃ final ops,
      final.concrete = finish ∧
      PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now dev0 ops finish.dev ∧
      inv final := by
  induction run with
  | stop ran =>
    exact egress_round_history spec cur ran phaseReady
  | next ran _ ih =>
    exact ih (egress_round_history spec cur ran phaseReady) (spec.readyAfterRound phaseReady ran)

/-- What a phase does last goes on with the history its rounds left. -/
theorem EgressHistorySpec.settled
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {mid out : State} {ended : EgressEnd}
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (settled : ended.settle tcp mid = ok out)
    (rounds : ∃ final ops, final.concrete = mid ∧ PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now dev0 ops mid.dev ∧ inv final) :
    ∃ final ops, final.concrete = out ∧ PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now dev0 ops out.dev ∧ inv final := by
  obtain ⟨final, ops, rfl, reach, trace, live⟩ := rounds
  obtain ⟨-, rfl⟩ | ⟨due, host, called, rfl⟩ := EgressEnd.settle_cases settled
  · exact ⟨final, ops, rfl, reach, trace, live⟩
  · obtain ⟨_, _, waits, live⟩ := spec.textWaits final host live due called
    exact ⟨_, ops, rfl, reach.append waits, trace, live⟩
/-- The end of the overdue reassemblies follows a reached live point. -/
theorem EgressHistorySpec.expired
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {point : Point} {ready : State} {ip : StackEffect.StackIp R MB}
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (same : point.concrete = ready)
    (reach : PollReach tcp udp api initial point.joined) (live : inv point)
    (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) ready.ifaceState.stack.ip
      ready.ifaceState.stack.last_now = ok ip) :
    ∃ final : Point, final.concrete = ready.withIp ip ∧ PollReach tcp udp api initial final.joined ∧ inv final := by
  subst same
  obtain ⟨control, joined, step, kept⟩ := spec.lowerExpire point ip live ended
  exact ⟨⟨point.concrete.withIp ip, control, joined⟩, rfl, reach.append step, kept⟩

/-- Fold one blocking phase (`UntilBlockedRun`: initial `LowerDrain` followed on
`continues = true` by `UntilRun (egressRound ...)`) into `PollReach` and ordered
`TxDeviceTrace`. -/
theorem until_blocked_history
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops0 : List (FrameOp D)}
    {startPt : Point} {out : State} {before changed resume : Bool}
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (hReach : PollReach tcp udp api initial startPt.joined)
    (hTx : TxDeviceTrace driver now dev0 ops0 startPt.concrete.dev)
    (hInv : inv startPt)
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle
      startPt.concrete before out changed resume) :
    ∃ final ops,
      final.concrete = out ∧
      PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now dev0 ops out.dev ∧
      inv final := by
  obtain ⟨mid, ended, run, settled, -⟩ := run
  refine spec.settled settled ?_
  cases run with
  | @full stack ip dev _ _ lower ended =>
    have hDrain := lower_drain_reaches_and_tx inv spec.lowerStep lower startPt rfl rfl hReach hTx hInv
    generalize same :
      ({ startPt.concrete with
         ifaceState := { startPt.concrete.ifaceState with stack },
         dev := dev } : State) = outState at hDrain
    cases hDrain with
    | @blocked point ops hR hT hI =>
      obtain ⟨final, atEnd, reached, live⟩ := spec.expired same.symm hR hI ended
      have devEq : dev = point.concrete.dev := congrArg EgressState.dev same
      exact ⟨final, ops, atEnd, reached, devEq.symm ▸ hT, live⟩
  | @ready _ stack dev _ _ _ _ lower turns =>
    have hDrain := lower_drain_reaches_and_tx inv spec.lowerStep lower startPt rfl rfl hReach hTx hInv
    generalize hOut :
      ({ startPt.concrete with
         ifaceState := { startPt.concrete.ifaceState with stack },
         dev := dev } : State) = outState at hDrain
    cases hDrain with
    | @idle pre post ops hR hT hIdle hSock hIface hPre hPost =>
      have hCur : EgressCursor driver now tcp udp api initial inv dev0
          { startPt.concrete with
            ifaceState := { startPt.concrete.ifaceState with stack },
            dev := dev } := by
        rw [hOut]
        exact EgressCursor.afterLowerIdle hR hT hIdle hSock hIface hPre hPost
      exact until_run_history spec turns hCur (spec.readyAfterLowerDrain startPt hInv lower)

/-- From a point of `inv`, a pull phase leads to a point of `entry`, where the next phase of egress starts. The
settings of the interface are `cx`. -/
abbrev PullEnters (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Machines.Calls.Api Layers Q A) (initial : Layers) (cx : iface.context.Context)
    (inv entry : Point → Prop) : Prop :=
  ∀ {point : Point} {quiet : Bool} {face : iface.InterfaceOf R MB} {set : Sockets}, inv point →
    point.concrete.ifaceState.cx = cx → PollReach tcp udp api initial point.joined →
    iface.InterfaceOf.pull_phase tcp udp point.concrete.ifaceState point.concrete.sockets = ok (quiet, face, set) →
    ∃ next : Point, next.concrete = ⟨face, point.concrete.dev, set⟩ ∧
      PollReach tcp udp api initial next.joined ∧ entry next

/-- From a point of `entry`, a phase of egress is one `PollReach` and one ordered `TxDeviceTrace`, and ends in `inv`. -/
abbrev PhaseReplays (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) (isIp : Bool)
    {Q A : Type} (api : Machines.Calls.Api Layers Q A) (initial : Layers) (entry inv : Point → Prop) : Prop :=
  ∀ {udpEmpty tcpIdle before changed resume : Bool} {first : Point} {last : State}, entry first →
    PollReach tcp udp api initial first.joined →
    PhaseRun driver now tcp udp isIp udpEmpty tcpIdle first.concrete before last changed resume →
    ∃ final ops, final.concrete = last ∧ PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now first.concrete.dev ops last.dev ∧ inv final

/-- The phases that are taken again, each behind its pull phase. -/
private theorem resume_run_history
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {cx : iface.context.Context} {inv entry : Point → Prop} {start out : State}
    (pull : PullEnters tcp udp api initial cx inv entry)
    (phase : PhaseReplays driver now tcp udp isIp api initial entry inv)
    (run : ResumeRun driver now tcp udp isIp start out) :
    ∀ {point : Point}, point.concrete = start → start.ifaceState.cx = cx →
      PollReach tcp udp api initial point.joined → inv point →
      ∃ final ops, final.concrete = out ∧ PollReach tcp udp api initial final.joined ∧
        TxDeviceTrace driver now start.dev ops out.dev ∧ inv final := by
  induction run with
  | stop pulled ran =>
    rintro point rfl same reached live
    obtain ⟨⟨_, _, _⟩, rfl, reached, enters⟩ := pull live same reached pulled
    have ended := phase enters reached ran
    exact ended
  | again pulled ran _ rest =>
    rintro point rfl same reached live
    obtain ⟨⟨_, _, _⟩, rfl, reached, enters⟩ := pull live same reached pulled
    obtain ⟨mid, ops, at_, reached, sent, live⟩ := phase enters reached ran
    have kept := ((egress_steps_keep_apart _ isIp).phase ran rfl).trans (pull_phase_keeps_apart pulled)
    obtain ⟨final, more, last, reached, sent', live⟩ := rest at_ ((congrArg (·.1) kept).trans same) reached live
    exact ⟨final, ops ++ more, last, reached, sent.append sent', live⟩

/-- The whole egress loop as one `PollReach` and one ordered `TxDeviceTrace`: its first phase, and the phases that are
taken again. -/
theorem egress_loop_history_of_phases
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty : Bool} {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv entry : Point → Prop} {start : Point} {out : State} {before changed : Bool}
    (pull : PullEnters tcp udp api initial start.concrete.ifaceState.cx inv entry)
    (phase : PhaseReplays driver now tcp udp isIp api initial entry inv)
    (reach : PollReach tcp udp api initial start.joined) (enters : entry start)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start.concrete out before changed) :
    ∃ final ops, final.concrete = out ∧ PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now start.concrete.dev ops out.dev ∧ inv final := by
  obtain ⟨_, _, resume, _, blocking, tail⟩ := run
  obtain ⟨mid, ops, at_, reached, sent, live⟩ := phase enters reach blocking
  cases resume with
  | false => cases tail; exact ⟨mid, ops, at_, reached, sent, live⟩
  | true =>
    have kept := congrArg (·.1) ((egress_steps_keep_apart _ isIp).phase blocking rfl)
    obtain ⟨final, more, last, reached, sent', live⟩ := resume_run_history pull phase tail at_ kept reached live
    exact ⟨final, ops ++ more, last, reached, sent.append sent', live⟩

/-- The loop over a stable scheduler, whose invariant each pull phase keeps. -/
theorem egress_loop_history
    {phase : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty : Bool}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop}
    {startPt : Point} {out : State} {before changed : Bool}
    (egressSpec : ∀ udpEmpty tcpIdle, EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase)
    (pull : PullEnters tcp udp api initial startPt.concrete.ifaceState.cx inv inv)
    (hReach : PollReach tcp udp api initial startPt.joined)
    (hInv : inv startPt)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty startPt.concrete out before changed) :
    ∃ final ops,
      final.concrete = out ∧
      PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now startPt.concrete.dev ops out.dev ∧
      inv final :=
  egress_loop_history_of_phases pull
    (fun live reached ran => until_blocked_history (egressSpec _ _) reached (.nil _) live ran) hReach hInv run

/-- End-to-end public poll composition: combines an entry/receive prefix receipt
(`pollBeforeEgress`), `egress_loop_history` (with paired ordered `TxDeviceTrace`),
and a closing sweep receipt (`finish_egress_poll`) into `PollReach`, `RxDeviceTrace`,
`TxDeviceTrace`, observational row agreement `RelatedByRows`, and `rfc final`. -/
theorem public_poll_history_and_rfc
    {phase : Option (State → Prop)}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {rfc : Layers → Prop}
    {initial : Layers} {start out : State}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (inv : Input → Point → Prop)
    (headline : ∀ final, PollReach tcp udp api initial final → rfc final)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (prefixMatch : ∀ input,
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ entryPt : Point,
        entryPt.concrete = input.state ∧
        PollReach tcp udp api initial entryPt.joined ∧
        inv input entryPt)
    (egressSpec : ∀ input udpEmpty tcpIdle,
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle api initial (inv input) phase)
    (pull : ∀ input, pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters tcp udp api initial input.state.ifaceState.cx (inv input) (inv input))
    (closingMatch : ∀ input (midPt : Point) swept,
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      inv input midPt →
      PollReach tcp udp api initial midPt.joined →
      sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets = ok (swept, out.sockets) →
      midPt.concrete.ifaceState = out.ifaceState →
      midPt.concrete.dev = out.dev →
      ∃ control final,
        PollReach tcp udp api midPt.joined final ∧
        RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          out.ifaceState out.sockets control final) :
    ∃ input rx tx control final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp api initial final ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets control final ∧
      rfc final := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, _, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, hRx, hFlag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨entryPt, hEntryConc, hEntryReach, hEntryInv⟩ := prefixMatch input prepared
  have hEgress' : EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      entryPt.concrete mid input.received changed := by
    simpa only [hEntryConc] using egress
  obtain ⟨midPt, tx, hMidConc, hMidReach, hTx, hMidInv⟩ :=
    egress_loop_history (fun _ _ => egressSpec input _ _ prepared) (hEntryConc ▸ pull input prepared)
      hEntryReach hEntryInv hEgress'
  have hSweep' : sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets =
      ok (swept, out.sockets) := by
    simpa only [hMidConc] using sweep
  have hIface' : midPt.concrete.ifaceState = out.ifaceState := by rw [hMidConc, ifaceEq]
  have hDev' : midPt.concrete.dev = out.dev := by rw [hMidConc, devEq]
  obtain ⟨control, final, hCloseReach, hRel⟩ :=
    closingMatch input midPt swept prepared hMidInv hMidReach hSweep' hIface' hDev'
  have hFinalReach : PollReach tcp udp api initial final := PollReach.append hMidReach hCloseReach
  have hTx' : TxDeviceTrace driver input.now input.state.dev tx out.dev := by
    rw [← hEntryConc, ← devEq]
    exact hTx
  exact ⟨input, rx, tx, control, final, prepared, hRx, hFlag, hTx', hFinalReach, hRel,
    headline final hFinalReach⟩

#print axioms egress_round_history
#print axioms until_run_history
#print axioms until_blocked_history
#print axioms pull_after_retry_history
#print axioms resume_run_history
#print axioms egress_loop_history
#print axioms public_poll_history_and_rfc

end StackGlue.Poll
