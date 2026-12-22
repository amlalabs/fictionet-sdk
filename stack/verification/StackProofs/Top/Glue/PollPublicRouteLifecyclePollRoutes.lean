import StackProofs.Top.Glue.PollPublicRouteLifecyclePollEgressSteps
import StackProofs.Top.Glue.PollReceivePrep

/-! # Installed static-route preservation across `InterfaceOf.poll`

Combines `receive_frames_keeps_installed_routes`,
`pull_phase_keeps_installed_routes`, and egress-step preservation into
`egress_loop_keeps_installed_routes` and `poll_keeps_installed_routes`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section PollInstalledRoutes

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

theorem egress_loop_keeps_installed_routes {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    SameInstalledRoutes start.ifaceState.stack.ip.host out.ifaceState.stack.ip.host ∧
      out.ifaceState.cx = start.ifaceState.cx ∧ out.ifaceState.changed = start.ifaceState.changed := by
  have hTurn : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
      {tcpDue udpMay changed marked : Bool} {went : iface.Went},
      iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) changed =
        ok (went, s', dev', set', marked) →
      SameInstalledRoutes s.stack.ip.host s'.stack.ip.host ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
    intro s s' dev dev' set set' tcpDue udpMay changed marked went ht
    have hTcpRun : ∀ {udpMay' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
        {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
        TcpTurnRun isIp driver tcp udp now udpMay' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
        SameInstalledRoutes s0.stack.ip.host s1.stack.ip.host ∧ s1.cx = s0.cx ∧ s1.changed = s0.changed := by
      intro _ _ _ _ _ _ _ _ _ _ hr
      induction hr with
      | stop _ step | sentIdle step _ _ _ | sentYield step _ _ | sentYieldWake step _ _ _ _ =>
        exact tcp_step_keeps_installed_routes isIp driver tcp udp step
      | sentMore step _ _ _ ih | sentMoreWake step _ _ _ _ _ ih =>
        obtain ⟨hr1, hcx1, hch1⟩ := tcp_step_keeps_installed_routes isIp driver tcp udp step
        exact ⟨hr1.trans ih.1, ih.2.1.trans hcx1, ih.2.2.trans hch1⟩
    have hUdpRun : ∀ {tcpDue' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
        {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
        UdpTurnRun isIp driver tcp udp now tcpDue' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
        SameInstalledRoutes s0.stack.ip.host s1.stack.ip.host ∧ s1.cx = s0.cx ∧ s1.changed = s0.changed := by
      intro _ _ _ _ _ _ _ _ _ _ hr
      induction hr with
      | stop _ step | sentYield step _ =>
        exact udp_step_keeps_installed_routes isIp driver tcp udp step
      | sentMore step _ _ ih =>
        obtain ⟨hr1, hcx1, hch1⟩ := udp_step_keeps_installed_routes isIp driver tcp udp step
        exact ⟨hr1.trans ih.1, ih.2.1.trans hcx1, ih.2.2.trans hch1⟩
    unfold iface.egress.InterfaceOf.turn at ht
    obtain ⟨firstTcp, -, ht⟩ := Library.bind_ok_inv ht
    cases firstTcp with
    | true =>
      simp only [↓reduceIte] at ht
      obtain ⟨⟨s1, _, _, _, w1⟩, hFirst, ht⟩ := Library.bind_ok_inv ht; simp only [Std.uncurry_apply_pair] at ht
      have h1 : SameInstalledRoutes s.stack.ip.host s1.stack.ip.host ∧ s1.cx = s.cx ∧ s1.changed = s.changed := by
        cases tcpDue with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
          obtain ⟨rfl, -⟩ := hFirst; exact ⟨SameInstalledRoutes.refl _, rfl, rfl⟩
        | true =>
          simp only [↓reduceIte] at hFirst
          obtain ⟨⟨_, _, _, _, _⟩, hrun, hFirst⟩ := Library.bind_ok_inv hFirst
          simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
          obtain ⟨rfl, -⟩ := hFirst
          obtain ⟨_, _, _, hRun, _, _, -⟩ := tcp_turn_to_run hrun
          exact hTcpRun hRun
      cases w1 with
      | Sent | Retry | Full => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj ht); exact h1
      | Nothing =>
        cases udpMay with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ht
          obtain ⟨-, rfl, -⟩ := ht; exact h1
        | true =>
          simp only [↓reduceIte] at ht
          obtain ⟨_, hRun, _⟩ := udp_turn_to_run ht
          obtain ⟨hr2, hcx2, hch2⟩ := hUdpRun hRun
          exact ⟨h1.1.trans hr2, hcx2.trans h1.2.1, hch2.trans h1.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨⟨s1, _, _, _, w1⟩, hFirst, ht⟩ := Library.bind_ok_inv ht; simp only [Std.uncurry_apply_pair] at ht
      have h1 : SameInstalledRoutes s.stack.ip.host s1.stack.ip.host ∧ s1.cx = s.cx ∧ s1.changed = s.changed := by
        cases udpMay with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
          obtain ⟨rfl, -⟩ := hFirst; exact ⟨SameInstalledRoutes.refl _, rfl, rfl⟩
        | true =>
          simp only [↓reduceIte] at hFirst
          obtain ⟨⟨_, _, _, _, _⟩, hrun, hFirst⟩ := Library.bind_ok_inv hFirst
          simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
          obtain ⟨rfl, -⟩ := hFirst
          obtain ⟨_, hRun, _⟩ := udp_turn_to_run hrun
          exact hUdpRun hRun
      cases w1 with
      | Sent | Retry | Full => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj ht); exact h1
      | Nothing =>
        cases tcpDue with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ht
          obtain ⟨-, rfl, -⟩ := ht; exact h1
        | true =>
          simp only [↓reduceIte] at ht
          obtain ⟨_, _, _, hRun, _, _, -⟩ := tcp_turn_to_run ht
          obtain ⟨hr2, hcx2, hch2⟩ := hTcpRun hRun
          exact ⟨h1.1.trans hr2, hcx2.trans h1.2.1, hch2.trans h1.2.2⟩
  have hRound : ∀ {tcpIdle : Bool} {s : State} {b : Bool} {adv},
      egressRound isIp udpEmpty tcpIdle driver now tcp udp s b = ok adv →
      match adv with
      | .next s' _ => SameInstalledRoutes s.ifaceState.stack.ip.host s'.ifaceState.stack.ip.host ∧
          s'.ifaceState.cx = s.ifaceState.cx ∧ s'.ifaceState.changed = s.ifaceState.changed
      | .stop s' _ _ => SameInstalledRoutes s.ifaceState.stack.ip.host s'.ifaceState.stack.ip.host ∧
          s'.ifaceState.cx = s.ifaceState.cx ∧ s'.ifaceState.changed = s.ifaceState.changed := by
    intro tcpIdle s b adv hr
    unfold egressRound egressRoundBody at hr
    pop hr; pop hr; pop2 hr
    split at hr
    · obtain ⟨⟨went, _, _, _, _⟩, hturn, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
      obtain ⟨hr1, hcx1, hch1⟩ := hTurn hturn
      cases went with
      | Sent | Nothing | Full => cases Library.ok_inj hr; exact ⟨hr1, hcx1, hch1⟩
      | Retry =>
        obtain ⟨⟨lw, _, _⟩, hlow, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        have hr2 := hr1.trans (lower_step_keeps_installed_routes hlow)
        cases lw with
        | Retry | Nothing | Full => cases Library.ok_inj hr; exact ⟨hr2, hcx1, hch1⟩
        | Sent =>
          obtain ⟨⟨cont, _, _, _⟩, hdrain, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
          have hrun := lower_drain_to_run hdrain
          have hDrEq := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj (hdrain.symm.trans (lower_drain_of_run hrun)))).2).1
          have hr3 := hr2.trans (lower_drain_keeps_installed_routes hrun)
          cases cont with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases Library.ok_inj hr
            exact ⟨hr3, by rw [hDrEq]; exact hcx1, by rw [hDrEq]; exact hch1⟩
          | true =>
            simp only [↓reduceIte] at hr
            obtain ⟨tf, -, hr⟩ := Library.bind_ok_inv hr
            cases tf with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases Library.ok_inj hr
              exact ⟨hr3, by rw [hDrEq]; exact hcx1, by rw [hDrEq]; exact hch1⟩
            | true =>
              simp only [↓reduceIte] at hr; pop hr; pop hr; cases Library.ok_inj hr
              exact ⟨hr3, by rw [hDrEq]; exact hcx1, by rw [hDrEq]; exact hch1⟩
    · cases Library.ok_inj hr; exact ⟨SameInstalledRoutes.refl _, rfl, rfl⟩
  have hUntil : ∀ {tcpIdle : Bool} {s0 out0 : State} {b0 ch0 res0 : Bool},
      UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s0 b0 out0 ch0 res0 →
      SameInstalledRoutes s0.ifaceState.stack.ip.host out0.ifaceState.stack.ip.host ∧
        out0.ifaceState.cx = s0.ifaceState.cx ∧ out0.ifaceState.changed = s0.ifaceState.changed := by
    intro tcpIdle s0 out0 b0 ch0 res0 hu
    induction hu with
    | stop h => exact hRound h
    | next h _ ih =>
      obtain ⟨hr1, hcx1, hch1⟩ := hRound h
      exact ⟨hr1.trans ih.1, ih.2.1.trans hcx1, ih.2.2.trans hch1⟩
  have hPhase : ∀ {tcpIdle : Bool} {s0 out0 : State} {b0 ch0 res0 : Bool},
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle s0 b0 out0 ch0 res0 →
      SameInstalledRoutes s0.ifaceState.stack.ip.host out0.ifaceState.stack.ip.host ∧
        out0.ifaceState.cx = s0.ifaceState.cx ∧ out0.ifaceState.changed = s0.ifaceState.changed := by
    intro tcpIdle s0 out0 b0 ch0 res0 hp
    cases hp with
    | full lower => exact ⟨lower_drain_keeps_installed_routes lower, rfl, rfl⟩
    | ready lower turns =>
      obtain ⟨hr2, hcx2, hch2⟩ := hUntil turns
      exact ⟨(lower_drain_keeps_installed_routes lower).trans hr2, hcx2, hch2⟩
  have hResume : ∀ {tcpIdle : Bool} {s0 out0 : State},
      ResumeRun driver now tcp udp isIp udpEmpty tcpIdle s0 out0 →
      SameInstalledRoutes s0.ifaceState.stack.ip.host out0.ifaceState.stack.ip.host ∧
        out0.ifaceState.cx = s0.ifaceState.cx ∧ out0.ifaceState.changed = s0.ifaceState.changed := by
    intro tcpIdle s0 out0 hres
    induction hres with
    | @stop st _ ready _ _ phase =>
      have h := hPhase (egress_phase_to_run (start := { st with sockets := ready }) phase)
      exact h
    | @again st _ _ ready _ _ phase _ ih =>
      obtain ⟨hr1, hcx1, hch1⟩ := hPhase (egress_phase_to_run (start := { st with sockets := ready }) phase)
      exact ⟨hr1.trans ih.1, ih.2.1.trans hcx1, ih.2.2.trans hch1⟩
  obtain ⟨tcpIdle, mid, resume, _, phase, finish⟩ := run
  obtain ⟨hr1, hcx1, hch1⟩ := hPhase phase
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at finish
    rw [finish]; exact ⟨hr1, hcx1, hch1⟩
  | true =>
    simp only [↓reduceIte] at finish
    obtain ⟨hr2, hcx2, hch2⟩ := hResume finish
    exact ⟨hr1.trans hr2, hcx2.trans hcx1, hch2.trans hch1⟩

/-- Every completed public `InterfaceOf.poll` starting from `changed = false`
preserves all installed IPv4/IPv6 static routes, route-table limits, interface
context, and `changed = false`. -/
theorem poll_keeps_installed_routes
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (hNotChanged : start.ifaceState.changed = false)
    (ran : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    SameInstalledRoutes start.ifaceState.stack.ip.host out.ifaceState.stack.ip.host ∧
      out.ifaceState.cx = start.ifaceState.cx ∧ out.ifaceState.changed = false := by
  have hFinish : ∀ {isIp : Bool} {s0 : iface.InterfaceOf R MB} {now0 : time.Instant}
      {dev0 : D} {ss0 : Socks} {rec0 udpE0 : Bool},
      iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp s0 now0 dev0 ss0 rec0 udpE0 =
        ok (answer, out.toTuple) →
      SameInstalledRoutes s0.stack.ip.host out.ifaceState.stack.ip.host ∧
        out.ifaceState.cx = s0.cx ∧ out.ifaceState.changed = s0.changed := by
    intro isIp s0 now0 dev0 ss0 rec0 udpE0 hfin
    obtain ⟨mid, _, _, egress, _, _, ifaceEq, _⟩ :=
      (finish_frame_cycle_iff (start := ⟨s0, dev0, ss0⟩) (out := out)).1 hfin
    obtain ⟨hr, hcx, hch⟩ := egress_loop_keeps_installed_routes egress
    rw [← ifaceEq]; exact ⟨hr, hcx, hch⟩
  have hRxPullFinish : ∀ {isIp : Bool} {s0 : iface.InterfaceOf R MB} {now0 : time.Instant}
      {dev0 : D} {ss0 : Socks},
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp s0 ss0
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp state now0 dev0 sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp state now0 dev sockets received udpEmpty) =
        ok (answer, out.toTuple) →
      SameInstalledRoutes s0.stack.ip.host out.ifaceState.stack.ip.host ∧
        out.ifaceState.cx = s0.cx ∧ out.ifaceState.changed = s0.changed := by
    intro isIp s0 now0 dev0 ss0 hrun
    obtain ⟨⟨_, _, _⟩, hpull0, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨⟨_, _, _, _⟩, hrx, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨⟨_, _, _⟩, hpull, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨hr0, hcx0, hch0⟩ := pull_phase_keeps_installed_routes tcp udp hpull0
    obtain ⟨hr1, hcx1, hch1⟩ := receive_frames_keeps_installed_routes isIp false driver tcp udp hrx
    obtain ⟨hr2, hcx2, hch2⟩ := pull_phase_keeps_installed_routes tcp udp hpull
    obtain ⟨hr3, hcx3, hch3⟩ := hFinish hrun
    exact ⟨((hr0.trans hr1).trans hr2).trans hr3, hcx3.trans (hcx2.trans (hcx1.trans hcx0)),
      hch3.trans (hch2.trans (hch1.trans hch0))⟩
  have hPollMed : ∀ {isIp : Bool},
      iface.InterfaceOf.poll_medium isIp driver tcp udp start.ifaceState timestamp start.dev start.sockets =
        ok (answer, out.toTuple) →
      SameInstalledRoutes start.ifaceState.stack.ip.host out.ifaceState.stack.ip.host ∧
        out.ifaceState.cx = start.ifaceState.cx ∧ out.ifaceState.changed = false := by
    intro isIp hm
    rw [poll_medium_eq] at hm
    obtain ⟨⟨now, s1⟩, hAdv, hm⟩ := Library.bind_ok_inv hm
    simp only [Std.uncurry_apply_pair] at hm
    have hAdvFields : s1.stack.ip = start.ifaceState.stack.ip ∧ s1.cx = start.ifaceState.cx ∧
        s1.changed = start.ifaceState.changed := by
      obtain ⟨_, _, hExact, _, hChg, hCx, hStack, _, _, _, _⟩ :=
        advance_time_related start.ifaceState timestamp start.sockets
          (joined := joinedView start.ifaceState start.sockets initControl) rfl
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hAdv.symm.trans hExact)
      exact ⟨congrArg (·.ip) hStack, hCx, hChg⟩
    obtain ⟨s2, hRoutes, hm1⟩ := Library.bind_ok_inv hm
    have hs2Eq : s2 = s1 := by
      rw [hAdvFields.2.2, hNotChanged] at hRoutes
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRoutes
      exact hRoutes.symm
    subst hs2Eq
    have hm2 := hm1
    split at hm2
    · obtain ⟨boot, -, hm2⟩ := Library.bind_ok_inv hm2
      cases boot with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm2
        pop hm2
        obtain ⟨hr, hcx, hch⟩ := hRxPullFinish hm2
        exact ⟨by rw [← hAdvFields.1]; exact hr, hcx.trans hAdvFields.2.1,
          hch.trans (hAdvFields.2.2.trans hNotChanged)⟩
      | true =>
        simp only [↓reduceIte] at hm2
        unfold iface.InterfaceOf.acquisition_poll at hm2
        pop2 hm2
        obtain ⟨⟨_, _, _⟩, hpull1, hm2⟩ := Library.bind_ok_inv hm2
        simp only [Std.uncurry_apply_pair] at hm2
        obtain ⟨hr1, hcx1, hch1⟩ := pull_phase_keeps_installed_routes tcp udp hpull1
        pop2 hm2
        obtain ⟨_, hset1, hm2⟩ := Library.bind_ok_inv hm2
        have hr2 := hr1.trans (set_acquiring4_keeps_installed_routes hset1)
        obtain ⟨⟨_, _, _, _⟩, hrx, hm2⟩ := Library.bind_ok_inv hm2
        simp only [Std.uncurry_apply_pair] at hm2
        obtain ⟨hr3, hcx3, hch3⟩ := receive_frames_keeps_installed_routes false true driver tcp udp hrx
        obtain ⟨_, hset2, hm2⟩ := Library.bind_ok_inv hm2
        have hr4 := (hr2.trans hr3).trans (set_acquiring4_keeps_installed_routes hset2)
        obtain ⟨⟨_, s5, _⟩, hpull2, hm2⟩ := Library.bind_ok_inv hm2
        simp only [Std.uncurry_apply_pair] at hm2
        obtain ⟨hr5, hcx5, hch5⟩ := pull_phase_keeps_installed_routes tcp udp hpull2
        obtain ⟨med2, -, hm2⟩ := Library.bind_ok_inv hm2
        have hfin : SameInstalledRoutes s5.stack.ip.host out.ifaceState.stack.ip.host ∧
            out.ifaceState.cx = s5.cx ∧ out.ifaceState.changed = s5.changed := by
          cases med2 with
          | true => simp only [↓reduceIte] at hm2; exact hFinish hm2
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hm2; exact hFinish hm2
        exact ⟨by rw [← hAdvFields.1]; exact (hr4.trans hr5).trans hfin.1,
          hfin.2.1.trans (hcx5.trans (hcx3.trans (hcx1.trans hAdvFields.2.1))),
          hfin.2.2.trans (hch5.trans (hch3.trans (hch1.trans (hAdvFields.2.2.trans hNotChanged))))⟩
    · obtain ⟨hr, hcx, hch⟩ := hRxPullFinish hm2
      exact ⟨by rw [← hAdvFields.1]; exact hr, hcx.trans hAdvFields.2.1,
        hch.trans (hAdvFields.2.2.trans hNotChanged)⟩
  unfold iface.InterfaceOf.poll at ran
  obtain ⟨isIp, -, ran⟩ := Library.bind_ok_inv ran
  cases isIp with
  | true => simp only [↓reduceIte] at ran; exact hPollMed ran
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at ran; exact hPollMed ran

end PollInstalledRoutes

#print axioms egress_loop_keeps_installed_routes
#print axioms poll_keeps_installed_routes

end StackGlue.Poll
