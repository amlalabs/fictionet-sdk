import StackProofs.Top.Glue.PollPublicReachedSettingsIpSend

/-! # The egress loop keeps what every IP call keeps -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize} {P : StackEffect.StackIp R MB → Prop} {D TM UM TE UE B G C O U P' Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P' Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P' Rows Addr

section Loop

variable (keep : IpSendKeeper P) {isIp udpEmpty : Bool} {driver : device.Device D} {now : time.Instant}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P' Rows Addr}

include keep

private theorem turn_keeps_ip_property : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went},
    iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked) →
    IpKept P s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  intro s s' dev dev' set set' tcpDue udpMay changed marked went ht
  have hTcpRun : ∀ {udpMay' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      TcpTurnRun isIp driver tcp udp now udpMay' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      IpKept P s0.stack.ip s1.stack.ip ∧ s1.cx = s0.cx ∧ s1.changed = s0.changed := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentIdle step _ _ _ | sentYield step _ _ | sentYieldWake step _ _ _ _ =>
      exact tcp_step_keeps_ip_property keep isIp driver tcp udp step
    | sentMore step _ _ _ ih | sentMoreWake step _ _ _ _ _ ih =>
      obtain ⟨hr1, hcx1, hch1⟩ := tcp_step_keeps_ip_property keep isIp driver tcp udp step
      exact ⟨hr1.trans ih.1, ih.2.1.trans hcx1, ih.2.2.trans hch1⟩
  have hUdpRun : ∀ {tcpDue' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      UdpTurnRun isIp driver tcp udp now tcpDue' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      IpKept P s0.stack.ip s1.stack.ip ∧ s1.cx = s0.cx ∧ s1.changed = s0.changed := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentYield step _ =>
      exact udp_step_keeps_ip_property keep isIp driver tcp udp step
    | sentMore step _ _ ih =>
      obtain ⟨hr1, hcx1, hch1⟩ := udp_step_keeps_ip_property keep isIp driver tcp udp step
      exact ⟨hr1.trans ih.1, ih.2.1.trans hcx1, ih.2.2.trans hch1⟩
  unfold iface.egress.InterfaceOf.turn at ht
  obtain ⟨firstTcp, -, ht⟩ := Library.bind_ok_inv ht
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at ht
    obtain ⟨⟨s1, _, _, _, w1⟩, hFirst, ht⟩ := Library.bind_ok_inv ht; simp only [Std.uncurry_apply_pair] at ht
    have h1 : IpKept P s.stack.ip s1.stack.ip ∧ s1.cx = s.cx ∧ s1.changed = s.changed := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst; exact ⟨IpKept.refl _, rfl, rfl⟩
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
    have h1 : IpKept P s.stack.ip s1.stack.ip ∧ s1.cx = s.cx ∧ s1.changed = s.changed := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst; exact ⟨IpKept.refl _, rfl, rfl⟩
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

private theorem egress_round_keeps_ip_property : ∀ {tcpIdle : Bool} {s : State} {b : Bool} {adv},
    egressRound isIp udpEmpty tcpIdle driver now tcp udp s b = ok adv →
    match adv with
    | .next s' _ => IpKept P s.ifaceState.stack.ip s'.ifaceState.stack.ip ∧
        s'.ifaceState.cx = s.ifaceState.cx ∧ s'.ifaceState.changed = s.ifaceState.changed
    | .stop s' _ _ => IpKept P s.ifaceState.stack.ip s'.ifaceState.stack.ip ∧
        s'.ifaceState.cx = s.ifaceState.cx ∧ s'.ifaceState.changed = s.ifaceState.changed := by
  intro tcpIdle s b adv hr
  unfold egressRound egressRoundBody at hr
  pop hr; pop hr; pop2 hr
  split at hr
  · obtain ⟨⟨went, _, _, _, _⟩, hturn, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
    obtain ⟨hr1, hcx1, hch1⟩ := turn_keeps_ip_property keep hturn
    cases went with
    | Sent | Nothing | Full => cases Library.ok_inj hr; exact ⟨hr1, hcx1, hch1⟩
    | Retry =>
      obtain ⟨⟨lw, _, _⟩, hlow, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
      have hr2 := hr1.trans (native_lower_step_keeps_ip_property keep.toIpLowerKeeper hlow)
      cases lw with
      | Retry | Nothing => cases Library.ok_inj hr; exact ⟨hr2, hcx1, hch1⟩
      | Full =>
        obtain ⟨_, pulled, hr⟩ := Library.bind_ok_inv hr
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          (cases Library.ok_inj hr; exact ⟨hr2, hcx1, hch1⟩)
      | Sent =>
        obtain ⟨⟨cont, _, _, _⟩, hdrain, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        have hrun := lower_drain_to_run hdrain
        have hDrEq := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj (hdrain.symm.trans (lower_drain_of_run hrun)))).2).1
        have hr3 := hr2.trans (lower_drain_keeps_ip_property keep hrun)
        obtain ⟨_, pulled, hr⟩ := Library.bind_ok_inv hr
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          cases cont <;> (cases Library.ok_inj hr; exact ⟨hr3, by rw [hDrEq]; exact hcx1, by rw [hDrEq]; exact hch1⟩)
  · cases Library.ok_inj hr; exact ⟨IpKept.refl _, rfl, rfl⟩

/-- The rounds after a drain that goes on. -/
theorem egress_rounds_keep_ip_property : ∀ {tcpIdle : Bool} {s0 out0 : State} {b0 ch0 res0 : Bool},
    UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s0 b0 out0 ch0 res0 →
    IpKept P s0.ifaceState.stack.ip out0.ifaceState.stack.ip ∧
      out0.ifaceState.cx = s0.ifaceState.cx ∧ out0.ifaceState.changed = s0.ifaceState.changed := by
  intro tcpIdle s0 out0 b0 ch0 res0 hu
  induction hu with
  | stop h => exact egress_round_keeps_ip_property keep h
  | next h _ ih =>
    obtain ⟨hr1, hcx1, hch1⟩ := egress_round_keeps_ip_property keep h
    exact ⟨hr1.trans ih.1, ih.2.1.trans hcx1, ih.2.2.trans hch1⟩

private theorem egress_phase_keeps_ip_property : ∀ {tcpIdle : Bool} {s0 out0 : State} {b0 ch0 res0 : Bool},
    UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle s0 b0 out0 ch0 res0 →
    IpKept P s0.ifaceState.stack.ip out0.ifaceState.stack.ip ∧
      out0.ifaceState.cx = s0.ifaceState.cx ∧ out0.ifaceState.changed = s0.ifaceState.changed := by
  intro tcpIdle s0 out0 b0 ch0 res0 hp
  cases hp with
  | full lower ended => exact ⟨(lower_drain_keeps_ip_property keep lower).trans (keep.expire ended), rfl, rfl⟩
  | ready lower turns =>
    obtain ⟨hr2, hcx2, hch2⟩ := egress_rounds_keep_ip_property keep turns
    exact ⟨(lower_drain_keeps_ip_property keep lower).trans hr2, hcx2, hch2⟩

/-- The phases after one that ended in a retry. -/
theorem resume_egress_keeps_ip_property : ∀ {tcpIdle : Bool} {s0 out0 : State},
    ResumeRun driver now tcp udp isIp udpEmpty tcpIdle s0 out0 →
    IpKept P s0.ifaceState.stack.ip out0.ifaceState.stack.ip ∧
      out0.ifaceState.cx = s0.ifaceState.cx ∧ out0.ifaceState.changed = s0.ifaceState.changed := by
  intro tcpIdle s0 out0 hres
  induction hres with
  | @stop st _ ready _ _ phase =>
    have h := egress_phase_keeps_ip_property keep (egress_phase_to_run (start := { st with sockets := ready }) phase)
    exact h
  | @again st _ _ ready _ _ phase _ ih =>
    obtain ⟨hr1, hcx1, hch1⟩ := egress_phase_keeps_ip_property keep (egress_phase_to_run (start := { st with sockets := ready }) phase)
    exact ⟨hr1.trans ih.1, ih.2.1.trans hcx1, ih.2.2.trans hch1⟩

theorem egress_loop_keeps_ip_property {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    IpKept P start.ifaceState.stack.ip out.ifaceState.stack.ip ∧
      out.ifaceState.cx = start.ifaceState.cx ∧ out.ifaceState.changed = start.ifaceState.changed := by
  obtain ⟨tcpIdle, mid, resume, _, phase, finish⟩ := run
  obtain ⟨hr1, hcx1, hch1⟩ := egress_phase_keeps_ip_property keep phase
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at finish
    rw [finish]; exact ⟨hr1, hcx1, hch1⟩
  | true =>
    simp only [↓reduceIte] at finish
    obtain ⟨hr2, hcx2, hch2⟩ := resume_egress_keeps_ip_property keep finish
    exact ⟨hr1.trans hr2, hcx2.trans hcx1, hch2.trans hch1⟩

end Loop

end StackGlue.Poll
