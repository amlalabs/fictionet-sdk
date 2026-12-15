import StackProofs.Top.Glue.PollEgressLinkClockLeaves
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollEgressFrameSteps
import StackProofs.Top.Glue.PollLowerStepReplay

/-! Pure native `LowerStackReady` leaf preservation lemmas for
`InterfaceOf.lower_step` (including `.Nothing`), `LowerDrain`,
`InterfaceOf.tcp_step`, and `InterfaceOf.udp_step` (including `.Retry`
intermediates with no `PollReach` claim).

Independent of Link history, device grant laws, `LayerStatesLive`, and Lanes
16–17. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem sync_link_due_keeps_ready {s s' : Stack R MB}
    (h : Stack.sync_link_due s = ok s')
    (hl : s.link.now.val ≤ s.last_now.val) (hi : s.ip.host.now.val ≤ s.last_now.val) :
    LowerStackReady s' ∧ s'.last_now = s.last_now := by
  obtain ⟨_, hdue⟩ := sync_link_due_preserves h
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> (cases Library.ok_inj h; exact ⟨⟨hdue, hl, hi⟩, rfl⟩)

private theorem ready_turn {s : Stack R MB} {t : layer.Turn} (hr : LowerStackReady s) :
    LowerStackReady { s with turn := t } :=
  ⟨hr.linkDue, hr.linkClock, hr.ipClock⟩

/-! ## Section 1: Lower-step readiness (`InterfaceOf.lower_step` & `LowerDrain`) -/

/-- `tx.Stack.prepare_link` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_link_keeps_ready {s mid : Stack R MB} {o : Option tx.LinkPlan}
    (h : tx.Stack.prepare_link s = ok (o, mid)) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.prepare_link at h
  obtain ⟨⟨next, l1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hl1 := link_prepare_clock_le hprep hr.linkClock le_rfl
  obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
  obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl1 hr.ipClock
  cases next with
  | none => cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩
  | some _ => dsimp only at h; split at h <;> (cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩)

/-- `tx.Stack.prepare_ip` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_ip_keeps_ready {s mid : Stack R MB} {o : Option tx.IpStep}
    (h : tx.Stack.prepare_ip s = ok (o, mid)) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.prepare_ip at h
  obtain ⟨⟨oi, ip1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hip1 := ip_prepare_clock_le hprep hr.ipClock le_rfl
  cases oi with
  | none =>
    cases (Library.ok_pair_inj h).2
    exact ⟨⟨hr.linkDue, hr.linkClock, hip1⟩, rfl⟩
  | some _ =>
    obtain ⟨⟨sending, l1⟩, hhdr, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have hl1 : l1.now.val ≤ s.last_now.val := by rw [link_header_keeps_now hhdr]; exact hr.linkClock
    obtain ⟨⟨l2, ip2, _⟩, hbranch, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have hbr : l2.now.val ≤ s.last_now.val ∧ ip2.host.now.val ≤ s.last_now.val := by
      cases sending with
      | Now _ =>
        pop hbranch; pop hbranch
        simp only [ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨rfl, rfl, -⟩ := hbranch; exact ⟨hl1, hip1⟩
      | Later =>
        obtain ⟨⟨_, l3⟩, hwr, hbranch⟩ := Library.bind_ok_inv hbranch
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨rfl, rfl, -⟩ := hbranch
        exact ⟨link_want_retry_clock_le hwr hl1 le_rfl, hip1⟩
      | Never _ =>
        obtain ⟨ip3, huns, hbranch⟩ := Library.bind_ok_inv hbranch
        simp only [ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨rfl, rfl, -⟩ := hbranch
        exact ⟨hl1, by rw [ip_unsent_keeps_now huns]; exact hip1⟩
    obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hbr.1 hbr.2
    exact ⟨hr1, hn1⟩

/-- `tx.Stack.prepare_lower_ip` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_lower_ip_keeps_ready {s mid : Stack R MB} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower_ip s = ok (o, mid)) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hr1, hn1⟩ := prepare_ip_keeps_ready h1 hr
  cases o1 with
  | none => cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩
    | DrainLink retry =>
      obtain ⟨⟨next, s2⟩, hpl, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨hr2, hn2⟩ := prepare_link_keeps_ready hpl hr1
      obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
      have hs3r : LowerStackReady s3 ∧ s3.last_now = s2.last_now := by
        cases retry with
        | none => cases Library.ok_inj hs3; exact ⟨hr2, rfl⟩
        | some _ =>
          obtain ⟨⟨s4, _⟩, hs4, hs3'⟩ := Library.bind_ok_inv hs3
          have hs4Eq : s4 = s2 := by
            split_ifs at hs4
            · pop hs4; split_ifs at hs4
              · pop hs4; pop hs4; exact (Library.ok_pair_inj hs4).1.symm
              · exact (Library.ok_pair_inj hs4).1.symm
            · exact (Library.ok_pair_inj hs4).1.symm
          subst hs4Eq
          obtain ⟨ip', hdef, hs3''⟩ := Library.bind_ok_inv hs3'
          cases Library.ok_inj hs3''
          exact ⟨⟨hr2.linkDue, hr2.linkClock,
            by rw [ip_deferred_for_keeps_now hdef]; exact hr2.ipClock⟩, rfl⟩
      cases next <;> (cases (Library.ok_pair_inj h).2; exact ⟨hs3r.1, hs3r.2.trans (hn2.trans hn1)⟩)

/-- `tx.Stack.prepare_lower` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_lower_keeps_ready {s mid : Stack R MB} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower s = ok (o, mid)) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.prepare_lower at h
  obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    rw [ite_eq_left rfl] at h
    unfold tx.Stack.prepare_lower_link at h
    obtain ⟨⟨o1, s1⟩, hpl, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨hr1, hn1⟩ := prepare_link_keeps_ready hpl hr
    cases o1 with
    | some _ => cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩
    | none =>
      obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at h
        obtain ⟨hr2, hn2⟩ := prepare_lower_ip_keeps_ready h hr1
        exact ⟨hr2, hn2.trans hn1⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact ⟨⟨hr1.linkDue, hr1.linkClock, ip_host_path_mtu_clock_le hpmtu hr1.ipClock le_rfl⟩, hn1⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    obtain ⟨lAdv, hadv, h⟩ := Library.bind_ok_inv h
    have hrAdv : LowerStackReady { s with link := lAdv } := by
      have hl : lAdv.now.val ≤ s.last_now.val := link_advance_clock_le hadv hr.linkClock le_rfl
      rw [LinkEffect.advance_eq] at hadv; cases Library.ok_inj hadv
      exact ⟨hr.linkDue, hl, hr.ipClock⟩
    obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
    cases b1 with
    | true =>
      rw [ite_eq_left rfl] at h
      obtain ⟨hr2, hn2⟩ := prepare_lower_ip_keeps_ready h hrAdv
      exact ⟨hr2, hn2⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact ⟨⟨hrAdv.linkDue, hrAdv.linkClock, ip_host_path_mtu_clock_le hpmtu hrAdv.ipClock le_rfl⟩, rfl⟩

/-- `tx.Stack.emit_lower` preserves `LowerStackReady` and `last_now`. -/
theorem emit_lower_keeps_ready {s mid : Stack R MB} {step : tx.LowerStep} {buf out' : Slice U8}
    (h : tx.Stack.emit_lower s step buf = ok (mid, out')) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.emit_lower at h
  cases step with
  | Link _ =>
    unfold tx.Stack.emit_link at h; dsimp only at h
    split at h
    · pop2 h
      obtain ⟨⟨l1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨ip1, hlp, h⟩ := Library.bind_ok_inv h
      pop h
      obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
      have hl1 := link_emit_clock_le hemit hr.linkClock le_rfl
      have hi1 : ip1.host.now.val ≤ s.last_now.val := by
        rw [ip_lower_progress_keeps_now hlp]; exact hr.ipClock
      obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl1 hi1
      exact ⟨hr1, hn1⟩
    · cases (Library.ok_pair_inj h).1; exact ⟨hr, rfl⟩
  | Ip _ =>
    unfold tx.Stack.emit_ip at h; dsimp only at h
    split at h
    · pop2 h
      obtain ⟨⟨ip1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      pop2 h
      obtain ⟨⟨l1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      pop h
      obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
      have hl1 := link_wrap_clock_le hwrap hr.linkClock le_rfl
      have hi1 := ip_emit_clock_le hemit hr.ipClock le_rfl
      obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl1 hi1
      exact ⟨hr1, hn1⟩
    · cases (Library.ok_pair_inj h).1; exact ⟨hr, rfl⟩

/-- Every returned `InterfaceOf.lower_step` preserves `LowerStackReady` and
`last_now` unconditionally. -/
theorem lower_step_keeps_ready {driver : device.Device D} {now : time.Instant}
    {s next : Stack R MB} {dev nextDev : D} {ans : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (ans, next, nextDev))
    (hr : LowerStackReady s) :
    LowerStackReady next ∧ next.last_now = s.last_now := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  obtain ⟨hr1, hn1⟩ := prepare_lower_keeps_ready hprep hr
  cases plan with
  | none => cases Library.ok_inj step; exact ⟨hr1, hn1⟩
  | some lowerStep =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    pop step
    obtain ⟨⟨lent, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none => cases Library.ok_inj step; exact ⟨hr1, hn1⟩
    | some _ =>
      obtain ⟨⟨final, _⟩, hemit, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      pop step; cases Library.ok_inj step
      obtain ⟨hr2, hn2⟩ := emit_lower_keeps_ready hemit hr1
      exact ⟨hr2, hn2.trans hn1⟩

/-- The state returned by a lower `.Nothing` before the next transport or quiet
step preserves `LowerStackReady` and `last_now` unconditionally. -/
theorem lower_step_nothing_ready {driver : device.Device D} {now : time.Instant}
    {s next : Stack R MB} {dev nextDev : D}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Nothing, next, nextDev))
    (hr : LowerStackReady s) :
    LowerStackReady next ∧ next.last_now = s.last_now :=
  lower_step_keeps_ready step hr

/-- Every returned `LowerDrain` preserves `LowerStackReady` and `last_now`
unconditionally. -/
theorem lower_drain_keeps_ready {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked)
    (hr : LowerStackReady s) :
    LowerStackReady out ∧ out.last_now = s.last_now := by
  induction run with
  | idle step | blocked step | retry step => exact lower_step_keeps_ready step hr
  | sent step _ ih =>
    obtain ⟨hr1, hn1⟩ := lower_step_keeps_ready step hr
    obtain ⟨hr2, hn2⟩ := ih hr1
    exact ⟨hr2, hn2.trans hn1⟩

/-! ## Section 2: Transport-step readiness (`tcp_step`, `udp_step`, and `.Retry`) -/

/-- `tx.Stack.prepare_tcp_ip` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_tcp_ip_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip tcpMem st t = ok (step, st', t')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_tcp_ip at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨hr, rfl⟩
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ | Never _ =>
      pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩
    | Later =>
      obtain ⟨ip1, hw, h⟩ := Library.bind_ok_inv h
      pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact ⟨⟨hr.linkDue, hr.linkClock, by rw [ip_want_keeps_now hw]; exact hr.ipClock⟩, rfl⟩

/-- `tx.Stack.defer_tcp_eth` preserves `LowerStackReady` and `last_now` when
invoked at `now ≤ st.last_now`. -/
theorem defer_tcp_eth_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.defer_tcp_eth tcpMem st t now req = ok (st', t'))
    (hr : LowerStackReady st) (hn : now.val ≤ st.last_now.val) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.defer_tcp_eth at h
  obtain ⟨l1, hwant, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, l2⟩, hres, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  pop h
  obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
  pop h; cases (Library.ok_pair_inj h).1
  have hl2 : l2.now.val ≤ st.last_now.val := by
    rw [link_resolving_v6_keeps_now hres]; exact link_want_clock_le hwant hr.linkClock hn
  obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl2 hr.ipClock
  exact ⟨⟨hr1.linkDue, hr1.linkClock, hr1.ipClock⟩, hn1⟩

/-- `tx.Stack.prepare_tcp_eth` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_tcp_eth_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth tcpMem st t = ok (step, st', t')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_tcp_eth at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨hr, rfl⟩
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ =>
      obtain ⟨⟨st_to, l⟩, hto, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨hld, hla⟩ := send_to_keeps_due hto
      have hrL : LowerStackReady { st with link := l } :=
        ⟨by simpa [StackDueOk, hld, hla] using hr.linkDue,
         by rw [link_send_to_keeps_now hto]; exact hr.linkClock, hr.ipClock⟩
      cases st_to with
      | Now _ =>
        pop h; pop h
        split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨ready_turn hrL, rfl⟩)
      | Later =>
        obtain ⟨⟨st1, _⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        obtain ⟨hr1, hn1⟩ := defer_tcp_eth_keeps_ready tcpMem hdef (ready_turn hrL) le_rfl
        exact ⟨hr1, hn1⟩
      | Never _ =>
        pop h; pop h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨ready_turn hrL, rfl⟩
    | Later =>
      obtain ⟨ip1, hw, h⟩ := Library.bind_ok_inv h
      pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact ⟨⟨hr.linkDue, hr.linkClock, by rw [ip_want_keeps_now hw]; exact hr.ipClock⟩, rfl⟩
    | Never _ =>
      pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩

/-- `tx.Stack.emit_tcp_ip` preserves `LowerStackReady` and `last_now`. -/
theorem emit_tcp_ip_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip tcpMem st t plan buf = ok (st', t', out')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.emit_tcp_ip at h; dsimp only at h
  split at h
  · pop2 h; split at h
    · pop2 h; pop2 h; pop2 h
      obtain ⟨⟨ip1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨⟨hr.linkDue, hr.linkClock, ip_wrap_clock_le hwrap hr.ipClock le_rfl⟩, rfl⟩
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩

/-- `tx.Stack.emit_tcp_eth` preserves `LowerStackReady` and `last_now`. -/
theorem emit_tcp_eth_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth tcpMem st t plan buf = ok (st', t', out')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.emit_tcp_eth at h; dsimp only at h
  split at h
  · pop2 h; pop2 h; pop2 h; pop2 h
    obtain ⟨⟨ip1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have hip1 := ip_wrap_clock_le hwrap hr.ipClock le_rfl
    obtain ⟨⟨st1, _⟩, haddr, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h1 : LowerStackReady st1 ∧ st1.last_now = st.last_now := by
      cases hnh : plan.link_request.next_hop with
      | V4 _ =>
        rw [hnh] at haddr; pop2 haddr; pop haddr; pop haddr; pop2 haddr; pop haddr; pop haddr
        pop2 haddr; pop haddr; pop haddr
        cases (Library.ok_pair_inj haddr).1
        exact ⟨⟨hr.linkDue, hr.linkClock, hip1⟩, rfl⟩
      | V6 _ =>
        rw [hnh] at haddr; pop2 haddr
        obtain ⟨⟨l1, _⟩, hlwrap, haddr⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at haddr
        obtain ⟨s2, hsync, haddr⟩ := Library.bind_ok_inv haddr
        cases (Library.ok_pair_inj haddr).1
        have hl1 := link_wrap_resolved_clock_le hlwrap hr.linkClock le_rfl
        obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl1 hip1
        exact ⟨hr1, hn1⟩
    split at h
    · pop2 h; pop h; cases (Library.ok_pair_inj h).1; exact ⟨ready_turn h1.1, h1.2⟩
    · cases (Library.ok_pair_inj h).1; exact ⟨ready_turn h1.1, h1.2⟩
  · cases (Library.ok_pair_inj h).1; exact ⟨ready_turn hr, rfl⟩

/-- Every returned `InterfaceOf.tcp_step` preserves `LowerStackReady`, `now`,
and `stack.last_now` unconditionally. -/
theorem tcp_step_keeps_ready (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hr1, hn1⟩ := prepare_tcp_ip_keeps_ready tcp.fictionet_layer_tcpmemoryMemoryInst hprep hr
    cases tis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_tcp_ip at hsend
      obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩)
      | some _ =>
        obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend; simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        obtain ⟨hr2, hn2⟩ := emit_tcp_ip_keeps_ready tcp.fictionet_layer_tcpmemoryMemoryInst hemit hr1
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr2, rfl, hn2.trans hn1⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hr1, hn1⟩ := prepare_tcp_eth_keeps_ready tcp.fictionet_layer_tcpmemoryMemoryInst hprep hr
    cases tes with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_tcp_eth at hsend
      obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩)
      | some _ =>
        obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend; simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        obtain ⟨hr2, hn2⟩ := emit_tcp_eth_keeps_ready tcp.fictionet_layer_tcpmemoryMemoryInst hemit hr1
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr2, rfl, hn2.trans hn1⟩)

/-- The native intermediate stack returned by `InterfaceOf.tcp_step` with
`.Retry` before its first lower step satisfies `LowerStackReady` (no `PollReach`
claim). -/
theorem tcp_step_retry_ready (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set'))
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now :=
  tcp_step_keeps_ready isIp driver tcp udp step hr

/-- `tx.Stack.prepare_udp_ip` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_udp_ip_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpIpStep}
    (h : tx.Stack.prepare_udp_ip udpMem st u = ok (step, st', u')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_udp_ip at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨hr, rfl⟩
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ | Never _ =>
      pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩
    | Later =>
      obtain ⟨ip1, hw, h⟩ := Library.bind_ok_inv h
      pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact ⟨⟨hr.linkDue, hr.linkClock, by rw [ip_want_keeps_now hw]; exact hr.ipClock⟩, rfl⟩

/-- `tx.Stack.prepare_udp_unresolved_eth` preserves `LowerStackReady` and
`last_now` when invoked at `now ≤ st.last_now`. -/
theorem prepare_udp_unresolved_eth_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.prepare_udp_unresolved_eth udpMem st u now req = ok (st', u'))
    (hr : LowerStackReady st) (hn : now.val ≤ st.last_now.val) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_udp_unresolved_eth at h
  obtain ⟨l1, hwant, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, l2⟩, hres, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  pop h
  obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
  pop h; cases (Library.ok_pair_inj h).1
  have hl2 : l2.now.val ≤ st.last_now.val := by
    rw [link_resolving_v6_keeps_now hres]; exact link_want_clock_le hwant hr.linkClock hn
  obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl2 hr.ipClock
  exact ⟨⟨hr1.linkDue, hr1.linkClock, hr1.ipClock⟩, hn1⟩

/-- `tx.Stack.prepare_udp_eth` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_udp_eth_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth udpMem st u = ok (step, st', u')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_udp_eth at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨hr, rfl⟩
  | some _ =>
    unfold tx.Stack.prepare_udp_eth_unit at h
    obtain ⟨⟨sending, ip0⟩, hhdr, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have hip0 : ip0 = st.ip := ip_header_keeps_ip hhdr
    subst hip0
    cases sending with
    | Now _ =>
      obtain ⟨⟨st_to, l⟩, hto, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨hld, hla⟩ := send_to_keeps_due hto
      have hrL : LowerStackReady { st with link := l } :=
        ⟨by simpa [StackDueOk, hld, hla] using hr.linkDue,
         by rw [link_send_to_keeps_now hto]; exact hr.linkClock, hr.ipClock⟩
      cases st_to with
      | Now _ =>
        pop h; pop h
        split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨ready_turn hrL, rfl⟩)
      | Later =>
        obtain ⟨⟨st1, _⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        obtain ⟨hr1, hn1⟩ := prepare_udp_unresolved_eth_keeps_ready udpMem hdef (ready_turn hrL) le_rfl
        exact ⟨hr1, hn1⟩
      | Never _ =>
        pop h; pop h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨ready_turn hrL, rfl⟩
    | Later =>
      obtain ⟨ip1, hw, h⟩ := Library.bind_ok_inv h
      pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact ⟨⟨hr.linkDue, hr.linkClock, by rw [ip_want_keeps_now hw]; exact hr.ipClock⟩, rfl⟩
    | Never _ =>
      pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩

/-- `tx.Stack.emit_udp_ip` preserves `LowerStackReady` and `last_now`. -/
theorem emit_udp_ip_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_udp_ip udpMem st u plan buf = ok (st', u', out')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.emit_udp_ip at h; dsimp only at h
  split at h
  · pop2 h; pop2 h; pop2 h
    obtain ⟨⟨ip1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨⟨hr.linkDue, hr.linkClock, ip_wrap_clock_le hwrap hr.ipClock le_rfl⟩, rfl⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩

/-- `tx.Stack.emit_udp_eth` preserves `LowerStackReady` and `last_now`. -/
theorem emit_udp_eth_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_udp_eth udpMem st u plan buf = ok (st', u', out')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.emit_udp_eth at h; dsimp only at h
  split at h
  · pop2 h; pop2 h; pop2 h
    obtain ⟨⟨ip1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hip1 := ip_wrap_clock_le hwrap hr.ipClock le_rfl
    pop2 h
    obtain ⟨⟨l1, _⟩, hlwrap, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hl1 := link_wrap_resolved_clock_le hlwrap hr.linkClock le_rfl
    obtain ⟨⟨_, b⟩, hb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨st1, hst1, h⟩ := Library.bind_ok_inv h
    have h1 : LowerStackReady st1 ∧ st1.last_now = st.last_now := by
      cases hnh : plan.link_request.next_hop with
      | V4 _ =>
        rw [hnh] at hb; cases (Library.ok_pair_inj hb).2; simp only [Bool.false_eq_true, ↓reduceIte] at hst1
        cases Library.ok_inj hst1
        obtain ⟨hld, hla⟩ := wrap_resolved_v4_keeps_due hnh hlwrap
        exact ⟨⟨by simpa [StackDueOk, hld, hla] using hr.linkDue, hl1, hip1⟩, rfl⟩
      | V6 _ =>
        rw [hnh] at hb; cases (Library.ok_pair_inj hb).2; simp only [↓reduceIte] at hst1
        obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hst1 hl1 hip1; exact ⟨hr1, hn1⟩
    split at h
    · pop2 h; pop h; cases (Library.ok_pair_inj h).1; exact ⟨ready_turn h1.1, h1.2⟩
    · cases (Library.ok_pair_inj h).1; exact ⟨ready_turn h1.1, h1.2⟩
  · cases (Library.ok_pair_inj h).1; exact ⟨ready_turn hr, rfl⟩

/-- Every returned `InterfaceOf.udp_step` preserves `LowerStackReady`, `now`,
and `stack.last_now` unconditionally. -/
theorem udp_step_keeps_ready (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hr1, hn1⟩ := prepare_udp_ip_keeps_ready udp.fictionet_layer_udpmemoryMemoryInst hprep hr
    cases uis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_udp_ip at hsend
      obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩)
      | some _ =>
        obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend; simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        obtain ⟨hr2, hn2⟩ := emit_udp_ip_keeps_ready udp.fictionet_layer_udpmemoryMemoryInst hemit hr1
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr2, rfl, hn2.trans hn1⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hr1, hn1⟩ := prepare_udp_eth_keeps_ready udp.fictionet_layer_udpmemoryMemoryInst hprep hr
    cases ues with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_udp_eth at hsend
      obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩)
      | some _ =>
        obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend; simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        obtain ⟨hr2, hn2⟩ := emit_udp_eth_keeps_ready udp.fictionet_layer_udpmemoryMemoryInst hemit hr1
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr2, rfl, hn2.trans hn1⟩)

/-- The native intermediate stack returned by `InterfaceOf.udp_step` with
`.Retry` before its first lower step satisfies `LowerStackReady` (no `PollReach`
claim). -/
theorem udp_step_retry_ready (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set'))
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now :=
  udp_step_keeps_ready isIp driver tcp udp step hr

#print axioms prepare_link_keeps_ready
#print axioms prepare_ip_keeps_ready
#print axioms prepare_lower_ip_keeps_ready
#print axioms prepare_lower_keeps_ready
#print axioms emit_lower_keeps_ready
#print axioms lower_step_keeps_ready
#print axioms lower_step_nothing_ready
#print axioms lower_drain_keeps_ready
#print axioms prepare_tcp_ip_keeps_ready
#print axioms defer_tcp_eth_keeps_ready
#print axioms prepare_tcp_eth_keeps_ready
#print axioms emit_tcp_ip_keeps_ready
#print axioms emit_tcp_eth_keeps_ready
#print axioms tcp_step_keeps_ready
#print axioms tcp_step_retry_ready
#print axioms prepare_udp_ip_keeps_ready
#print axioms prepare_udp_unresolved_eth_keeps_ready
#print axioms prepare_udp_eth_keeps_ready
#print axioms emit_udp_ip_keeps_ready
#print axioms emit_udp_eth_keeps_ready
#print axioms udp_step_keeps_ready
#print axioms udp_step_retry_ready

end StackGlue.Poll
