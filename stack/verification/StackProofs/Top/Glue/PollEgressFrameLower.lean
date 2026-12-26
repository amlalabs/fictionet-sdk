import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.PrepareIp
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Header

/-! Unconditional preservation of `last_now` and the `link_due` cache across
`Stack.sync_link_due`, Link send-to/wrap-v4 helpers, and `InterfaceOf.lower_step`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D : Type}

/-- Shorthand for the synced `link_due` cache invariant on `Stack`. -/
abbrev StackDueOk (s : Stack R MB) : Prop :=
  s.link_due.val = min s.link.due.val s.link.arp_due.val

/-- `Stack.sync_link_due` preserves `last_now` and refreshes `link_due`. -/
theorem sync_link_due_preserves {s s' : Stack R MB}
    (h : Stack.sync_link_due s = ok s') :
    s'.last_now = s.last_now ∧ StackDueOk s' := by
  rw [StackEffect.sync_link_due_eq] at h
  by_cases hlt : s.link.due < s.link.arp_due
  · rw [ite_eq_left hlt] at h
    cases Library.ok_inj h
    have hle : s.link.due.val ≤ s.link.arp_due.val := Nat.le_of_lt hlt
    exact ⟨rfl, by simp [StackDueOk, min_eq_left hle]⟩
  · rw [ite_eq_right hlt] at h
    cases Library.ok_inj h
    have hle : s.link.arp_due.val ≤ s.link.due.val := Nat.le_of_not_lt hlt
    exact ⟨rfl, by simp [StackDueOk, min_eq_right hle]⟩

/-- `Link.send_to` leaves both `due` and `arp_due` unchanged. -/
theorem send_to_keeps_due {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s l : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32} {ans : fictionet_layer_link.SendTo}
    (h : fictionet_layer_link.Link.send_to mem s rq = ok (ans, l)) :
    l.due = s.due ∧ l.arp_due = s.arp_due := by
  unfold fictionet_layer_link.Link.send_to fictionet_layer_link.Link.prepare_header at h
  obtain ⟨⟨dec, s1⟩, hprep, hrest⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at hrest
  obtain ⟨d, _, hprep⟩ := Library.bind_ok_inv hprep
  have hs1 : s1.due = s.due ∧ s1.arp_due = s.arp_due := by
    cases d with
    | Now hd =>
      rcases hd with ⟨len, ⟨to_, slot⟩, least⟩
      change (if (slot != core.num.Usize.MAX) = true then (do
          let self1 ← fictionet_layer_link.Link.remember_neighbour mem s slot
          ok (layer.Sending.Now { len := len, requested := to_, least := least }, self1))
        else ok (layer.Sending.Now { len := len, requested := to_, least := least }, s)) = ok (dec, s1) at hprep
      by_cases hne : (slot != core.num.Usize.MAX) = true
      · rw [ite_eq_left hne] at hprep
        obtain ⟨s2, hrem, hprep⟩ := Library.bind_ok_inv hprep
        simp only [ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨-, rfl⟩ := hprep
        have hfr := ((remember_neighbour_effect mem s s2 _).1 hrem).frame
        rw [hfr]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hne] at hprep
        simp only [ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨-, rfl⟩ := hprep
        exact ⟨rfl, rfl⟩
    | Later | Never _ =>
      simp only [ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨-, rfl⟩ := hprep; exact ⟨rfl, rfl⟩
  cases dec <;> (simp only [ok.injEq, Prod.mk.injEq] at hrest; obtain ⟨-, rfl⟩ := hrest; exact hs1)

/-- `Link.wrap_resolved` on an IPv4 next hop leaves `due` and `arp_due` unchanged. -/
theorem wrap_resolved_v4_keeps_due {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s l : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {now : U64} {rq : fictionet_interface_packets.Frame U32}
    {a : Std.Array U8 4#usize} {mac : Std.Array U8 6#usize} {out out' : Slice U8}
    (hv4 : rq.next_hop = .V4 a)
    (h : fictionet_layer_link.Link.wrap_resolved mem s now rq mac out = ok (l, out')) :
    l.due = s.due ∧ l.arp_due = s.arp_due := by
  unfold fictionet_layer_link.Link.wrap_resolved at h
  obtain ⟨⟨m, b⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases b with
  | true =>
    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hv4] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl⟩

private theorem prepare_link_keeps_due {s mid : Stack R MB} {o : Option tx.LinkPlan}
    (h : tx.Stack.prepare_link s = ok (o, mid)) :
    mid.last_now = s.last_now ∧ StackDueOk mid := by
  unfold tx.Stack.prepare_link at h
  obtain ⟨⟨next, l1⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
  have h1 := sync_link_due_preserves hsync
  cases next with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact h1
  | some n1 =>
    dsimp only at h
    by_cases hlt : n1.len < n1.least
    · rw [ite_eq_left hlt] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact h1
    · rw [ite_eq_right hlt] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact h1

/-- `prepare_ip` keeps the clock, and what the stack notes of when the link is next due stays true. -/
theorem prepare_ip_keeps_due {s mid : Stack R MB} {o : Option tx.IpStep}
    (h : tx.Stack.prepare_ip s = ok (o, mid)) (hd : StackDueOk s) :
    mid.last_now = s.last_now ∧ StackDueOk mid := by
  rw [StackEffect.Tx.prepare_ip_eq] at h
  obtain ⟨⟨oi, ip⟩, _, h⟩ := Library.bind_ok_inv h
  cases oi with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact ⟨rfl, hd⟩
  | some unit =>
    obtain ⟨⟨sending, link⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨left, _⟩, hleft, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, hsync, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    have h1 := sync_link_due_preserves hsync
    have hnow : left.last_now = s.last_now := by
      cases sending with
      | Now header =>
        obtain ⟨_, _, hleft⟩ := Library.bind_ok_inv hleft
        obtain ⟨_, _, hleft⟩ := Library.bind_ok_inv hleft
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj hleft
        rfl
      | Later =>
        obtain ⟨⟨asked, _⟩, hask, hleft⟩ := Library.bind_ok_inv hleft
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj hleft
        rcases StackEffect.Tx.askRetry_ran hask with ⟨_, _, rfl⟩ | ⟨rfl, _⟩ <;> rfl
      | Never why =>
        obtain ⟨_, _, hleft⟩ := Library.bind_ok_inv hleft
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj hleft
        rfl
    exact ⟨h1.1.trans hnow, h1.2⟩

private theorem prepare_lower_ip_keeps_due {s mid : Stack R MB} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower_ip s = ok (o, mid)) (hd : StackDueOk s) :
    mid.last_now = s.last_now ∧ StackDueOk mid := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hn1, hd1⟩ := prepare_ip_keeps_due h1 hd
  cases o1 with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact ⟨hn1, hd1⟩
  | some step =>
    cases step with
    | Emit _ =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact ⟨hn1, hd1⟩
    | DrainLink retry =>
      obtain ⟨⟨next, s2⟩, hpl, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨hn2, hd2⟩ := prepare_link_keeps_due hpl
      obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
      have hs3Eq : s3.last_now = s2.last_now ∧ StackDueOk s3 := by
        cases retry with
        | none => cases Library.ok_inj hs3; exact ⟨rfl, hd2⟩
        | some _ =>
          obtain ⟨⟨s4, _⟩, hs4, hs3'⟩ := Library.bind_ok_inv hs3
          have hs4Eq : s4 = s2 := by
            split_ifs at hs4
            · obtain ⟨b1, -, hs4⟩ := Library.bind_ok_inv hs4
              split_ifs at hs4
              · obtain ⟨_, -, hs4⟩ := Library.bind_ok_inv hs4
                obtain ⟨_, -, hs4⟩ := Library.bind_ok_inv hs4
                exact (Prod.mk.inj (Library.ok_inj hs4)).1.symm
              · exact (Prod.mk.inj (Library.ok_inj hs4)).1.symm
            · exact (Prod.mk.inj (Library.ok_inj hs4)).1.symm
          subst hs4Eq
          obtain ⟨_, -, hs3''⟩ := Library.bind_ok_inv hs3'
          cases Library.ok_inj hs3''
          exact ⟨rfl, hd2⟩
      cases next <;>
        (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
         exact ⟨hs3Eq.1.trans (hn2.trans hn1), hs3Eq.2⟩)

private theorem prepare_lower_keeps_due {s mid : Stack R MB} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower s = ok (o, mid)) (hd : StackDueOk s) :
    mid.last_now = s.last_now ∧ StackDueOk mid := by
  unfold tx.Stack.prepare_lower at h
  obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    rw [ite_eq_left rfl] at h
    unfold tx.Stack.prepare_lower_link at h
    obtain ⟨⟨o1, s1⟩, hpl, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨hn1, hd1⟩ := prepare_link_keeps_due hpl
    cases o1 with
    | some _ =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact ⟨hn1, hd1⟩
    | none =>
      obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at h
        obtain ⟨hn2, hd2⟩ := prepare_lower_ip_keeps_due h hd1
        exact ⟨hn2.trans hn1, hd2⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact ⟨hn1, hd1⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    rw [LinkEffect.advance_eq, Std.bind_ok] at h
    obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
    have hdAdv : StackDueOk { s with link := LinkEffect.advancedLink s.link s.last_now } := hd
    cases b1 with
    | true =>
      rw [ite_eq_left rfl] at h
      have hRes := prepare_lower_ip_keeps_due h hdAdv
      exact hRes
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact ⟨rfl, hdAdv⟩

private theorem emit_lower_keeps_due {s mid : Stack R MB} {step : tx.LowerStep}
    {buf out' : Slice U8}
    (h : tx.Stack.emit_lower s step buf = ok (mid, out')) (hd : StackDueOk s) :
    mid.last_now = s.last_now ∧ StackDueOk mid := by
  unfold tx.Stack.emit_lower at h
  cases step with
  | Link _ =>
    unfold tx.Stack.emit_link at h
    dsimp only at h
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have h1 := sync_link_due_preserves hsync
      exact h1
    · simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩
  | Ip _ =>
    unfold tx.Stack.emit_ip at h
    dsimp only at h
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have h1 := sync_link_due_preserves hsync
      exact h1
    · simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩

/-- `InterfaceOf.lower_step` preserves `last_now` and the `link_due` cache
unconditionally. -/
theorem lower_step_keeps_due {driver : device.Device D} {now : time.Instant}
    {s next : Stack R MB} {dev nextDev : D} {ans : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (ans, next, nextDev))
    (hd : StackDueOk s) :
    next.last_now = s.last_now ∧ StackDueOk next := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  obtain ⟨hn1, hd1⟩ := prepare_lower_keeps_due hprep hd
  cases plan with
  | none =>
    cases Library.ok_inj step; exact ⟨hn1, hd1⟩
  | some lowerStep =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    obtain ⟨⟨lent, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none =>
      cases Library.ok_inj step; exact ⟨hn1, hd1⟩
    | some _ =>
      obtain ⟨⟨final, _⟩, hemit, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨hn2, hd2⟩ := emit_lower_keeps_due hemit hd1
      exact ⟨hn2.trans hn1, hd2⟩

end StackGlue.Poll
