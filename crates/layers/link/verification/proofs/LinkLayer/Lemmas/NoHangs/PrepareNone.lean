import LinkLayer.Lemmas.WakeProgress.SettlePost
import LinkLayer.Lemmas.NoHangs.ArpFloor

/-! # What a `prepare` that offers nothing leaves

A `prepare` that answers nothing moved the link to the call's clock and
kept the invariant. Either the layer below deferred a frame at that clock,
or no frame is owed and, while nothing is owed up, both timers are at the
clock or later (to `u64::MAX - 1`), and after the clock below `u64::MAX / 2`: the ND timer is the next ND deadline
after a pass of the timers that left nothing due and no ND frame ready
(`next_due_ahead`), and the ARP timer is the next request's time
after a header read that found none (`floor_le_arp_due_of_request_header_none`)
(`prepare_none_read`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The ARP step of a `prepare` that answers nothing: the link it leaves
differs only in the ARP rows, the owed-up ring and the ARP timer, keeps the
invariant, and while nothing is owed up its ARP timer is at the clock or
later, and after the clock below `u64::MAX / 2`. -/
theorem arp_tail_floor {c : _root_.Link.Calls.Config} {t s₁ : lm.State}
    {qt : _root_.Link.Calls.State} {now : U64}
    (invt : StateInv c t qt) (clock : t.now = now)
    (tail : LinkEffect.PrepareArp lm.mem now t none s₁) :
    s₁ = { t with
      neighbours := s₁.neighbours
      owed_up := s₁.owed_up
      owed_up_len := s₁.owed_up_len
      arp_due := s₁.arp_due } ∧
    (∃ q', StateInv c s₁ q') ∧
    (s₁.owed_up_len.val = 0 →
      min t.now.val (U64.max - 1) ≤ s₁.arp_due.val ∧ t.owed_up_len.val = 0 ∧
        (t.now.val < U64.max / 2 → t.now.val < s₁.arp_due.val)) := by
  by_cases ha : now < t.arp_due
  · obtain ⟨-, e⟩ := tail.quiet_of ha
    subst e
    refine ⟨rfl, ⟨qt, invt⟩, fun empty => ⟨?_, empty, fun _ => by rw [clock]; exact ha⟩⟩
    have : now.val < t.arp_due.val := ha
    rw [clock]
    omega
  · have run := tail.request_of ha
    obtain ⟨o, sr, es, q', post⟩ := request_header_spec invt
    have e := post.run.symm.trans run
    rw [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, e⟩ := e
    subst e
    have hge : t.arp_due.val ≤ t.now.val := by
      have : ¬ (now.val < t.arp_due.val) := ha
      rw [clock]
      omega
    refine ⟨post.frame, ⟨q', post.inv⟩, fun empty => ⟨?_, ?_, fun low => ?_⟩⟩
    · exact floor_le_arp_due_of_request_header_none invt run hge empty
    · have quiet := (request_header_none_exact invt run).quiet empty
      have up : sr.owed_up_len = t.owed_up_len := by rw [quiet]
      rw [← up]
      exact empty
    · have none_ := request_header_none_exact invt run
      rw [none_.due hge low, none_.quiet empty]
      exact lt_pureExactArpDue_of_request_header_none invt run hge low empty

/-- **What a `prepare` that offers nothing leaves.** -/
theorem prepare_none_read {c : _root_.Link.Calls.Config} {s s₁ : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hp : lm.layer.prepare s now = ok (none, s₁)) :
    (∃ q', StateInv c s₁ q') ∧ s₁.now = LinkEffect.advancedNow s.now now ∧
    (LinkEffect.deferredAt s₁.deferred s₁.now = true ∨
      (s₁.owed_len = 0#usize ∧ (s₁.owed_up_len.val = 0 →
        min s₁.now.val (U64.max - 1) ≤ s₁.arp_due.val ∧
        min s₁.now.val (U64.max - 1) ≤ s₁.due.val ∧
        (s₁.now.val < U64.max / 2 → s₁.now.val < s₁.arp_due.val ∧ s₁.now.val < s₁.due.val)))) := by
  cases (LinkEffect.prepare_effect lm.mem s now none s₁).mp hp with
  | @held _ _ s3 _ settle held tail =>
    obtain ⟨q3, hs3_now, inv3, -, -, -⟩ := settle_post inv settle
    obtain rfl := Library.ok_inj ((LinkEffect.advance_eq lm.mem s now).symm.trans settle.advance)
    have clock3 : s3.now = LinkEffect.advancedNow s.now now := hs3_now
    have hs'_eq : s₁ = { s3 with due := s₁.due } := tail.with_due
    have hinv' : ∃ qP, StateInv c s₁ qP := by
      rcases tail.eq_or_due with h | ⟨len, d, -, -, -, hd, h⟩
      · exact ⟨q3, by rw [h]; exact inv3⟩
      · obtain ⟨d', hd', hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        rw [hd, ok.injEq] at hd'
        subst hd'
        exact ⟨q3, by rw [h]; exact inv3.with_due hdb_d⟩
    have now₁ : s₁.now = s3.now := by rw [hs'_eq]
    refine ⟨hinv', now₁.trans clock3, .inl ?_⟩
    rw [hs'_eq]
    exact held
  | @rest _ _ s3 _ settle _ ask none_ =>
    obtain ⟨q3, hs3_now, inv3, settled3, asks, -⟩ := settle_post inv settle
    obtain rfl := Library.ok_inj ((LinkEffect.advance_eq lm.mem s now).symm.trans settle.advance)
    have clock₁ : s₁.now = LinkEffect.advancedNow s.now now := (congrArg (·.now) ask.frame).trans hs3_now
    cases ask with
    | due hge ready none_nd next tail =>
      obtain ⟨_, is, bound, -⟩ := next_due_spec s3 inv3.own_len_le
      cases Library.ok_inj (is.symm.trans next)
      obtain ⟨frame, hinv', arpb⟩ := arp_tail_floor (inv3.with_due bound) rfl tail
      refine ⟨hinv', clock₁, .inr ⟨none_, fun empty => ?_⟩⟩
      obtain ⟨harp, up3, later⟩ := arpb empty
      have up3 : s3.owed_up_len.val = 0 := up3
      have hdv := next_due_eq_pureNextDue s3 inv3.own_len_le next
      obtain rfl := LinkEffect.zero_of_not_pos none_nd
      have ahead := next_due_ahead inv3 (asks hsol) settled3 (fun _ _ _ => by have := inv3.notice_places.room.notice; omega) ready
      rw [show s₁.now = s3.now by rw [frame], show s₁.due = _ by rw [frame], hdv]
      exact ⟨harp, by omega, fun low => ⟨later low, by omega⟩⟩
    | idle early tail =>
      obtain ⟨frame, hinv', arpb⟩ := arp_tail_floor inv3 rfl tail
      refine ⟨hinv', clock₁, .inr ⟨none_, fun empty => ?_⟩⟩
      obtain ⟨harp, -, later⟩ := arpb empty
      have before : s3.now.val < s3.due.val := Nat.lt_of_not_ge early
      rw [show s₁.now = s3.now by rw [frame], show s₁.due = s3.due by rw [frame]]
      exact ⟨harp, by omega, fun low => ⟨later low, before⟩⟩

#print axioms prepare_none_read

end LinkNoHangs
