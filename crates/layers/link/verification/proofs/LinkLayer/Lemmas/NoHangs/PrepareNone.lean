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
  have run := (LinkEffect.prepare_effect lm.mem s now none s₁).mp hp
  obtain ⟨_, s2, s3, settle⟩ := run.settles
  obtain rfl := Library.ok_inj ((LinkEffect.advance_eq lm.mem s now).symm.trans settle.advance)
  obtain ⟨q3, hs3_now, inv3, settled3, asks, -⟩ := settle_post inv settle
  have clock3 : s3.now = LinkEffect.advancedNow s.now now := hs3_now
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · obtain ⟨-, tail⟩ := run.held_of settle hheld
    have hs'_eq : s₁ = { s3 with due := s₁.due } := tail.with_due
    have hinv' : ∃ qP, StateInv c s₁ qP := by
      rcases tail.eq_or_due with h | ⟨len, d, -, -, -, -, hd, h⟩
      · exact ⟨q3, by rw [h]; exact inv3⟩
      · obtain ⟨d', hd', hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        rw [hd, ok.injEq] at hd'
        subst hd'
        exact ⟨q3, by rw [h]; exact inv3.with_due hdb_d⟩
    have now₁ : s₁.now = s3.now := by rw [hs'_eq]
    refine ⟨hinv', now₁.trans clock3, .inl ?_⟩
    rw [hs'_eq]
    exact hheld
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
  have hreq_len : s3.owed_len = 0#usize := run.owed_len_of_none settle hdef
  by_cases hge3 : (LinkEffect.advancedLink s now).now >= s3.due
  · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ :=
      LinkLayerNdWire.nd_ready_len_spec s3 (LinkEffect.advancedLink s now).now inv3.own_len_le
    have hlen_ok := nd_ready_len_post.len_run
    by_cases hpos_l : len > 0#usize
    · cases (run.nd_of settle hdef hreq_len hge3 hlen_ok hpos_l).1
    · have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by
        have : ¬ (len.val > 0) := hpos_l
        change len.val = 0
        omega)
      obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
      have inv3d : StateInv c { s3 with due := d } q3 := inv3.with_due hdb_d
      have tail := run.due_of settle hdef hreq_len hge3 hlen_ok hpos_l hd
      obtain ⟨frame, hinv', arpb⟩ := arp_tail_floor inv3d hs3_now tail
      have now₁ : s₁.now = s3.now := by rw [frame]
      have due₁ : s₁.due = d := by rw [frame]
      have owed₁ : s₁.owed_len = s3.owed_len := by rw [frame]
      refine ⟨hinv', now₁.trans clock3, .inr ⟨owed₁.trans hreq_len, fun empty => ?_⟩⟩
      obtain ⟨harp, up3, later⟩ := arpb empty
      have up3 : s3.owed_up_len.val = 0 := up3
      have hdv : d.val = pureNextDue s3 := next_due_eq_pureNextDue s3 inv3.own_len_le hd
      have hnd0 : discovery.Link.nd_ready_len lm.mem s3 s3.now = ok 0#usize := by
        rw [hs3_now, ← hlen0]
        exact hlen_ok
      have ahead := next_due_ahead inv3 (asks hsol) settled3 (fun _ _ _ => by have := inv3.notice_places.room.notice; omega) hnd0
      rw [now₁, due₁, hdv]
      exact ⟨harp, by omega, fun low => ⟨later low, by omega⟩⟩
  · have tail := run.idle_of settle hdef hreq_len hge3
    obtain ⟨frame, hinv', arpb⟩ := arp_tail_floor inv3 hs3_now tail
    have now₁ : s₁.now = s3.now := by rw [frame]
    have due₁ : s₁.due = s3.due := by rw [frame]
    have owed₁ : s₁.owed_len = s3.owed_len := by rw [frame]
    refine ⟨hinv', now₁.trans clock3, .inr ⟨owed₁.trans hreq_len, fun empty => ?_⟩⟩
    obtain ⟨harp, -, later⟩ := arpb empty
    have hlt : s3.now.val < s3.due.val := by
      have : ¬ (s3.due.val ≤ (LinkEffect.advancedLink s now).now.val) := hge3
      rw [hs3_now]
      omega
    rw [now₁, due₁]
    exact ⟨harp, by omega, fun low => ⟨later low, hlt⟩⟩

#print axioms prepare_none_read

end LinkNoHangs
