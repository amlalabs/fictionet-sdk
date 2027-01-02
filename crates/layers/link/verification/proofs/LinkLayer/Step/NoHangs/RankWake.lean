import LinkLayer.Lemmas.NoHangs.Obligations
import LinkLayer.Lemmas.NoHangs.WakeReason
import LinkLayer.Lemmas.NoHangs.ArpStrict
import LinkLayer.Lemmas.NoHangs.SettleWake
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Lemmas.NoHangs.RankPull
import LinkLayer.Lemmas.NoHangs.RestTimers
import LinkLayer.Lemmas.Deferred.Settle
import LinkLayer.Lemmas.WakeProgress.WakeAfter
import LayerNoHangs

/-! # A due link that rests with a later wake lowers `nhRank`

A rest is `prepare` answering nothing, then `pull` finding nothing. From a
due link (its wake by `now`, before `u64::MAX / 2`) the rest lowers
`nhRank` (`rank_wake`, the third clause of `NoHangs.wakes`):

* nothing is owed up after the rest, and `prepare` never lowers what is
  owed up, so nothing was before; then the link was due for a frame owed,
  its ARP deadline or its ND deadline by `now`, and a deferral at its clock
  means that clock was before `now` (`due_reason`). So `prepare` found no
  deferral at its own clock, and the rest leaves no frame owed and both
  deadlines after `now`.
* No phase of the rest raises the rank. If none lowered it: the prefix kept
  the next ND deadline and the ND messages owed (`settle_wake`), and every
  ARP reply owed stays owed (`arpOwedCount`). A frame owed is then an ND
  message, which stays owed: but none is owed after. An ARP deadline by
  `now` made `request_header` run and put the ARP flag down
  (`request_header_none_strict`). An ND deadline by `now` made the timers
  run, which then found it exact, so the deadline after is the next one,
  still by `now`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls LinkLayerWakeProgress LinkLayerProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

set_option linter.unusedVariables false in
/-- **A due link that rests with a later wake has a lower rank.** It does
not read the wake after the rest: every rest of a due link lowers the rank. -/
theorem rank_wake {s s' : lm.State} {now w w' : U64} (g : NhGround s)
    (early : now.val < U64.max / 2)
    (ew : lm.takes.LayerInst.wake s = ok w) (due : w.val ≤ now.val)
    (rest : Rest lm.takes now s s')
    (ew' : lm.takes.LayerInst.wake s' = ok w') (later : now.val < w'.val) :
    w'.val = U64.max ∨ nhRank s' < nhRank s := by
  right
  have hmax := u64_max_nat
  obtain ⟨c, q, inv, hsol, -⟩ := g
  obtain ⟨p, hp, hpull⟩ := rest
  have hp' : lm.layer.prepare s now = ok (none, p) := hp
  have ew0 : lm.layer.wake s = ok w := ew
  obtain ⟨⟨qp, invp⟩, clock, cases₁⟩ := prepare_none_read inv hsol hp'
  have clockv : p.now.val = max s.now.val (min now.val (U64.max - 1)) := by
    rw [clock, LinkEffect.advancedNow_val]
    omega
  have le' : min now.val (U64.max - 1) ≤ p.now.val := by omega
  have upp : p.owed_up_len = 0#usize :=
    LinkLayerNdCore.owed_up_zero_of_pull_nothing invp le' hpull
  have upp' : p.owed_up_len.val = 0 := by rw [upp]; rfl
  have rp : nhRank s' ≤ nhRank p := pull_rank invp le' hpull
  obtain ⟨a, s2, s3, settle, tail⟩ : ∃ a s2 s3, LinkEffect.PrepareSettle lm.mem s now a s2 s3 ∧
      ((LinkEffect.deferredAt s3.deferred s3.now = true ∧ p = { s3 with due := p.due }) ∨
        (LinkEffect.deferredAt s3.deferred s3.now = false ∧ s3.owed_len = 0#usize ∧
          ∃ t, (t = s3 ∨ ∃ d, discovery.Link.next_due lm.mem s3 = ok d ∧ t = { s3 with due := d }) ∧
            LinkEffect.PrepareArp lm.mem s3.now t none p)) := by
    cases (LinkEffect.prepare_effect lm.mem s now none p).mp hp' with
    | rest settle free ask none_ =>
      have owed := (congrArg (·.owed_len) ask.frame).symm.trans none_
      cases ask with
      | due _ _ _ next arp => exact ⟨_, _, _, settle, .inr ⟨free, owed, _, .inr ⟨_, next, rfl⟩, arp⟩⟩
      | idle _ arp => exact ⟨_, _, _, settle, .inr ⟨free, owed, _, .inl rfl, arp⟩⟩
    | held settle hdef held => exact ⟨_, _, _, settle, .inl ⟨hdef, held.with_due⟩⟩
  have sw := settle_wake inv settle
  obtain ⟨q3, inv3⟩ := sw.inv
  have sup_of (h3 : s3.owed_up_len.val = 0) : s.owed_up_len = 0#usize := by
    have h : s.owed_up_len.val = 0 := by have := sw.up; omega
    exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  rcases tail with ⟨hdef3, e⟩ | ⟨hdef3, howed3, t, ht, arp⟩
  · -- The layer below deferred at the clock `prepare` moved to: the clock
    -- was before `now`, so the deferral was before it.
    exfalso
    have sup := sup_of (by
      have h : s3.owed_up_len = p.owed_up_len := by rw [e]
      rw [h]; exact upp')
    obtain ⟨-, defer⟩ := due_reason sup (by omega) ew0 due
    have und : LinkLayerDeferred.Undeferred s (max s.now.val (min now.val (U64.max - 1))) := by
      intro x hx
      have hle := inv.deferred_le x hx
      by_cases hxs : x = s.now
      · rw [hxs] at hx ⊢
        have := defer (LinkEffect.deferredAt_true.mpr hx)
        omega
      · have : x.val ≠ s.now.val := fun same => hxs (UScalar.eq_of_val_eq same)
        omega
    have h := LinkLayerDeferred.settle_not_deferred inv settle und
    rw [hdef3] at h
    cases h
  · -- The link before the ARP step.
    obtain ⟨qt, invt, rt, tnow, tnd, towed, tstart, tlen, tarp, tup, tdef⟩ :
        ∃ qt, StateInv c t qt ∧ nhRank t ≤ nhRank s3 ∧ t.now = s3.now ∧ t.nd = s3.nd ∧
          t.owed = s3.owed ∧ t.owed_start = s3.owed_start ∧ t.owed_len = s3.owed_len ∧
          t.arp_due = s3.arp_due ∧ t.owed_up_len = s3.owed_up_len ∧ t.deferred = s3.deferred := by
      rcases ht with rfl | ⟨d, hd, rfl⟩
      · exact ⟨q3, inv3, le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rd, id, -⟩ := with_next_due_rank inv3 hd
        exact ⟨q3, id, rd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- The ARP step: nothing, or a header read that answers nothing.
    obtain ⟨rpt, pq⟩ : nhRank p ≤ nhRank t ∧ p = { t with arp_due := p.arp_due } := by
      by_cases ha : s3.now < t.arp_due
      · have e := (arp.quiet_of ha).2
        exact ⟨by rw [← e], by rw [← e]⟩
      · have hreq := arp.request_of ha
        exact ⟨request_header_rank invt.owed_up_start_lt invt.owed_up_len_le hreq,
          (request_header_none_exact invt hreq).quiet upp'⟩
    have pnd : p.nd = s3.nd := by rw [pq]; exact tnd
    have powed : p.owed = s3.owed := by rw [pq]; exact towed
    have pstart : p.owed_start = s3.owed_start := by rw [pq]; exact tstart
    have plen : p.owed_len = s3.owed_len := by rw [pq]; exact tlen
    have pdef : p.deferred = s3.deferred := by rw [pq]; exact tdef
    have pnow : p.now = s3.now := by rw [pq]; exact tnow
    have sup := sup_of (by
      have h : s3.owed_up_len = p.owed_up_len := by rw [← tup, pq]
      rw [h]; exact upp')
    have hdefp : LinkEffect.deferredAt p.deferred p.now = false := by
      rw [pdef, pnow]; exact hdef3
    -- The rest leaves the ND deadline after `now`.
    have hdue_p : now.val < p.due.val := by
      by_cases low : p.now.val < U64.max / 2
      · obtain ⟨-, -, hd⟩ := rest_timers_after inv hsol hp' upp clockv low hdefp
        omega
      · rcases cases₁ with h | ⟨-, b⟩
        · rw [h] at hdefp
          cases hdefp
        · obtain ⟨-, bd, -⟩ := b upp'
          omega
    obtain ⟨reason, -⟩ := due_reason sup (by omega) ew0 due
    have r3 := sw.rank
    have nowv := sw.nowv
    by_contra hlt
    obtain ⟨pn, kn, dz⟩ := sw.same (by omega)
    rcases reason with howed | harp | hdue
    · -- A frame was owed: an ND message, which the prefix kept, but none is
      -- owed after.
      have kp : knownNdCount p = knownNdCount s3 := knownNdCount_congr powed pstart plen
      have ap : arpOwedCount p = arpOwedCount s3 := arpOwedCount_congr powed pstart plen
      have k0 := knownNd_add_arps p
      have k1 := knownNd_add_arps s
      have plen0 : p.owed_len.val = 0 := by rw [plen, howed3]; rfl
      have := sw.arps
      omega
    · -- The ARP deadline was by `now`: the header read lowered the rank.
      have harp' : t.arp_due.val ≤ now.val := by rw [tarp, sw.arp_due]; exact harp
      have hnow_t : now.val ≤ t.now.val := by rw [tnow, sw.now3]; omega
      have ha : ¬ (s3.now < t.arp_due) := fun h => by
        have : s3.now.val < t.arp_due.val := h
        rw [tnow] at hnow_t
        omega
      have strict := request_header_none_strict invt (arp.request_of ha) harp' hnow_t early upp'
      omega
    · -- The ND deadline was by `now`: the timers found it exact, so the
      -- deadline after is the same, still by `now`.
      have d0 := dz (by omega)
      have dl := due_le_pureNextDue inv
      have dle : s.due.val = pureNextDue s := by
        unfold dueFlag at d0
        split at d0 <;> omega
      have dp := due_le_pureNextDue invp
      have pnp : pureNextDue p = pureNextDue s3 := pureNextDue_of_nd pnd
      omega

/-- **`NoHangs.wakes`' strict clause for the Ethernet link.** -/
theorem rank_wake_holds : RankWake (lm := lm) := fun g early ew due rest ew' later =>
  rank_wake g early ew due rest ew' later

#print axioms rank_wake_holds

end LinkNoHangs
