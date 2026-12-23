import LinkLayer.Effect.FailDueArp
import LinkLayer.Lemmas.NoHangs.RankParts
import LinkLayer.Step.Driven.Plan.ArpRest
import LinkLayer.Effect.RequestHeader

/-! # The ARP failure pass and `request_header` do not raise `nhRank`

The failure pass empties each spent row it has room to report: each one
lowers the unresolved count by one and nothing else of the rank moves but
the ARP flag (`scan_unresolved`, `scan_rank`). `request_header` runs the
pass, then answers a header and changes nothing more, or answers none and
sets `arp_due` to `next_arp` or `U64.max - 1`, which puts the ARP flag down
(`request_header_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerArp

set_option autoImplicit false

namespace LinkNoHangs

theorem countP_set_nh {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (v : α) (hi : i < l.length),
      (l.set i v).countP p + (if p (l[i]'hi) then 1 else 0) = l.countP p + (if p v then 1 else 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, v, _ => by
    simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]; omega
  | x :: xs, i + 1, v, hi => by
    have ih := countP_set_nh p xs i v (Nat.lt_of_succ_lt_succ hi)
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]; omega

/-- Whether an ARP row is being resolved. -/
def isUnresolved (n : Neighbour) : Bool :=
  match n.kept with | .Unresolved => true | _ => false

theorem unresolvedCount_eq (s : ArrayLink) :
    unresolvedCount s = s.neighbours.val.countP isUnresolved := rfl

/-- Each failed row lowers the unresolved count by one. -/
theorem scan_unresolved {now : U64} {i : Nat} {s f : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s f failed) :
    unresolvedCount f + failed.length = unresolvedCount s := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | @expire index s updated final row failed step rest ih =>
    have hj : index < s.neighbours.val.length := (List.getElem?_eq_some_iff.mp step.entry).1
    have hrow : s.neighbours.val[index]'hj = row := (List.getElem?_eq_some_iff.mp step.entry).2
    obtain ⟨nw, hnw, p2⟩ : ∃ nw : Neighbour,
        updated.neighbours.val = s.neighbours.val.set index nw ∧ isUnresolved nw = false :=
      ⟨_, step.neighbours, rfl⟩
    have h := countP_set_nh isUnresolved s.neighbours.val index nw hj
    have hk : row.kept = .Unresolved := step.due.1
    have p1 : isUnresolved row = true := by simp [isUnresolved, hk]
    rw [hrow, p1, p2] at h
    simp only [↓reduceIte, Bool.false_eq_true] at h
    simp only [unresolvedCount_eq] at ih ⊢
    rw [hnw] at ih
    rw [List.length_cons]
    omega

/-- A pass that fails nothing changes nothing. -/
theorem scan_nil {now : U64} {i : Nat} {s f : ArrayLink}
    (scan : ArpFailureScan now i s f []) : f = s := by
  generalize empty : ([] : List U32) = failed at scan
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih empty
  | expire _ _ _ => cases empty

/-- What of the rank the pass keeps. -/
theorem scan_keeps {now : U64} {i : Nat} {s f : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s f failed) :
    coreWakeRank f = coreWakeRank s ∧ dueFlag f = dueFlag s ∧
      f.arp_due = s.arp_due ∧ f.addresses_len = s.addresses_len ∧ f.nd = s.nd ∧ f.due = s.due ∧
      f.now = s.now ∧ f.owed = s.owed ∧ f.owed_start = s.owed_start ∧ f.owed_len = s.owed_len := by
  have fr := scan.frame
  have nd : f.nd = s.nd := by rw [fr]
  have due : f.due = s.due := by rw [fr]
  refine ⟨coreWakeRank_congr nd (by rw [fr]) (by rw [fr]) (by rw [fr]), dueFlag_congr due nd,
    by rw [fr], by rw [fr], nd, due, by rw [fr], by rw [fr], by rw [fr], by rw [fr]⟩

/-- **The ARP failure pass does not raise the rank**, and lowers it when
it fails a row. -/
theorem scan_rank {now : U64} {i : Nat} {s f : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s f failed) :
    nhRank f ≤ nhRank s ∧ (failed ≠ [] → nhRank f < nhRank s) := by
  obtain ⟨core, due, -⟩ := scan_keeps scan
  have u := scan_unresolved scan
  have lt : failed ≠ [] → nhRank f < nhRank s := fun ne =>
    nhRank_lt_of_unresolved (le_of_eq core)
      (by have := List.length_pos_iff.mpr ne; omega) (le_of_eq due)
  refine ⟨?_, lt⟩
  cases failed with
  | nil => rw [scan_nil scan]
  | cons a l => exact le_of_lt (lt (List.cons_ne_nil _ _))

/-- `fail_due_arp` does not raise the rank. -/
theorem fail_rank {s f : ArrayLink} {now : U64}
    (start : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32)
    (run : Link.fail_due_arp Mem s now = ok f) :
    ∃ failed, ArpFailureScan now 0 s f failed := by
  obtain ⟨f', failed, run', scan⟩ := fail_due_arp_read s now start length
  rw [run, ok.injEq] at run'
  subst run'
  exact ⟨failed, scan⟩

/-- `idleDue` is `next` or `U64.max - 1`. -/
theorem idleDue_ge {wake now : U64} {place count : Usize} :
    min wake.val (U64.max - 1) ≤ (LinkEffect.idleDue wake now place count).val := by
  unfold LinkEffect.idleDue
  split
  · rw [LinkEffect.beforeNever_val]; omega
  · omega

/-- **`request_header` does not raise the rank.** The scan it runs keeps
or lowers it; answering none it puts the ARP flag down. -/
theorem request_header_rank {s s' : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (start : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32)
    (run : Link.request_header Mem s = ok (o, s')) : nhRank s' ≤ nhRank s := by
  cases (LinkEffect.request_header_effect Mem s o s').mp run with
  | early _ => exact le_refl _
  | @scanned s1 _ _ _ fail scan =>
    obtain ⟨failed, trace⟩ := fail_rank start length fail
    have r1 := (scan_rank trace).1
    cases scan with
    | ready _ _ _ => exact r1
    | @idle index count next place wanted len missing nextArp free =>
      have hz : arpFlag { s1 with arp_due := LinkEffect.idleDue next s.now place count } = 0 := by
        apply arpFlag_zero
        change min (pureExactArpDue s1) (U64.max - 1) ≤ (LinkEffect.idleDue next s.now place count).val
        rw [← next_arp_val nextArp]
        exact idleDue_ge
      have step : nhRank { s1 with arp_due := LinkEffect.idleDue next s.now place count } ≤ nhRank s1 :=
        nhRank_le (le_refl _) (le_refl _) (by rw [hz]; exact Nat.zero_le _) (le_refl _)
      exact Nat.le_trans step r1

end LinkNoHangs
