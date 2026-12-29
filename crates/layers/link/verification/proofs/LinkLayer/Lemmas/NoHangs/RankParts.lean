import LinkLayer.Lemmas.NoHangs.Defs
import LinkLayer.Lemmas.Arp.Cache

/-! # The parts of `nhRank`, and what leaves each as it was

`nhRank s = 4 * (coreWakeRank s + arpAsksLeft s) + 2 * arpFlag s +
dueFlag s` (`nhRank_eq`). A move lowers or keeps it when it lowers or keeps
each part (`nhRank_le`), or when it fails an ARP resolution and keeps the
core and the ND flag (`nhRank_lt_of_asks`: one failed row, or one request
written, outweighs the ARP flag). Each part reads a few fields (`coreWakeRank_congr`,
`arpAsksLeft_congr`, `arpFlag_congr`, `dueFlag_congr`). The ND flag is
down once `due` is `next_due` (`dueFlag_zero`), the ARP flag once `arp_due`
is `next_arp` or `U64.max - 1` (`arpFlag_zero`, `next_arp_val`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerArp

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The ARP flag of `nhRank`. -/
def arpFlag (s : lm.State) : Nat :=
  if s.arp_due.val < min (pureExactArpDue s) (U64.max - 1) then 1 else 0

/-- The ND flag of `nhRank`. -/
noncomputable def dueFlag (s : lm.State) : Nat :=
  if s.due.val < pureNextDue s then 1 else 0

theorem nhRank_eq (s : lm.State) :
    nhRank s = 4 * (coreWakeRank s + arpAsksLeft s) + 2 * arpFlag s + dueFlag s := rfl

theorem arpFlag_le (s : lm.State) : arpFlag s ≤ 1 := by
  unfold arpFlag; split <;> omega

theorem dueFlag_le (s : lm.State) : dueFlag s ≤ 1 := by
  unfold dueFlag; split <;> omega

theorem nhRank_le {s s' : lm.State} (core : coreWakeRank s' ≤ coreWakeRank s)
    (unres : arpAsksLeft s' ≤ arpAsksLeft s) (arp : arpFlag s' ≤ arpFlag s)
    (due : dueFlag s' ≤ dueFlag s) : nhRank s' ≤ nhRank s := by
  rw [nhRank_eq, nhRank_eq]; omega

/-- A failed ARP resolution, or a request written, outweighs the ARP flag. -/
theorem nhRank_lt_of_asks {s s' : lm.State} (core : coreWakeRank s' ≤ coreWakeRank s)
    (unres : arpAsksLeft s' < arpAsksLeft s) (due : dueFlag s' ≤ dueFlag s) :
    nhRank s' < nhRank s := by
  have := arpFlag_le s'
  rw [nhRank_eq, nhRank_eq]; omega

theorem dueFlag_zero {s : lm.State} (h : s.due.val = pureNextDue s) : dueFlag s = 0 := by
  unfold dueFlag; rw [h]; simp

theorem arpFlag_zero {s : lm.State} (h : min (pureExactArpDue s) (U64.max - 1) ≤ s.arp_due.val) :
    arpFlag s = 0 := by
  unfold arpFlag; split <;> omega

theorem coreWakeRank_congr {s s' : lm.State} (nd : s'.nd = s.nd) (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) :
    coreWakeRank s' = coreWakeRank s := by
  unfold coreWakeRank knownNdCount; rw [nd, owed, start, len]

theorem arpAsksLeft_congr {s s' : lm.State} (nb : s'.neighbours = s.neighbours) :
    arpAsksLeft s' = arpAsksLeft s := by
  unfold arpAsksLeft; rw [nb]

theorem pureExactArpDue_congr {s s' : lm.State} (addr : s'.addresses_len = s.addresses_len)
    (nb : s'.neighbours = s.neighbours) : pureExactArpDue s' = pureExactArpDue s := by
  unfold pureExactArpDue; rw [addr, nb]

theorem arpFlag_congr {s s' : lm.State} (arp : s'.arp_due = s.arp_due)
    (addr : s'.addresses_len = s.addresses_len) (nb : s'.neighbours = s.neighbours) :
    arpFlag s' = arpFlag s := by
  unfold arpFlag; rw [arp, pureExactArpDue_congr addr nb]

theorem pureNextDue_of_nd {s s' : lm.State} (nd : s'.nd = s.nd) : pureNextDue s' = pureNextDue s := by
  unfold pureNextDue; rw [nd]

theorem dueFlag_congr {s s' : lm.State} (due : s'.due = s.due) (nd : s'.nd = s.nd) :
    dueFlag s' = dueFlag s := by
  unfold dueFlag; rw [due, pureNextDue_of_nd nd]

/-- **`nhRank` reads these fields only.** -/
theorem nhRank_congr {s s' : lm.State} (nd : s'.nd = s.nd) (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len)
    (nb : s'.neighbours = s.neighbours) (arp : s'.arp_due = s.arp_due)
    (addr : s'.addresses_len = s.addresses_len) (due : s'.due = s.due) :
    nhRank s' = nhRank s := by
  rw [nhRank_eq, nhRank_eq, coreWakeRank_congr nd owed start len, arpAsksLeft_congr nb,
    arpFlag_congr arp addr nb, dueFlag_congr due nd]

/-! ## `next_arp` is `pureExactArpDue` -/

theorem foldl_min_le_init' {α : Type} (l : List α) (f : α → Option Nat) (acc : Nat) :
    l.foldl (fun a x => match f x with | some v => min a v | none => a) acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases f x with
    | none => exact ih acc
    | some v => exact Nat.le_trans (ih (min acc v)) (Nat.min_le_left _ _)

theorem foldl_min_le_mem' {α : Type} (l : List α) (f : α → Option Nat) (acc : Nat) :
    ∀ x ∈ l, ∀ v, f x = some v →
      l.foldl (fun a y => match f y with | some u => min a u | none => a) acc ≤ v := by
  induction l generalizing acc with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx v hv
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hv]
      exact Nat.le_trans (foldl_min_le_init' ys f (min acc v)) (Nat.min_le_right _ _)
    · cases hfy : f y with
      | none => exact ih acc x hmem v hv
      | some u => exact ih (min acc u) x hmem v hv

theorem le_foldl_min' {α : Type} (l : List α) (f : α → Option Nat) (acc d : Nat)
    (hd_acc : d ≤ acc) (hd_all : ∀ x ∈ l, ∀ v, f x = some v → d ≤ v) :
    d ≤ l.foldl (fun a x => match f x with | some v => min a v | none => a) acc := by
  induction l generalizing acc with
  | nil => exact hd_acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases hfx : f x with
    | none => exact ih acc hd_acc (fun y hy => hd_all y (List.mem_cons_of_mem _ hy))
    | some v =>
      exact ih (min acc v) (le_min hd_acc (hd_all x List.mem_cons_self v hfx))
        (fun y hy => hd_all y (List.mem_cons_of_mem _ hy))

/-- **`next_arp` answers `pureExactArpDue`.** -/
theorem next_arp_val {s : lm.State} {due : U64}
    (run : fictionet_layer_link.Link.next_arp lm.mem s = ok due) : due.val = pureExactArpDue s := by
  obtain ⟨due', hdue, hdue0, hduepos⟩ := next_arp_spec s
  rw [run] at hdue
  cases Result.ok_injective hdue
  by_cases h0 : s.addresses_len.val = 0
  · rw [hdue0 h0]
    simp only [pureExactArpDue, h0, ↓reduceIte]
  · simp only [pureExactArpDue, h0, ↓reduceIte]
    let f : Neighbour → Option Nat := fun n =>
      match n.kept, n.want with
      | .Wanted, .Yes | .Unresolved, .Yes => some (activeAt (arpRetryAt n))
      | _, _ => none
    have hfold_eq :
        s.neighbours.val.foldl (fun acc n =>
          match n.kept, n.want with
          | .Wanted, .Yes | .Unresolved, .Yes => min acc (activeAt (arpRetryAt n))
          | _, _ => acc) U64.max =
        s.neighbours.val.foldl (fun a x => match f x with | some v => min a v | none => a) U64.max := by
      congr 1; funext acc n; cases hk : n.kept <;> cases hw : n.want <;> simp [f, hk, hw]
    have hle1 : due.val ≤ s.neighbours.val.foldl
        (fun a x => match f x with | some v => min a v | none => a) U64.max := by
      apply le_foldl_min'
      · have := due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
      · intro n hn v hv
        cases hk : n.kept <;> cases hw : n.want <;> simp only [f, hk, hw] at hv <;> cases hv <;>
          exact (hduepos (by omega)).below n hn (by rw [hk]; rfl) hw
    have hle2 : s.neighbours.val.foldl
        (fun a x => match f x with | some v => min a v | none => a) U64.max ≤ due.val := by
      rcases (hduepos (by omega)).reached with hmax | ⟨n, hn, hk, hw, heq⟩
      · rw [hmax]; exact foldl_min_le_init' _ _ _
      · exact foldl_min_le_mem' _ f U64.max n hn due.val (by
            cases kept : n.kept <;> rw [kept] at hk <;>
              first | (simp [f, kept, hw, heq]; done) | cases hk)
    exact (show due.val = s.neighbours.val.foldl
      (fun a x => match f x with | some v => min a v | none => a) U64.max by omega).trans hfold_eq.symm

/-- `pureExactArpDue` is at most `U64.max`. -/
theorem pureExactArpDue_le (s : lm.State) : pureExactArpDue s ≤ U64.max := by
  obtain ⟨due, run, -⟩ := next_arp_spec s
  rw [← next_arp_val run]
  have := due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega

end LinkNoHangs
