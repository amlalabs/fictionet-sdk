module

public import Timers.Ops

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open TimersSpec

namespace TimersProofs

open TimersInternal

variable {N C : Usize}

/-! ## The spec's obligations -/

/-- `Result` as `Option`: failure is `none`. -/
def toOption {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

@[simp] theorem toOption_ok {α : Type} (a : α) : toOption (ok a) = some a := by
  simp [toOption]

/-- What `arm` returns, as the spec's `RowArmOutcome`. -/
def toRowArmOutcome : core.result.Result Unit timers.TimerArmError → RowArmOutcome
  | .Ok _ => .armed
  | .Err (.Full row) => .full row.val
  | .Err (.OutOfRange row) => .outOfRange row.val

/-- Row `r`'s deadline as the spec reads it: `none` for a row outside
`0..N` or a row with no timer. -/
def specDeadline (s : timers.TimerTable N C) (r : Nat) : Option Nat :=
  if r < N.val ∧ slotOf s r < s.len.val then some (deadlineOf s r) else none

/-- The spec table `t` holds what `s` holds: the capacity `C`, as many
timers, and the same deadline for every row number. -/
def Matches (s : timers.TimerTable N C) (t : TimerTable Nat) : Prop :=
  t.Valid compare ∧ t.capacity = C.val ∧ t.timers.length = s.len.val ∧
    ∀ k, TimerTable.deadline t k = specDeadline s k

/-- The spec table the state `s` holds. A valid table is fixed by its
capacity and deadlines (`TimerTable.ext_of_valid`), so this is the one
table `Matches s` names. -/
noncomputable def view (s : timers.TimerTable N C) : TimerTable Nat :=
  @dite _ (∃ t, Matches s t) (Classical.propDecidable _) (fun h => Classical.choose h)
    (fun _ => TimerTable.empty C.val)

/-- What every state the operations produce satisfies. -/
def Inv (s : timers.TimerTable N C) : Prop :=
  HeapInv s ∧ ∃ t : TimerTable Nat, Matches s t

theorem view_eq_of_matches {s : timers.TimerTable N C} {t : TimerTable Nat}
    (h : Matches s t) : view s = t := by
  have hex : ∃ t, Matches s t := ⟨t, h⟩
  unfold view
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hc := Classical.choose_spec hex
  exact TimerTable.ext_of_valid hc.1 h.1 (hc.2.1.trans h.2.1.symm)
    (fun k => (hc.2.2.2 k).trans (h.2.2.2 k).symm)

/-- Every timer of a matched table is for a row in `0..N`. -/
theorem key_lt_of_matches {s : timers.TimerTable N C} {t : TimerTable Nat} (hm : Matches s t)
    {e : Timer Nat} (he : e ∈ t.timers) : e.key < N.val := by
  have hd := (TimerTable.mem_iff_deadline hm.1 e).mp he
  rw [hm.2.2.2] at hd
  unfold specDeadline at hd
  split at hd
  · rename_i h; exact h.1
  · cases hd

/-- The row in slot 0 holds the first timer of the spec table. -/
theorem timers_eq_root_cons {s : timers.TimerTable N C} {t : TimerTable Nat}
    (hg : HeapInv s) (hm : Matches s t) (h0 : 0 < s.len.val) :
    t.timers = ⟨rowAt s 0, deadlineOf s (rowAt s 0)⟩ :: t.timers.tail := by
  apply TimerTable.timers_eq_cons_of_first hm.1
  · rw [TimerTable.mem_iff_deadline hm.1, hm.2.2.2]
    unfold specDeadline
    simp [(hg.1.2.1 0 h0).1, (hg.1.2.1 0 h0).2, h0]
  · intro x hx
    have hd := (TimerTable.mem_iff_deadline hm.1 x).mp hx
    rw [hm.2.2.2] at hd
    unfold specDeadline at hd
    split at hd
    · rename_i hin
      have hdx : deadlineOf s x.key = x.deadline := Option.some.inj hd
      have hrow := indexed_row hg.1 hin.1 hin.2
      have hroot := heap_root hg.2 _ hin.2
      rw [hrow] at hroot
      unfold Timer.Before
      rw [Nat.compare_eq_lt]
      unfold FiresBefore at hroot
      simp only [← hdx]
      exact hroot
    · cases hd

/-- After a state change that removes row `k`'s timer and keeps the other
deadlines, the state holds the spec's `cancel`. -/
theorem matches_cancel {s s' : timers.TimerTable N C} {t : TimerTable Nat}
    (hm : Matches s t) (k : Nat) (hd : s'.deadlines = s.deadlines)
    (hl : s'.len.val = if k < N.val ∧ slotOf s k < s.len.val then s.len.val - 1 else s.len.val)
    (hpres : ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∧ x ≠ k)) :
    Matches s' (TimerTable.cancel t k) := by
  have hD : deadlineOf s' = deadlineOf s := by unfold deadlineOf; rw [hd]
  refine ⟨TimerTable.cancel_valid hm.1 k, hm.2.1, ?_, fun j => ?_⟩
  · have := TimerTable.len_cancel hm.1 k
    unfold TimerTable.len at this
    rw [this, hm.2.2.2 k, hm.2.2.1, hl]
    unfold specDeadline
    split <;> simp
  · rw [TimerTable.deadline_cancel hm.1, hm.2.2.2]
    unfold specDeadline
    by_cases hjN : j < N.val
    · have hp := hpres j hjN
      by_cases hjk : j = k
      · subst hjk; simp at hp; simp [hp]
      · simp only [hjk, ↓reduceIte, ne_eq, not_false_eq_true, and_true, hjN, true_and] at hp ⊢
        rw [hD]
        by_cases h1 : slotOf s j < s.len.val
        · simp [h1, hp.mpr h1]
        · have : ¬ slotOf s' j < s'.len.val := fun h => h1 (hp.mp h)
          simp [h1, this]
    · simp [hjN]

/-- After `arm` sets row `k`'s deadline to `d`, the state holds the spec's
`arm`, when the spec arms it. -/
theorem matches_arm {s s' : timers.TimerTable N C} {t : TimerTable Nat}
    (hm : Matches s t) {k d : Nat} (hk : k < N.val)
    (harmed : (TimerTable.arm compare t k d).2 = .armed)
    (hD' : deadlineOf s' = update (deadlineOf s) k d)
    (hl' : s'.len.val = if slotOf s k < s.len.val then s.len.val else s.len.val + 1)
    (hpres : ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∨ x = k)) :
    Matches s' (TimerTable.arm compare t k d).1 := by
  refine ⟨TimerTable.arm_valid hm.1 k d, (TimerTable.capacity_arm t k d).trans hm.2.1,
    ?_, fun j => ?_⟩
  · have := TimerTable.len_arm hm.1 harmed
    unfold TimerTable.len at this
    rw [this, hm.2.2.2 k, hm.2.2.1, hl']
    unfold specDeadline
    by_cases h : slotOf s k < s.len.val <;> simp [h, hk]
  · rw [TimerTable.deadline_arm hm.1 harmed, hm.2.2.2]
    unfold specDeadline
    by_cases hjN : j < N.val
    · have hp := hpres j hjN
      by_cases hjk : j = k
      · subst hjk
        simp only [or_true, iff_true] at hp
        simp [hp, hD', update, hjN]
      · simp only [hjk, ↓reduceIte, or_false, hjN, true_and] at hp ⊢
        have hDj : deadlineOf s' j = deadlineOf s j := by rw [hD']; unfold update; simp [hjk]
        by_cases h1 : slotOf s j < s.len.val
        · simp [h1, hp.mpr h1, hDj]
        · have : ¬ slotOf s' j < s'.len.val := fun h => h1 (hp.mp h)
          simp [h1, this]
    · have hjk : j ≠ k := fun e => hjN (e ▸ hk)
      simp [hjN, hjk]

/-- An empty state holds the empty spec table of capacity `C`. -/
theorem inv_of_empty {s : timers.TimerTable N C} (hl0 : s.len.val = 0)
    (hP : ∀ r, r < N.val → slotOf s r = N.val) :
    Inv s ∧ view s = TimerTable.empty C.val := by
  have hm : Matches s (TimerTable.empty C.val : TimerTable Nat) := by
    refine ⟨TimerTable.empty_valid C.val, rfl, by simp [TimerTable.empty, hl0], fun k => ?_⟩
    rw [TimerTable.deadline_empty]
    unfold specDeadline
    simp [hl0]
  exact ⟨⟨⟨⟨by omega, fun j hj => by omega, fun r hr => .inr (hP r hr)⟩,
    fun j _ hj => by omega⟩, _, hm⟩, view_eq_of_matches hm⟩

/-- The translated table with `N` rows and room for `C` timers, as the
spec's `RowImplementation`: rows are every `usize`, times every `u64`. -/
noncomputable def implementation (N C : Usize) : RowImplementation where
  State := timers.TimerTable N C
  Index := Usize
  index := fun r => r.val
  Time := fictionet_core.Time
  ticks := fun (t : fictionet_core.Time) => t.micros.val
  new := toOption (timers.TimerTable.new N C)
  default := toOption (timers.TimerTable.Insts.CoreDefaultDefault.default N C)
  arm := fun s k d =>
    (toOption (timers.TimerTable.arm s k d)).map fun p => (p.2, toRowArmOutcome p.1)
  cancel := fun s k => toOption (timers.TimerTable.cancel s k)
  len := fun s => (toOption (timers.TimerTable.impl.len s)).map (·.val)
  isEmpty := fun s => toOption (timers.TimerTable.is_empty s)
  deadline := fun s k => toOption (timers.TimerTable.deadline s k)
  nextDeadline := fun s => toOption (timers.TimerTable.next_deadline s)
  popDue := fun s now => (toOption (timers.TimerTable.pop_due s now)).map fun p => (p.2, p.1)
  view := view
  Inv := Inv

/-- The translated timer table meets the spec's row obligations for every
row count `N` and every capacity `C` a `usize` holds, over every `usize`
row and every `u64` time. -/
theorem timers_refines (N C : Usize) :
    RequiredRowRefinement N.val C.val (2 ^ UScalarTy.Usize.numBits) (implementation N C) := by
  exact {
  index_injective := fun a b h => (UScalar.eq_equiv a b).mpr h
  index_range := fun m => by
    constructor
    · intro h
      exact ⟨UScalar.ofNatCore m h, UScalar.ofNatCore_val_eq h⟩
    · rintro ⟨k, rfl⟩
      exact UScalar.hBounds (ty := .Usize) k
  ticks_injective := fun ⟨a⟩ ⟨b⟩ h => congrArg _ ((UScalar.eq_equiv a b).mpr h)
  ticks_range := fun m => by
    constructor
    · intro h
      have hb : m < 2 ^ UScalarTy.U64.numBits := by simpa [tickLimit] using h
      exact ⟨⟨UScalar.ofNatCore m hb⟩, UScalar.ofNatCore_val_eq hb⟩
    · rintro ⟨t, rfl⟩
      simpa [tickLimit, implementation] using t.micros.hBounds
  new_refines := by
    obtain ⟨s, hs, hl0, hP⟩ := new_spec N C
    obtain ⟨hi, hv⟩ := inv_of_empty hl0 hP
    exact ⟨s, by simp [implementation, hs], hi, hv⟩
  default_refines := by
    obtain ⟨s, hs, hl0, hP⟩ := default_spec N C
    obtain ⟨hi, hv⟩ := inv_of_empty hl0 hP
    exact ⟨s, by simp [implementation, hs], hi, hv⟩
  view_valid := fun s ⟨_, t, hm⟩ => by
    show (view s).Valid compare ∧ (view s).capacity = C.val ∧ ∀ e ∈ (view s).timers, e.key < N.val
    rw [view_eq_of_matches hm]
    exact ⟨hm.1, hm.2.1, fun e he => key_lt_of_matches hm he⟩
  arm_refines := fun s k d ⟨hg, t, hm⟩ => by
    show ∃ s' o, (toOption (timers.TimerTable.arm s k d)).map
        (fun p => (p.2, toRowArmOutcome p.1)) = some (s', o) ∧ Inv s' ∧
      (view s', o) = rowArm N.val (view s) k.val d.micros.val
    rw [view_eq_of_matches hm]
    have h := arm_spec s hg k d
    by_cases hr : k.val < N.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h
      by_cases hroom : slotOf s k.val < s.len.val ∨ s.len.val < C.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hroom)] at h
        obtain ⟨s', harm, hg', hD', hl', hpres⟩ := h
        have harmed : (TimerTable.arm compare t k.val d.micros.val).2 = .armed := by
          cases ho : (TimerTable.arm compare t k.val d.micros.val).2 with
          | armed => rfl
          | full =>
            obtain ⟨hnone, hcap⟩ := (TimerTable.arm_full_iff k.val d.micros.val).mp ho
            rw [hm.2.2.2] at hnone
            unfold specDeadline at hnone
            have hout : ¬ slotOf s k.val < s.len.val := fun h => by simp [hr, h] at hnone
            rw [hm.2.1, hm.2.2.1] at hcap
            omega
        have hm' := matches_arm hm hr harmed hD' hl' hpres
        refine ⟨s', .armed, by simp [harm, toRowArmOutcome], ⟨hg', _, hm'⟩, ?_⟩
        rw [view_eq_of_matches hm']
        simp only [rowArm, hr, ↓reduceIte, harmed]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hroom)] at h
        have hfull : (TimerTable.arm compare t k.val d.micros.val).2 = .full := by
          refine (TimerTable.arm_full_iff k.val d.micros.val).mpr ⟨?_, ?_⟩
          · rw [hm.2.2.2]; unfold specDeadline; simp only [hr, true_and]
            exact ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hroom (.inl h')))
          · rw [hm.2.1, hm.2.2.1]; omega
        have heq : TimerTable.arm compare t k.val d.micros.val = (t, .full) :=
          Prod.ext (TimerTable.arm_full_unchanged hfull) hfull
        refine ⟨s, .full k.val, by simp [h, toRowArmOutcome], ⟨hg, t, hm⟩, ?_⟩
        rw [view_eq_of_matches hm]
        simp only [rowArm, hr, ↓reduceIte, heq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h
      refine ⟨s, .outOfRange k.val, by simp [h, toRowArmOutcome], ⟨hg, t, hm⟩, ?_⟩
      rw [view_eq_of_matches hm]
      simp only [rowArm, hr, ↓reduceIte]
  cancel_refines := fun s k ⟨hg, t, hm⟩ => by
    obtain ⟨s', hc, hg', hd', hl', hpres⟩ := cancel_spec s hg k
    have hm' := matches_cancel hm k.val hd' hl' hpres
    refine ⟨s', by simp [implementation, hc], ⟨hg', _, hm'⟩, ?_⟩
    show view s' = TimerTable.cancel (view s) k.val
    rw [view_eq_of_matches hm', view_eq_of_matches hm]
  len_refines := fun (s : timers.TimerTable N C) ⟨_, t, hm⟩ => by
    show (toOption (timers.TimerTable.impl.len s)).map (·.val) = some (TimerTable.len (view s))
    rw [view_eq_of_matches hm, len_spec, toOption_ok]
    simp [TimerTable.len, hm.2.2.1]
  isEmpty_refines := fun (s : timers.TimerTable N C) ⟨_, t, hm⟩ => by
    show toOption (timers.TimerTable.is_empty s) = some (decide (TimerTable.len (view s) = 0))
    rw [view_eq_of_matches hm, is_empty_spec, toOption_ok]
    simp [TimerTable.len, hm.2.2.1]
  deadline_refines := fun s k ⟨_, t, hm⟩ => by
    obtain ⟨r, hr, hrv⟩ := deadline_spec s k
    refine ⟨r, by simp [implementation, hr], ?_⟩
    show r.map (fun t : Time => t.micros.val) = TimerTable.deadline (view s) k.val
    rw [view_eq_of_matches hm, hm.2.2.2, hrv]
    rfl
  nextDeadline_refines := fun s ⟨hg, t, hm⟩ => by
    obtain ⟨r, hr, hrv⟩ := next_deadline_spec s hg
    refine ⟨r, by simp [implementation, hr], ?_⟩
    show r.map (fun t : Time => t.micros.val) = TimerTable.nextDeadline (view s)
    rw [view_eq_of_matches hm, hrv]
    unfold TimerTable.nextDeadline
    by_cases h0 : s.len.val = 0
    · have : t.timers = [] := List.eq_nil_of_length_eq_zero (hm.2.2.1.trans h0)
      simp [h0, this]
    · rw [timers_eq_root_cons hg hm (Nat.pos_of_ne_zero h0)]
      simp [h0]
  popDue_refines := fun s now ⟨hg, t, hm⟩ => by
    show ∃ s' r, (toOption (timers.TimerTable.pop_due s now)).map (fun p => (p.2, p.1)) =
        some (s', r) ∧ Inv s' ∧ view s' = (TimerTable.popDue (view s) now.micros.val).1 ∧
      r.map (fun e => Timer.mk e.1.val e.2.micros.val) = (TimerTable.popDue (view s) now.micros.val).2
    rw [view_eq_of_matches hm]
    obtain ⟨hz, hlate, hdue⟩ := pop_due_spec s hg now
    by_cases h0 : s.len.val = 0
    · have hnil : t.timers = [] := List.eq_nil_of_length_eq_zero (hm.2.2.1.trans h0)
      have hpop : TimerTable.popDue t now.micros.val = (t, none) := by
        unfold TimerTable.popDue; rw [hnil]
      refine ⟨s, none, by simp [hz h0], ⟨hg, t, hm⟩, ?_, ?_⟩
      · rw [view_eq_of_matches hm, hpop]
      · rw [hpop]; rfl
    · have hpos := Nat.pos_of_ne_zero h0
      have hroot := timers_eq_root_cons hg hm hpos
      by_cases hle : deadlineOf s (rowAt s 0) ≤ now.micros.val
      · obtain ⟨s', r, tm, hp, hrv, htv, hg', hd', hl', hpres⟩ := hdue hpos hle
        have hkey : rowAt s 0 < N.val := (hg.1.2.1 0 hpos).1
        have hpop : TimerTable.popDue t now.micros.val =
            ({ t with timers := t.timers.tail }, some ⟨rowAt s 0, deadlineOf s (rowAt s 0)⟩) := by
          unfold TimerTable.popDue; rw [hroot]; simp [hle]
        have hcancel := TimerTable.cancel_eq_of_cons hm.1 hroot
        have hm' : Matches s' (TimerTable.cancel t (rowAt s 0)) :=
          matches_cancel hm (rowAt s 0) hd'
            (by simp only [hkey, (hg.1.2.1 0 hpos).2, hpos, and_self, ↓reduceIte]; omega) hpres
        rw [hcancel] at hm'
        refine ⟨s', some (r, tm), by simp [hp], ⟨hg', _, hm'⟩, ?_, ?_⟩
        · rw [view_eq_of_matches hm', hpop]
        · rw [hpop]; simp [hrv, htv]
      · have hpop : TimerTable.popDue t now.micros.val = (t, none) := by
          unfold TimerTable.popDue; rw [hroot]; simp [hle]
        refine ⟨s, none, by simp [hlate hpos (by omega)], ⟨hg, t, hm⟩, ?_, ?_⟩
        · rw [view_eq_of_matches hm, hpop]
        · rw [hpop]; rfl }

#print axioms timers_refines

end TimersProofs
