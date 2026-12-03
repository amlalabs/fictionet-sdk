import IpLayerReassembleBase
import IpLayerWire
import IpLayerRuns

/-! # Reassembly: slot phases, wake times (`minWake`) and keys (`keyOf`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- Whether a slot phase is active (`Gathering` or `Abandoned`). -/
def _root_.fictionet_layer_ip.reasm.Phase.isActive : reasm.Phase → Bool
  | .Gathering => true
  | .Abandoned => true
  | .Free => false
  | .Held => false

/-- Alias for `reasm.Phase.isActive` inside `IpLayerReassemble`. -/
abbrev Phase.isActive := reasm.Phase.isActive

/-- The clamped wake timestamp of a slot deadline (`u64::MAX` maps to `u64::MAX - 1`). -/
def slotWake (deadline : U64) : Nat :=
  if deadline.val = U64.max then U64.max - 1 else deadline.val

/-- Per-slot wake contribution (`slotWake` when active, `U64.max` when inactive). -/
def slotWakeOpt (sl : reasm.Slot) : Nat :=
  if sl.phase.isActive then slotWake sl.deadline else U64.max

/-- Earliest wake timestamp across `slots`, starting from `init` (default `U64.max`). -/
def minWake (slots : List reasm.Slot) (init : Nat := U64.max) : Nat :=
  slots.foldl (fun acc sl =>
    if sl.phase.isActive && slotWake sl.deadline < acc then slotWake sl.deadline else acc) init

theorem slotWake_lt_max (d : U64) : slotWake d < U64.max := by
  unfold slotWake
  have hle : d.val ≤ U64.max := by scalar_tac
  have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
  split_ifs with h <;> omega

theorem minWake_eq_foldl_min (slots : List reasm.Slot) :
    ∀ acc, acc ≤ U64.max →
      minWake slots acc = slots.foldl (fun a sl => min a (slotWakeOpt sl)) acc := by
  induction slots with
  | nil => intro acc _; rfl
  | cons sl rest ih =>
    intro acc hacc
    unfold minWake
    simp only [List.foldl_cons]
    have hstep : (if sl.phase.isActive && slotWake sl.deadline < acc then slotWake sl.deadline else acc) =
        min acc (slotWakeOpt sl) := by
      unfold slotWakeOpt
      cases sl.phase.isActive
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [Bool.true_and, decide_eq_true_eq]
        split_ifs <;> omega
    rw [hstep]
    exact ih (min acc (slotWakeOpt sl)) (Nat.le_trans (Nat.min_le_left _ _) hacc)

theorem foldl_min_init (l : List reasm.Slot) (a b : Nat) :
    l.foldl (fun acc sl => min acc (slotWakeOpt sl)) (min a b) =
      min a (l.foldl (fun acc sl => min acc (slotWakeOpt sl)) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hassoc : min (min a b) (slotWakeOpt x) = min a (min b (slotWakeOpt x)) := by omega
    rw [hassoc, ih]

theorem minWake_le_init (slots : List reasm.Slot) (init : Nat) (hi : init ≤ U64.max) :
    minWake slots init ≤ init := by
  rw [minWake_eq_foldl_min slots init hi]
  induction slots generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (min init (slotWakeOpt x)) (Nat.le_trans (Nat.min_le_left _ _) hi))
      (Nat.min_le_left _ _)

theorem minWake_le_mem (slots : List reasm.Slot) (sl : reasm.Slot)
    (hmem : sl ∈ slots) (hact : sl.phase.isActive = true) :
    minWake slots U64.max ≤ slotWake sl.deadline := by
  rw [minWake_eq_foldl_min slots U64.max (le_refl _)]
  induction slots with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [show min U64.max (slotWakeOpt x) = min (slotWakeOpt x) U64.max by omega, foldl_min_init]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [slotWakeOpt, hact, ↓reduceIte]
      exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih htail)

theorem minWake_eq_max_iff (slots : List reasm.Slot) :
    minWake slots U64.max = U64.max ↔ ∀ sl ∈ slots, sl.phase.isActive = false := by
  rw [minWake_eq_foldl_min slots U64.max (le_refl _)]
  induction slots with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [show min U64.max (slotWakeOpt x) = min (slotWakeOpt x) U64.max by omega, foldl_min_init]
    have hxs_le : xs.foldl (fun acc sl => min acc (slotWakeOpt sl)) U64.max ≤ U64.max := by
      rw [← minWake_eq_foldl_min xs U64.max (le_refl _)]
      exact minWake_le_init xs U64.max (le_refl _)
    have hx_le : slotWakeOpt x ≤ U64.max := by
      unfold slotWakeOpt
      cases x.phase.isActive
      · simp
      · simp; exact Nat.le_of_lt (slotWake_lt_max x.deadline)
    constructor
    · intro heq
      have hx_eq : slotWakeOpt x = U64.max := by omega
      have hxs_eq : xs.foldl (fun acc sl => min acc (slotWakeOpt sl)) U64.max = U64.max := by omega
      refine ⟨?_, ih.mp hxs_eq⟩
      cases hxa : x.phase.isActive with
      | false => rfl
      | true =>
        simp only [slotWakeOpt, hxa, ↓reduceIte] at hx_eq
        exact absurd hx_eq (Nat.ne_of_lt (slotWake_lt_max x.deadline))
    · rintro ⟨hxa, hrest⟩
      have hxs_eq := ih.mpr hrest
      rw [hxs_eq]
      simp only [slotWakeOpt, hxa, Bool.false_eq_true, ↓reduceIte, Nat.min_self]

theorem minWake_set_from_inactive (slots : List reasm.Slot) (i : Nat) (sl' : reasm.Slot)
    (hi : i < slots.length) (hinact : (slots[i]'hi).phase.isActive = false)
    (hact' : sl'.phase.isActive = true) :
    minWake (slots.set i sl') U64.max = min (minWake slots U64.max) (slotWake sl'.deadline) := by
  rw [minWake_eq_foldl_min _ U64.max (le_refl _), minWake_eq_foldl_min _ U64.max (le_refl _)]
  induction slots generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons]
      simp only [List.getElem_cons_zero] at hinact
      have h1 : min U64.max (slotWakeOpt sl') = min (slotWake sl'.deadline) U64.max := by
        simp only [slotWakeOpt, hact', ↓reduceIte]
        have := slotWake_lt_max sl'.deadline; omega
      have h2 : min U64.max (slotWakeOpt x) = U64.max := by
        simp only [slotWakeOpt, hinact, Bool.false_eq_true, ↓reduceIte, Nat.min_self]
      rw [h1, foldl_min_init, h2]
      omega
    | succ k =>
      simp only [List.set_cons_succ, List.foldl_cons]
      simp only [List.getElem_cons_succ] at hinact
      have hk : k < xs.length := by simp at hi; omega
      rw [show min U64.max (slotWakeOpt x) = min (slotWakeOpt x) U64.max by omega,
        foldl_min_init, foldl_min_init, ih k hk hinact]
      omega

theorem minWake_set_same_wake (slots : List reasm.Slot) (i : Nat) (sl' : reasm.Slot)
    (hi : i < slots.length) (hsame : slotWakeOpt sl' = slotWakeOpt (slots[i]'hi)) :
    minWake (slots.set i sl') U64.max = minWake slots U64.max := by
  rw [minWake_eq_foldl_min _ U64.max (le_refl _), minWake_eq_foldl_min _ U64.max (le_refl _)]
  induction slots generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons]
      simp only [List.getElem_cons_zero] at hsame
      rw [hsame]
    | succ k =>
      simp only [List.set_cons_succ, List.foldl_cons]
      simp only [List.getElem_cons_succ] at hsame
      have hk : k < xs.length := by simp at hi; omega
      rw [show min U64.max (slotWakeOpt x) = min (slotWakeOpt x) U64.max by omega,
        foldl_min_init, foldl_min_init, ih k hk hsame]

/-- The `rfc/ip` reassembly key represented by a concrete `reasm.Key`. -/
def keyOf (k : reasm.Key) : FictionetSpec.Ip.Host.Key :=
  match k.version with
  | .V4 => .v4 (natBytes 4 k.source.val) (natBytes 4 k.destination.val) k.protocol.val k.id.val
  | .V6 => .v6 (natBytes 16 k.source.val) (natBytes 16 k.destination.val) k.id.val

/-- Canonical field bounds on a `reasm.Key` ensuring `keyOf` is injective. -/
def KeyCanonical (k : reasm.Key) : Prop :=
  match k.version with
  | .V4 => k.source.val < 2 ^ 32 ∧ k.destination.val < 2 ^ 32 ∧ k.id.val < 2 ^ 16
  | .V6 => k.protocol = 0#u8

theorem keyOf_inj {a b : reasm.Key} (ha : KeyCanonical a) (hb : KeyCanonical b)
    (heq : keyOf a = keyOf b) : a = b := by
  cases a with
  | mk sa da ida va pa =>
    cases b with
    | mk sb db idb vb pb =>
      cases va <;> cases vb <;> simp only [keyOf, KeyCanonical] at ha hb heq
      · obtain ⟨hsrc, hdst, hpr, hid⟩ := FictionetSpec.Ip.Host.Key.v4.inj heq
        have hs : sa = sb := UScalar.eq_of_val_eq (natBytes4_inj _ _ ha.1 hb.1 hsrc)
        have hd : da = db := UScalar.eq_of_val_eq (natBytes4_inj _ _ ha.2.1 hb.2.1 hdst)
        have hp : pa = pb := UScalar.eq_of_val_eq hpr
        have hi : ida = idb := UScalar.eq_of_val_eq hid
        subst hs hd hp hi
        rfl
      · cases heq
      · cases heq
      · obtain ⟨hsrc, hdst, hid⟩ := FictionetSpec.Ip.Host.Key.v6.inj heq
        have hs : sa = sb := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) hsrc)
        have hd : da = db := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) hdst)
        have hi : ida = idb := UScalar.eq_of_val_eq hid
        rw [ha, hb]
        subst hs hd hi
        rfl

theorem same_key_spec (a b : reasm.Key) :
    ∃ res, reasm.same_key a b = ok res ∧ (res = true ↔ a = b) := by
  cases a with
  | mk sa da ida va pa =>
    cases b with
    | mk sb db idb vb pb =>
      unfold reasm.same_key
      cases va <;> cases vb
      · refine ⟨((((true && decide (sa = sb)) && decide (da = db)) && decide (pa = pb)) && decide (ida = idb)),
            by simp only [bind_ok], ?_⟩
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, reasm.Key.mk.injEq, true_and]
        constructor
        · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      · refine ⟨false, by simp only [bind_ok, Bool.false_and], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h; exact reasm.Version.noConfusion (congrArg reasm.Key.version h)
      · refine ⟨false, by simp only [bind_ok, Bool.false_and], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h; exact reasm.Version.noConfusion (congrArg reasm.Key.version h)
      · refine ⟨((((true && decide (sa = sb)) && decide (da = db)) && decide (pa = pb)) && decide (ida = idb)),
            by simp only [bind_ok], ?_⟩
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, reasm.Key.mk.injEq, true_and]
        constructor
        · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

/-! ### Pairwise distinct-key list helpers -/

theorem list_take_set {α : Type} (l : List α) (n i : Nat) (x : α) :
    (l.set i x).take n = (l.take n).set i x := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set]
  · intro k hk1 hk2
    rw [List.getElem_take]
    by_cases hik : i = k
    · subst hik
      rw [List.getElem_set_self, List.getElem_set_self]
    · rw [List.getElem_set_ne hik, List.getElem_set_ne hik, List.getElem_take]

/-! ### `any_marked` and `all_marked` -/
end IpLayerReassemble
