import FictionetRouter.Groups.options_LOOSE
import RouterProofs.Effect.Options.EndOf

/-! # Well-formed IPv4 options predicates

Predicates capturing the per-option invariants checked by `options.fault` and
preserved across `options.record` and `options.follow_route`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

/-- Well-formedness of a Record Route or Source Route option (`size` = length byte,
`ptr` = pointer byte), matching RFC 791 section 3.1. -/
def RouteOptOk (size ptr : Nat) : Prop :=
  3 ≤ size ∧ (size - 3) % 4 = 0 ∧ 4 ≤ ptr ∧ (ptr ≤ size → ptr % 4 = 0 ∧ ptr + 3 ≤ size)

/-- Well-formedness of an Internet Timestamp option (`size` = length byte,
`ptr` = pointer byte, `flags` = overflow/flag byte) for a router that will stamp it. -/
def TimestampOptOk (size ptr flags : Nat) : Prop :=
  4 ≤ size ∧ 5 ≤ ptr ∧
  (flags % 16 = 0 ∨ flags % 16 = 1 ∨ flags % 16 = 3) ∧
  (size < ptr → flags / 16 < 15) ∧
  (ptr ≤ size →
    let entry := if flags % 16 = 0 then 4 else 8
    (ptr - 5) % entry = 0 ∧ ptr + entry - 1 ≤ size)

/-- All options in `header` from offset `j` onward are framed and satisfy their
record/route/timestamp rules. -/
def OptionsOkFrom (header : Slice U8) (j : Nat) : Prop :=
  if _hj : j < header.length then
    if header.val[j]!.val = 0 then True
    else if header.val[j]!.val = 1 then OptionsOkFrom header (j + 1)
    else
      j + 1 < header.length ∧
      2 ≤ header.val[j + 1]!.val ∧ j + header.val[j + 1]!.val ≤ header.length ∧
      ((header.val[j]!.val = 7 ∨ header.val[j]!.val = 131 ∨ header.val[j]!.val = 137) →
        RouteOptOk header.val[j + 1]!.val header.val[j + 2]!.val) ∧
      (header.val[j]!.val = 68 →
        TimestampOptOk header.val[j + 1]!.val header.val[j + 2]!.val header.val[j + 3]!.val) ∧
      (2 ≤ header.val[j + 1]!.val → OptionsOkFrom header (j + header.val[j + 1]!.val))
  else True
termination_by header.length - j
decreasing_by
  all_goals omega

/-- All options in `header` from offset `j` onward are framed and every source
route option satisfies `RouteOptOk`. Preserved by `options.record`. -/
def SourceRoutesOkFrom (header : Slice U8) (j : Nat) : Prop :=
  if _hj : j < header.length then
    if header.val[j]!.val = 0 then True
    else if header.val[j]!.val = 1 then SourceRoutesOkFrom header (j + 1)
    else
      j + 1 < header.length ∧
      2 ≤ header.val[j + 1]!.val ∧ j + header.val[j + 1]!.val ≤ header.length ∧
      ((header.val[j]!.val = 131 ∨ header.val[j]!.val = 137) →
        RouteOptOk header.val[j + 1]!.val header.val[j + 2]!.val) ∧
      (2 ≤ header.val[j + 1]!.val → SourceRoutesOkFrom header (j + header.val[j + 1]!.val))
  else True
termination_by header.length - j
decreasing_by
  all_goals omega

/-- Full IPv4 header options invariant established by `options.fault header = ok none`. -/
def OptionsOk (header : Slice U8) : Prop :=
  20 ≤ header.length ∧ header.length ≤ 60 ∧ OptionsOkFrom header 20

/-- Source-route invariant preserved by `options.record` and needed by `options.follow_route`. -/
def SourceRoutesOk (header : Slice U8) : Prop :=
  20 ≤ header.length ∧ header.length ≤ 60 ∧ SourceRoutesOkFrom header 20

theorem optionsOkFrom_to_sourceRoutesOkFrom (header : Slice U8) (j : Nat)
    (h : OptionsOkFrom header j) : SourceRoutesOkFrom header j := by
  generalize hk : header.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    unfold OptionsOkFrom at h
    unfold SourceRoutesOkFrom
    split at h <;> rename_i hj
    · simp only [hj, ↓reduceDIte]
      split at h <;> rename_i hk0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        split at h <;> rename_i hk1
        · simp only [hk1, ↓reduceIte]
          exact ih (header.length - (j + 1)) (by omega) (j + 1) h rfl
        · simp only [hk1, ↓reduceIte]
          obtain ⟨h1, h2, hle, hrt, _, hrest⟩ := h
          refine ⟨h1, h2, hle, fun hsr => hrt (Or.inr hsr), fun _ => ?_⟩
          exact ih (header.length - (j + header.val[j + 1]!.val)) (by omega) _ (hrest h2) rfl
    · simp only [hj, ↓reduceDIte]

theorem optionsOk_to_sourceRoutesOk (header : Slice U8) (h : OptionsOk header) :
    SourceRoutesOk header :=
  ⟨h.1, h.2.1, optionsOkFrom_to_sourceRoutesOkFrom header 20 h.2.2⟩

theorem sourceRoutesOkFrom_congr (h1 h2 : Slice U8) (j : Nat)
    (hlen : h1.length = h2.length)
    (heq : ∀ idx, j ≤ idx → idx < h1.length → h1.val[idx]! = h2.val[idx]!)
    (hok : SourceRoutesOkFrom h1 j) : SourceRoutesOkFrom h2 j := by
  generalize hk : h1.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    unfold SourceRoutesOkFrom at hok ⊢
    by_cases hj : j < h1.length
    · have hj2 : j < h2.length := by omega
      simp only [hj, ↓reduceDIte] at hok
      simp only [hj2, ↓reduceDIte]
      have hkj : h1.val[j]! = h2.val[j]! := heq j (Nat.le_refl _) hj
      rw [← hkj]
      split at hok <;> rename_i hk0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        split at hok <;> rename_i hk1
        · simp only [hk1, ↓reduceIte]
          exact ih (h1.length - (j + 1)) (by omega) (j + 1)
            (fun idx hge hlt => heq idx (by omega) hlt) hok rfl
        · simp only [hk1, ↓reduceIte]
          obtain ⟨h1lt, h2sz, hle, hrt, hrest⟩ := hok
          have hsz : h1.val[j + 1]! = h2.val[j + 1]! := heq (j + 1) (by omega) h1lt
          rw [← hsz]
          refine ⟨by omega, h2sz, by omega, fun hsr => ?_, fun _ => ?_⟩
          · have hrt' := hrt hsr
            have h2lt : j + 2 < h1.length := by have := hrt'.1; omega
            rw [← heq (j + 2) (by omega) h2lt]
            exact hrt'
          · exact ih (h1.length - (j + h1.val[j + 1]!.val)) (by omega) _
              (fun idx hge hlt => heq idx (by omega) hlt) (hrest h2sz) rfl
    · have hj2 : ¬ j < h2.length := by omega
      simp only [hj2, ↓reduceDIte]

end RouterProofs.Effect.Options
