import FictionetRouter.Groups.options_LOOSE
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.Valid

/-! # Locating an IPv4 source route option

`options.route_of` scans the IPv4 options area using `end_of` and returns the
offset of the first Loose or Strict Source Route option, if any. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem route_of_loop_spec (header : Slice U8) (j : Usize)
    (hfit : header.length + 256 ≤ Usize.max) :
    options.route_of_loop header j ⦃ r =>
      match r with
      | none => True
      | some pos =>
        j.val ≤ pos.val ∧ pos.val < header.length ∧
        (header.val[pos.val]! = options.LOOSE ∨ header.val[pos.val]! = options.STRICT) ⦄ := by
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [options.route_of_loop]
    by_cases hlt : j < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hj : j.val < header.length := by scalar_tac
      step as ⟨kind, hkind⟩
      have hkind_eq : kind = header.val[j.val]! := by
        rw [hkind, getElem!_pos header.val j.val hj]
      by_cases hsr : (kind = options.LOOSE) || (kind = options.STRICT)
      · simp only [hsr, ↓reduceIte, WP.spec_ok]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hsr
        exact ⟨Nat.le_refl _, hj, by rw [← hkind_eq]; exact hsr⟩
      · simp only [hsr, Bool.false_eq_true, ↓reduceIte]
        step with end_of_progress header j hj hfit as ⟨e, hlt_e, hle_e⟩
        apply WP.spec_mono (ih (header.length - e.val) (by omega) e rfl)
        intro r hr
        cases r with
        | none => trivial
        | some pos => exact ⟨by omega, hr.2.1, hr.2.2⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]

theorem route_of_loop_valid (header : Slice U8) (j : Usize)
    (hfit : header.length + 256 ≤ Usize.max)
    (hvalid : SourceRoutesOkFrom header j.val) :
    options.route_of_loop header j ⦃ r =>
      match r with
      | none => True
      | some pos =>
        j.val ≤ pos.val ∧ pos.val + 1 < header.length ∧
        pos.val + header.val[pos.val + 1]!.val ≤ header.length ∧
        RouteOptOk header.val[pos.val + 1]!.val header.val[pos.val + 2]!.val ⦄ := by
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [options.route_of_loop]
    by_cases hlt : j < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hj : j.val < header.length := by scalar_tac
      step as ⟨kind, hkind⟩
      have hkind_eq : kind = header.val[j.val]! := by
        rw [hkind, getElem!_pos header.val j.val hj]
      unfold SourceRoutesOkFrom at hvalid
      simp only [hj, ↓reduceDIte] at hvalid
      by_cases hsr : (kind = options.LOOSE) || (kind = options.STRICT)
      · simp only [hsr, ↓reduceIte, WP.spec_ok]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hsr
        have hkval : header.val[j.val]!.val = 131 ∨ header.val[j.val]!.val = 137 := by
          rcases hsr with h1 | h2
          · left; rw [← hkind_eq, h1]; unfold options.LOOSE; rfl
          · right; rw [← hkind_eq, h2]; unfold options.STRICT; rfl
        have hk0 : header.val[j.val]!.val ≠ 0 := by omega
        have hk1 : header.val[j.val]!.val ≠ 1 := by omega
        simp only [hk0, hk1, ↓reduceIte] at hvalid
        obtain ⟨h1lt, _, hle, hrt, _⟩ := hvalid
        exact ⟨Nat.le_refl _, h1lt, hle, hrt hkval⟩
      · simp only [hsr, Bool.false_eq_true, ↓reduceIte]
        step with end_of_spec header j hj hfit as ⟨e, hlt_e, hle_e, he0, he1, he2⟩
        have hvalid_e : SourceRoutesOkFrom header e.val := by
          by_cases hk0 : header.val[j.val]!.val = 0
          · have : e.val = header.length := he0 (UScalar.eq_of_val_eq hk0)
            unfold SourceRoutesOkFrom
            have hnot : ¬ e.val < header.length := by omega
            simp only [hnot, ↓reduceDIte]
          · simp only [hk0, ↓reduceIte] at hvalid
            by_cases hk1 : header.val[j.val]!.val = 1
            · simp only [hk1, ↓reduceIte] at hvalid
              have : e.val = j.val + 1 := he1 (UScalar.eq_of_val_eq hk1)
              rw [this]; exact hvalid
            · simp only [hk1, ↓reduceIte] at hvalid
              obtain ⟨h1lt, h2sz, hle, _, hrest⟩ := hvalid
              have hn0 : header.val[j.val]! ≠ 0#u8 := fun hc => hk0 (congrArg UScalar.val hc)
              have hn1 : header.val[j.val]! ≠ 1#u8 := fun hc => hk1 (congrArg UScalar.val hc)
              have : e.val = j.val + header.val[j.val + 1]!.val := he2 hn0 hn1 h1lt h2sz hle
              rw [this]; exact hrest h2sz
        apply WP.spec_mono (ih (header.length - e.val) (by omega) e hvalid_e rfl)
        intro r hr
        cases r with
        | none => trivial
        | some pos => exact ⟨by omega, hr.2⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]

theorem route_of_spec (header : Slice U8) (hfit : header.length + 256 ≤ Usize.max) :
    options.route_of header ⦃ r =>
      match r with
      | none => True
      | some pos =>
        20 ≤ pos.val ∧ pos.val < header.length ∧
        (header.val[pos.val]! = options.LOOSE ∨ header.val[pos.val]! = options.STRICT) ⦄ :=
  route_of_loop_spec header 20#usize hfit

theorem route_of_valid (header : Slice U8) (hvalid : SourceRoutesOk header) :
    options.route_of header ⦃ r =>
      match r with
      | none => True
      | some pos =>
        20 ≤ pos.val ∧ pos.val + 1 < header.length ∧
        pos.val + header.val[pos.val + 1]!.val ≤ header.length ∧
        RouteOptOk header.val[pos.val + 1]!.val header.val[pos.val + 2]!.val ⦄ :=
  route_of_loop_valid header 20#usize (by have := hvalid.2.1; scalar_tac) hvalid.2.2

end RouterProofs.Effect.Options
