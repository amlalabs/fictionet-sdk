import FictionetEngineDns

/-! # `responder::names::strictly_below`, the one place proofs read it

`strictly_below x a y b` answers whether the name at `a` in `x` is below the
name at `b` in `y` with more labels: false when `zones::labels` counts no
more labels for it, else `zones::below`. `StrictlyBelow` states both
outcomes; `strictly_below_effect` is the only proof that reads the function. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Names

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

private theorem index_iff (x : Slice Std.U8) (here : Std.Usize) (t : Std.U8) :
    Slice.index_usize x here = ok t ↔ x.val[here.val]? = some t := by
  unfold Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  cases x.val[here.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result Std.U8) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]


/-- What `strictly_below x a y b` answers. -/
inductive StrictlyBelow (x : Slice Std.U8) (a : Std.Usize) (y : Slice Std.U8) (b : Std.Usize) :
    Bool → Prop
  /-- The name at `a` has no more labels than the one at `b`. -/
  | notMore {mine theirs : Std.Usize} (labelsX : zones.labels x a = ok mine)
      (labelsY : zones.labels y b = ok theirs) (le : mine.val ≤ theirs.val) :
      StrictlyBelow x a y b false
  /-- It has more: whether it is below, by `zones::below`. -/
  | more {mine theirs : Std.Usize} {r : Bool} (labelsX : zones.labels x a = ok mine)
      (labelsY : zones.labels y b = ok theirs) (gt : theirs.val < mine.val)
      (below : zones.below x a y b = ok r) : StrictlyBelow x a y b r

/-- The effect lemma of `responder::names::strictly_below`. -/
theorem strictly_below_effect (x : Slice Std.U8) (a : Std.Usize) (y : Slice Std.U8)
    (b : Std.Usize) (r : Bool) :
    responder.names.strictly_below x a y b = ok r ↔ StrictlyBelow x a y b r := by
  unfold responder.names.strictly_below
  constructor
  · intro e
    obtain ⟨mine, lx, e⟩ := bind_eq_ok.mp e
    obtain ⟨theirs, ly, e⟩ := bind_eq_ok.mp e
    by_cases hle : mine <= theirs
    · simp only [hle, ↓reduceIte, ok.injEq] at e
      subst e
      exact .notMore lx ly (by scalar_tac)
    · simp only [hle, ↓reduceIte] at e
      exact .more lx ly (by scalar_tac) e
  · intro w
    cases w with
    | @notMore mine theirs labelsX labelsY le =>
      have hle : mine <= theirs := by scalar_tac
      rw [labelsX, bind_ok, labelsY, bind_ok]
      simp only [hle, ↓reduceIte]
    | @more mine theirs _ labelsX labelsY gt below =>
      have hle : ¬ mine <= theirs := by scalar_tac
      rw [labelsX, bind_ok, labelsY, bind_ok]
      simp only [hle, ↓reduceIte]
      exact below

end DnsEffect.Responder.Names
