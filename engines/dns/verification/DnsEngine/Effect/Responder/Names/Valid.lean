import FictionetEngineDns

/-! # `responder::names::valid`, the one place proofs read it

`valid x` answers whether `x` is exactly one valid name: `zones::valid_name`
at `0`, and `zones::name_end` at `0` is the length of `x`. `Valid` states both
outcomes; `valid_effect` is the only proof that reads the function. -/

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


/-- What `valid x` answers. -/
inductive Valid (x : Slice Std.U8) : Bool → Prop
  /-- No valid name at `0`. -/
  | invalid (named : zones.valid_name x 0#usize = ok false) : Valid x false
  /-- A valid name at `0` that ends at `e`: valid when it fills `x`. -/
  | valid {e : Std.Usize} (named : zones.valid_name x 0#usize = ok true)
      (ends : zones.name_end x 0#usize = ok e) : Valid x (decide (e.val = x.length))

/-- The effect lemma of `responder::names::valid`. -/
theorem valid_effect (x : Slice Std.U8) (b : Bool) :
    responder.names.valid x = ok b ↔ Valid x b := by
  unfold responder.names.valid
  constructor
  · intro e
    obtain ⟨v, hv, e⟩ := bind_eq_ok.mp e
    cases v with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at e
      subst e; exact .invalid hv
    | true =>
      simp only [↓reduceIte] at e
      obtain ⟨en, hen, e⟩ := bind_eq_ok.mp e
      rw [ok.injEq] at e
      subst e
      have hd : decide (en = Slice.len x) = decide (en.val = x.length) := by
        simp only [decide_eq_decide]; constructor <;> intro h <;> scalar_tac
      rw [hd]
      exact .valid hv hen
  · intro w
    cases w with
    | invalid named => rw [named, bind_ok]; rfl
    | @valid e named ends =>
      rw [named, bind_ok]
      simp only [↓reduceIte]
      rw [ends, bind_ok, ok.injEq]
      simp only [decide_eq_decide]; constructor <;> intro h <;> scalar_tac

end DnsEffect.Responder.Names
