import FictionetEngineDns

/-! # `zones::labels`, the one place proofs read it

`labels x a` counts the labels of the name at `a` before its root octet,
stopping at the end of `x`. `Labels x here count r` is that walk from `here`
with `count` labels counted so far; `labels_effect` is the only proof that
reads the loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Zones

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


/-- The walk of `labels` from `here`, `count` labels counted, to its answer. -/
inductive Labels (x : Slice Std.U8) : Std.Usize → Std.Usize → Std.Usize → Prop
  /-- At or past the end of `x`: the walk answers the count. -/
  | past {here count : Std.Usize} (out : x.length ≤ here.val) : Labels x here count count
  /-- A root octet: the walk answers the count. -/
  | root {here count : Std.Usize} (zero : x.val[here.val]? = some 0#u8) :
      Labels x here count count
  /-- A label of `tag` octets: one more label, and the walk goes on after it. -/
  | label {here next count count' r : Std.Usize} {tag : Std.U8}
      (read : x.val[here.val]? = some tag) (nonzero : tag ≠ 0#u8)
      (skip : next.val = here.val + tag.val + 1) (counted : count'.val = count.val + 1)
      (rest : Labels x next count' r) : Labels x here count r

private theorem loop_iff (x : Slice Std.U8) :
    ∀ (n : Nat) (here : Std.Usize), x.length - here.val = n →
      ∀ count r, zones.labels_loop x here count = ok r ↔ Labels x here count r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro here hn count r
  unfold zones.labels_loop
  by_cases hlt : here < Slice.len x
  · have hl : here.val < x.val.length := by scalar_tac
    have hidx : Slice.index_usize x here = ok (x.val[here.val]'hl) :=
      (index_iff x here _).mpr (List.getElem?_eq_getElem hl)
    simp only [hlt, ↓reduceIte, hidx, bind_ok]
    by_cases h0 : x.val[here.val]'hl = 0#u8
    · simp only [h0, ↓reduceIte, ok.injEq]
      constructor
      · intro e
        subst e
        exact .root (by rw [List.getElem?_eq_getElem hl, h0])
      · intro w
        cases w with
        | past out => exact absurd out (by scalar_tac)
        | root _ => rfl
        | label read nonzero _ _ _ =>
          rw [List.getElem?_eq_getElem hl, h0, Option.some.injEq] at read
          exact absurd read.symm nonzero
    · simp only [h0, ↓reduceIte, lift, bind_ok]
      have hcast : (UScalar.cast .Usize (x.val[here.val]'hl)).val = (x.val[here.val]'hl).val := by
        scalar_tac
      constructor
      · intro e
        obtain ⟨i2, hi2, e⟩ := bind_eq_ok.mp e
        obtain ⟨next, hnext, e⟩ := bind_eq_ok.mp e
        obtain ⟨count', hcount, e⟩ := bind_eq_ok.mp e
        have hi2v := (add_iff _ _ _).mp hi2
        have hnv := (add_iff _ _ _).mp hnext
        have hcv := (add_iff _ _ _).mp hcount
        have hstep : next.val = here.val + (x.val[here.val]'hl).val + 1 := by
          simp at hi2v; omega
        exact .label (List.getElem?_eq_getElem hl) h0 hstep (by simpa using hcv)
          ((ih (x.length - next.val) (by scalar_tac) next rfl count' r).mp e)
      · intro w
        cases w with
        | past out => exact absurd out (by scalar_tac)
        | root zero =>
          rw [List.getElem?_eq_getElem hl, Option.some.injEq] at zero
          exact absurd zero h0
        | @label _ next _ count' _ tag read _ skip counted rest =>
          rw [List.getElem?_eq_getElem hl, Option.some.injEq] at read
          subst read
          obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec
            (x := UScalar.cast .Usize (x.val[here.val]'hl)) (y := 1#usize) (by scalar_tac))
          rw [bind_eq_ok]
          refine ⟨i2, hi2, ?_⟩
          rw [bind_eq_ok]
          refine ⟨next, (add_iff _ _ _).mpr (by simp at hi2v; omega), ?_⟩
          rw [bind_eq_ok]
          refine ⟨count', (add_iff _ _ _).mpr (by simpa using counted), ?_⟩
          exact (ih (x.length - next.val) (by scalar_tac) next rfl count' r).mpr rest
  · simp only [hlt, ↓reduceIte, ok.injEq]
    have hout : x.length ≤ here.val := by scalar_tac
    constructor
    · intro e; subst e; exact .past hout
    · intro w
      cases w with
      | past _ => rfl
      | root zero =>
        have := (List.getElem?_eq_some_iff.mp zero).1; scalar_tac
      | label read _ _ _ _ =>
        have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac

/-- The effect lemma of `zones::labels`: it answers `r` exactly when the walk
from `a`, no label counted yet, does. -/
theorem labels_effect (x : Slice Std.U8) (a r : Std.Usize) :
    zones.labels x a = ok r ↔ Labels x a 0#usize r :=
  loop_iff x _ a rfl 0#usize r

end DnsEffect.Zones
