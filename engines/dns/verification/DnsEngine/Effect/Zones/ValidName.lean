import FictionetEngineDns

/-! # `zones::valid_name`, the one place proofs read it

`valid_name x a` walks the name at `a`: every label 1 to 63 octets, and at
the root octet the name so far (from `a`) shorter than 255 octets. It answers
false at a longer label or when the walk runs off the end of `x`.
`ValidName x a here b` is that walk from `here`; `valid_name_effect` is the
only proof that reads the loop. -/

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


private theorem sub_iff (a b r : Std.Usize) : a - b = ok r ↔ b.val ≤ a.val ∧ r.val = a.val - b.val := by
  constructor
  · intro e
    have h := UScalar.sub_equiv a b
    rw [e] at h
    simp at h
    omega
  · rintro ⟨hle, e⟩
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

/-- The walk of `valid_name` for the name at `a`, from `here`, to its answer. -/
inductive ValidName (x : Slice Std.U8) (a : Std.Usize) : Std.Usize → Bool → Prop
  /-- At or past the end of `x`: not a name. -/
  | past {here : Std.Usize} (out : x.length ≤ here.val) : ValidName x a here false
  /-- A root octet: valid when the name so far is shorter than 255 octets. -/
  | root {here : Std.Usize} (zero : x.val[here.val]? = some 0#u8) (from_a : a.val ≤ here.val) :
      ValidName x a here (decide (here.val - a.val < 255))
  /-- A label longer than 63 octets: not a name. -/
  | long {here : Std.Usize} {tag : Std.U8} (read : x.val[here.val]? = some tag)
      (over : 63 < tag.val) : ValidName x a here false
  /-- A label of 1 to 63 octets: the walk goes on after it. -/
  | label {here next : Std.Usize} {tag : Std.U8} {b : Bool} (read : x.val[here.val]? = some tag)
      (nonzero : tag ≠ 0#u8) (short : tag.val ≤ 63) (skip : next.val = here.val + tag.val + 1)
      (rest : ValidName x a next b) : ValidName x a here b

private theorem loop_iff (x : Slice Std.U8) (a : Std.Usize) :
    ∀ (n : Nat) (here : Std.Usize), x.length - here.val = n →
      ∀ b, zones.valid_name_loop x a here = ok b ↔ ValidName x a here b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro here hn b
  unfold zones.valid_name_loop
  by_cases hlt : here < Slice.len x
  · have hl : here.val < x.val.length := by scalar_tac
    have hidx : Slice.index_usize x here = ok (x.val[here.val]'hl) :=
      (index_iff x here _).mpr (List.getElem?_eq_getElem hl)
    have hread : x.val[here.val]? = some (x.val[here.val]'hl) := List.getElem?_eq_getElem hl
    simp only [hlt, ↓reduceIte, hidx, bind_ok]
    by_cases h0 : x.val[here.val]'hl = 0#u8
    · simp only [h0, ↓reduceIte]
      constructor
      · intro e
        obtain ⟨d, hd, e⟩ := bind_eq_ok.mp e
        obtain ⟨hle, hdv⟩ := (sub_iff _ _ _).mp hd
        rw [ok.injEq] at e
        subst e
        have hdec : decide (d < 255#usize) = decide (here.val - a.val < 255) := by
          simp only [decide_eq_decide]; constructor <;> intro h <;> scalar_tac
        rw [hdec]
        exact .root (by rw [hread, h0]) hle
      · intro w
        cases w with
        | past out => exact absurd out (by scalar_tac)
        | root _ from_a =>
          obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := here) (y := a) (by scalar_tac))
          rw [hd, bind_ok, ok.injEq]
          simp only [decide_eq_decide]; constructor <;> intro h <;> scalar_tac
        | long read over =>
          rw [hread, h0, Option.some.injEq] at read
          subst read; exact absurd over (by decide)
        | label read nonzero _ _ _ =>
          rw [hread, h0, Option.some.injEq] at read
          exact absurd read.symm nonzero
    · simp only [h0, ↓reduceIte]
      by_cases hbig : x.val[here.val]'hl > 63#u8
      · simp only [hbig, ↓reduceIte, ok.injEq]
        constructor
        · intro e; subst e; exact .long hread (by scalar_tac)
        · intro w
          cases w with
          | past out => exact absurd out (by scalar_tac)
          | root zero _ =>
            rw [hread, Option.some.injEq] at zero; exact absurd zero h0
          | long _ _ => rfl
          | label read _ short _ _ =>
            rw [hread, Option.some.injEq] at read
            subst read; exact absurd short (by scalar_tac)
      · simp only [hbig, ↓reduceIte, lift, bind_ok]
        have hcast : (UScalar.cast .Usize (x.val[here.val]'hl)).val = (x.val[here.val]'hl).val := by
          scalar_tac
        constructor
        · intro e
          obtain ⟨i2, hi2, e⟩ := bind_eq_ok.mp e
          obtain ⟨next, hnext, e⟩ := bind_eq_ok.mp e
          have hi2v := (add_iff _ _ _).mp hi2
          have hnv := (add_iff _ _ _).mp hnext
          have hstep : next.val = here.val + (x.val[here.val]'hl).val + 1 := by
            simp at hi2v; omega
          exact .label hread h0 (by scalar_tac) hstep
            ((ih (x.length - next.val) (by scalar_tac) next rfl b).mp e)
        · intro w
          cases w with
          | past out => exact absurd out (by scalar_tac)
          | root zero _ =>
            rw [hread, Option.some.injEq] at zero; exact absurd zero h0
          | long read over =>
            rw [hread, Option.some.injEq] at read
            subst read; exact absurd over (by scalar_tac)
          | @label _ next tag _ read _ _ skip rest =>
            rw [hread, Option.some.injEq] at read
            subst read
            obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec
              (x := UScalar.cast .Usize (x.val[here.val]'hl)) (y := 1#usize) (by scalar_tac))
            rw [bind_eq_ok]
            refine ⟨i2, hi2, ?_⟩
            rw [bind_eq_ok]
            refine ⟨next, (add_iff _ _ _).mpr (by simp at hi2v; omega), ?_⟩
            exact (ih (x.length - next.val) (by scalar_tac) next rfl b).mpr rest
  · simp only [hlt, ↓reduceIte, ok.injEq]
    have hout : x.length ≤ here.val := by scalar_tac
    constructor
    · intro e; subst e; exact .past hout
    · intro w
      cases w with
      | past _ => rfl
      | root zero _ =>
        have := (List.getElem?_eq_some_iff.mp zero).1; scalar_tac
      | long read _ =>
        have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
      | label read _ _ _ _ =>
        have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac

/-- The effect lemma of `zones::valid_name`: it answers `b` exactly when the
walk of the name at `a`, from `a`, does. -/
theorem valid_name_effect (x : Slice Std.U8) (a : Std.Usize) (b : Bool) :
    zones.valid_name x a = ok b ↔ ValidName x a a b :=
  loop_iff x a _ a rfl b

end DnsEffect.Zones
