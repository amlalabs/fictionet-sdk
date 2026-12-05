import FictionetEngineDns

/-! # `responder::names::copy`, the one place proofs read it

`copy x from len out to` copies the octets `x[from..from + len]` to
`out[to..]` when both ranges fit, answering true, and otherwise leaves `out`
as it was and answers false. `Copy` states both outcomes, the copy as the
closed form `copied`; `copy_effect` is the only proof that reads the function
and its loop. -/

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

/-- `out` with the `n` octets of `x` from `fr` written at `dst`. -/
def copied (x out : List Std.U8) (fr dst n : Nat) : List Std.U8 :=
  out.take dst ++ (x.drop fr).take n ++ out.drop (dst + n)

theorem copied_length (x out : List Std.U8) (fr dst n : Nat) (hx : fr + n ≤ x.length)
    (ho : dst + n ≤ out.length) : (copied x out fr dst n).length = out.length := by
  simp only [copied, List.length_append, List.length_take, List.length_drop]
  omega

theorem copied_getElem (x out : List Std.U8) (fr dst n : Nat) (hx : fr + n ≤ x.length)
    (ho : dst + n ≤ out.length) (j : Nat) (hj : j < (copied x out fr dst n).length) :
    (copied x out fr dst n)[j] =
      if h : dst ≤ j ∧ j < dst + n then x[fr + (j - dst)]'(by omega)
      else out[j]'(by rw [copied_length _ _ _ _ _ hx ho] at hj; exact hj) := by
  have hlA : min dst out.length = dst := by omega
  have hlB : min n (x.length - fr) = n := by omega
  simp only [copied, List.getElem_append, List.length_append, List.length_take, List.length_drop,
    hlA, hlB, List.getElem_take, List.getElem_drop]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

private theorem copied_zero (x out : List Std.U8) (fr dst : Nat) :
    copied x out fr dst 0 = out := by
  simp [copied]

private theorem copied_set (x out : List Std.U8) (fr dst i : Nat) (hx : fr + i < x.length)
    (ho : dst + i < out.length) :
    (copied x out fr dst i).set (dst + i) (x[fr + i]'hx) = copied x out fr dst (i + 1) := by
  have hl1 := copied_length x out fr dst i (by omega) (by omega)
  have hl2 := copied_length x out fr dst (i + 1) (by omega) (by omega)
  apply List.ext_getElem
  · rw [List.length_set, hl1, hl2]
  · intro j h1 h2
    rw [List.getElem_set, copied_getElem _ _ _ _ _ (by omega) (by omega) j h2]
    by_cases hj : dst + i = j
    · simp only [hj, ↓reduceIte]
      have hc : dst ≤ j ∧ j < dst + (i + 1) := ⟨by omega, by omega⟩
      simp only [hc, and_self, ↓reduceDIte]
      congr 1; omega
    · simp only [hj, ↓reduceIte]
      rw [copied_getElem _ _ _ _ _ (by omega) (by omega) j (by rw [hl1]; omega)]
      by_cases hc : dst ≤ j ∧ j < dst + i
      · have hc' : dst ≤ j ∧ j < dst + (i + 1) := ⟨hc.1, by omega⟩
        simp only [hc, hc', and_self, ↓reduceDIte]
      · have hc' : ¬ (dst ≤ j ∧ j < dst + (i + 1)) := by omega
        simp only [hc, hc', ↓reduceDIte]

/-- What `copy x fr len out dst` answers and writes. -/
inductive Copy (x : Slice Std.U8) (fr len : Std.Usize) (out : Slice Std.U8) (dst : Std.Usize) :
    Bool → Slice Std.U8 → Prop
  /-- One of the ranges does not fit: `out` as it was. -/
  | refused (misfit : ¬ (fr.val + len.val ≤ x.length ∧ dst.val + len.val ≤ out.length)) :
      Copy x fr len out dst false out
  /-- Both fit: `out` with the octets copied. -/
  | copied {out' : Slice Std.U8} (fitsX : fr.val + len.val ≤ x.length)
      (fitsOut : dst.val + len.val ≤ out.length)
      (written : out'.val = copied x.val out.val fr.val dst.val len.val) :
      Copy x fr len out dst true out'

private theorem loop_spec (x : Slice Std.U8) (fr len dst : Std.Usize) (out0 : Slice Std.U8)
    (hx : fr.val + len.val ≤ x.length) (ho : dst.val + len.val ≤ out0.length) :
    ∀ (k : Nat) (i : Std.Usize) (out : Slice Std.U8), len.val - i.val = k → i.val ≤ len.val →
      out.val = copied x.val out0.val fr.val dst.val i.val →
      ∃ out', responder.names.copy_loop x fr len out dst i = ok out' ∧
        out'.val = copied x.val out0.val fr.val dst.val len.val := by
  have hxl : x.val.length = x.length := rfl
  have hol : out0.val.length = out0.length := rfl
  intro k
  induction k with
  | zero =>
    intro i out hk hi hout
    have hil : i.val = len.val := by omega
    have hlt : ¬ i < len := by scalar_tac
    refine ⟨out, ?_, by rw [hout, hil]⟩
    unfold responder.names.copy_loop
    simp [hlt]
  | succ k ih =>
    intro i out hk hi hout
    have hlt : i < len := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := fr) (y := i) (by scalar_tac))
    have hxi : i1.val < x.val.length := by omega
    have hidx : Slice.index_usize x i1 = ok (x.val[fr.val + i.val]'(by omega)) :=
      (index_iff x i1 _).mpr (by rw [hi1v]; exact List.getElem?_eq_getElem _)
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := dst) (y := i) (by scalar_tac))
    have hlen : out.val.length = out0.val.length := by
      rw [hout]; exact copied_length _ _ _ _ _ (by omega) (by omega)
    obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec out i3 (x.val[fr.val + i.val]'(by omega))
      (by change i3.val < out.val.length; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp at hi4v
    have hsv' : s.val = copied x.val out0.val fr.val dst.val i4.val := by
      rw [hsv, Slice.set_val_eq, hout, hi3v, hi4v]
      exact copied_set x.val out0.val fr.val dst.val i.val (by omega) (by omega)
    obtain ⟨out', hl, hv⟩ := ih i4 s (by omega) (by omega) hsv'
    refine ⟨out', ?_, hv⟩
    unfold responder.names.copy_loop
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, hi3, hs, hi4]
    exact hl

/-- The effect lemma of `responder::names::copy`. -/
theorem copy_effect (x : Slice Std.U8) (fr len : Std.Usize) (out : Slice Std.U8) (dst : Std.Usize)
    (b : Bool) (out' : Slice Std.U8) :
    responder.names.copy x fr len out dst = ok (b, out') ↔ Copy x fr len out dst b out' := by
  have refuse : ∀ (h : ¬ (fr.val + len.val ≤ x.length ∧ dst.val + len.val ≤ out.length)),
      ok (false, out) = ok (b, out') ↔ Copy x fr len out dst b out' := by
    intro h
    simp only [ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .refused h
    · intro w
      cases w with
      | refused _ => exact ⟨rfl, rfl⟩
      | copied fitsX fitsOut _ => exact absurd ⟨fitsX, fitsOut⟩ h
  unfold responder.names.copy
  by_cases h1 : fr > Slice.len x
  · simp only [h1, ↓reduceIte]
    exact refuse (by scalar_tac)
  simp only [h1, ↓reduceIte]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len x) (y := fr) (by scalar_tac))
  simp only [hi2, bind_ok]
  by_cases h2 : len > i2
  · simp only [h2, ↓reduceIte]
    exact refuse (by scalar_tac)
  simp only [h2, ↓reduceIte]
  by_cases h3 : dst > Slice.len out
  · simp only [h3, ↓reduceIte]
    exact refuse (by scalar_tac)
  simp only [h3, ↓reduceIte]
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len out) (y := dst) (by scalar_tac))
  simp only [hi5, bind_ok]
  by_cases h4 : len > i5
  · simp only [h4, ↓reduceIte]
    exact refuse (by scalar_tac)
  simp only [h4, ↓reduceIte]
  have fitsX : fr.val + len.val ≤ x.length := by scalar_tac
  have fitsOut : dst.val + len.val ≤ out.length := by scalar_tac
  obtain ⟨r, hr, hrv⟩ := loop_spec x fr len dst out fitsX fitsOut _ 0#usize out rfl (by simp)
    (by rw [show (0#usize : Std.Usize).val = 0 from rfl, copied_zero])
  rw [hr, bind_ok]
  simp only [ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩; exact .copied fitsX fitsOut hrv
  · intro w
    cases w with
    | refused misfit => exact absurd ⟨fitsX, fitsOut⟩ misfit
    | copied _ _ written => exact ⟨rfl, (Slice.eq_iff _ _).mpr (hrv.trans written.symm)⟩

end DnsEffect.Responder.Names
