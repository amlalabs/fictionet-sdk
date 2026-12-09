import DatagramsInterface.Effect.Four
import DatagramsInterface.Effect.Sixteen
import DatagramsInterface.Effect.Within
import Library

/-! # Reading values through `DatagramsEffect`

Derived value facts for `withinSlice`, `four`, and `sixteen`, proved once from
their effect lemmas so readers in UDP and TCP do not unfold the translated
functions or repeat the `sixteen` loop induction. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsInterface

/-- The byte list carried by `withinSlice p start end_`. -/
theorem withinSlice_val (p : Slice U8) (start end_ : Usize) :
    (DatagramsEffect.withinSlice p start end_).val =
      if start.val ≤ end_.val ∧ end_.val ≤ p.length then
        p.val.slice start.val end_.val
      else [] := by
  unfold DatagramsEffect.withinSlice
  split <;> simp only [Slice.from_val]

/-- `four p at_` runs in 1 step, returning `p[at_..at_+4]` when it fits and
four zero octets otherwise. -/
theorem four_run_val (p : Slice U8) (at_ : Usize) (hbound : at_.val + 4 ≤ Usize.max) :
    ∃ a, DatagramsEffect.FourRun p at_ a ∧
      a.val = if at_.val + 4 ≤ p.length then
        (p.val.drop at_.val).take 4
      else List.replicate 4 0#u8 := by
  have h4 : (4#usize : Usize).val = 4 := rfl
  obtain ⟨end_, hadd4, hend⟩ := Library.usize_add_ok at_ 4#usize (by rw [h4]; exact hbound)
  rw [h4] at hend
  have hlen : (Slice.len p).val = p.length := by simp [Slice.len, Slice.length]
  by_cases hle : at_.val + 4 ≤ p.length
  · have hfits : ¬ end_ > Slice.len p := by
      intro h
      have : end_.val > (Slice.len p).val := h
      omega
    have h1v : (1#usize : Usize).val = 1 := rfl
    have h2v : (2#usize : Usize).val = 2 := rfl
    have h3v : (3#usize : Usize).val = 3 := rfl
    obtain ⟨i1, ha1, hi1⟩ := Library.usize_add_ok at_ 1#usize (by rw [h1v]; omega)
    obtain ⟨i2, ha2, hi2⟩ := Library.usize_add_ok at_ 2#usize (by rw [h2v]; omega)
    obtain ⟨i3, ha3, hi3⟩ := Library.usize_add_ok at_ 3#usize (by rw [h3v]; omega)
    rw [h1v] at hi1
    rw [h2v] at hi2
    rw [h3v] at hi3
    obtain ⟨b0, hb0, hv0⟩ := Library.ok_of_spec (Slice.index_usize_spec p at_ (by omega))
    obtain ⟨b1, hb1, hv1⟩ := Library.ok_of_spec (Slice.index_usize_spec p i1 (by omega))
    obtain ⟨b2, hb2, hv2⟩ := Library.ok_of_spec (Slice.index_usize_spec p i2 (by omega))
    obtain ⟨b3, hb3, hv3⟩ := Library.ok_of_spec (Slice.index_usize_spec p i3 (by omega))
    refine ⟨Std.Array.make 4#usize [b0, b1, b2, b3] (by simp),
      .read hadd4 hfits { at0 := hb0, at1 := .mk ha1 hb1, at2 := .mk ha2 hb2, at3 := .mk ha3 hb3 },
      ?_⟩
    simp only [hle, ↓reduceIte, Std.Array.make_val]
    apply List.ext_getElem
    · simp only [List.length_cons, List.length_nil, List.length_take, List.length_drop]
      have : p.val.length = p.length := rfl
      omega
    · intro k hk1 _
      simp only [List.length_cons, List.length_nil] at hk1
      simp only [List.getElem_take, List.getElem_drop]
      by_cases h0 : k = 0
      · subst h0
        simp only [List.getElem_cons_zero]
        rw [hv0]
        simp only [Nat.add_zero]
      · by_cases h1 : k = 1
        · subst h1
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hv1]
          simp only [hi1]
        · by_cases h2 : k = 2
          · subst h2
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            rw [hv2]
            simp only [hi2]
          · have h3 : k = 3 := by omega
            subst h3
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            rw [hv3]
            simp only [hi3]
  · have hover : end_ > Slice.len p := by
      show end_.val > (Slice.len p).val
      omega
    refine ⟨Std.Array.repeat 4#usize 0#u8, .short hadd4 hover, ?_⟩
    simp only [hle, ↓reduceIte, Std.Array.repeat_val, h4]

/-- `four p at_` returns `p[at_..at_+4]` when it fits and four zeros otherwise. -/
theorem four_total (p : Slice U8) (at_ : Usize) (hbound : at_.val + 4 ≤ Usize.max) :
    ∃ a, four p at_ = ok a ∧
      a.val = if at_.val + 4 ≤ p.length then
        (p.val.drop at_.val).take 4
      else List.replicate 4 0#u8 := by
  obtain ⟨a, hrun, hval⟩ := four_run_val p at_ hbound
  exact ⟨a, DatagramsEffect.four_of_run hrun, hval⟩

/-- A run of `sixteen p at_` returns `p[at_..at_+16]`
when it fits and sixteen zero octets otherwise. -/
theorem sixteen_run_val (p : Slice U8) (at_ : Usize) (hbound : at_.val + 16 ≤ Usize.max) :
    ∃ a, DatagramsEffect.SixteenRun p at_ a ∧
      a.val = if at_.val + 16 ≤ p.length then
        (p.val.drop at_.val).take 16
      else List.replicate 16 0#u8 := by
  have h16 : (16#usize : Usize).val = 16 := rfl
  obtain ⟨end_, hadd16, hend⟩ := Library.usize_add_ok at_ 16#usize (by rw [h16]; exact hbound)
  rw [h16] at hend
  have hlen : (Slice.len p).val = p.length := by simp [Slice.len, Slice.length]
  by_cases hle : at_.val + 16 ≤ p.length
  · have hfits : ¬ end_ > Slice.len p := by
      intro h
      have : end_.val > (Slice.len p).val := h
      omega
    let Inv (i : Usize) (out : Std.Array U8 16#usize) : Prop :=
      ∀ j (hj : j < i.val) (hj16 : j < 16),
        out.val[j]'(by have hp := out.property; rw [h16] at hp; omega) =
        p.val[at_.val + j]'(by show at_.val + j < p.length; omega)
    let Post (res : Std.Array U8 16#usize) : Prop :=
      ∀ j (hj : j < 16),
        res.val[j]'(by have hp := res.property; rw [h16] at hp; omega) =
        p.val[at_.val + j]'(by show at_.val + j < p.length; omega)
    obtain ⟨res, hloop, hget⟩ :=
      Loop.LoopFold.exists_of_invariant (n := 16#usize)
        (Step := DatagramsEffect.SixteenStep p at_) Inv Post
        (i := 0#usize) (s := Std.Array.repeat 16#usize 0#u8)
        (fun _ hj _ => by rw [show (0#usize : Usize).val = 0 from rfl] at hj; omega)
        (fun i i1 out hlt hinc hinv => by
          have hi1v : i1.val = i.val + 1 := by
            obtain ⟨i2, hi2, hv⟩ := Loop.loopIndex_next i 16#usize hlt
            rw [hinc] at hi2
            cases Library.ok_inj hi2
            exact hv
          rw [h16] at hlt
          obtain ⟨off, hoff, hoffv⟩ := Library.usize_add_ok at_ i (by omega)
          obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec p off (by omega))
          obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec
            (Std.Array.update_spec out i b
              (by show i.val < out.val.length; have hp := out.property; rw [h16] at hp; omega))
          have hinv' : Inv i1 a1 := fun j hj hj16 => by
            simp only [ha1v, Std.Array.set_val_eq]
            by_cases hji : j = i.val
            · subst hji
              simp only [List.getElem_set_self]
              rw [hbv]
              simp only [hoffv]
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact hinv j (by omega) hj16
          exact ⟨a1, .copy hoff hb ha1, hinv'⟩)
        (fun i out hge hinv => by
          rw [h16] at hge
          exact fun j hj => hinv j (by omega) hj)
    have hrun : DatagramsEffect.SixteenRun p at_ res :=
      DatagramsEffect.sixteen_to_run (DatagramsEffect.sixteen_of_run (.read hadd16 hfits hloop))
    refine ⟨res, hrun, ?_⟩
    simp only [hle, ↓reduceIte]
    apply List.ext_getElem
    · have hp := res.property
      rw [h16] at hp
      simp only [List.length_take, List.length_drop, hp]
      have : p.val.length = p.length := rfl
      omega
    · intro j hj1 _
      have hp := res.property
      rw [h16] at hp
      have hj16 : j < 16 := by omega
      rw [hget j hj16, List.getElem_take, List.getElem_drop]
  · have hover : end_ > Slice.len p := by
      show end_.val > (Slice.len p).val
      omega
    have hrun : DatagramsEffect.SixteenRun p at_ (Std.Array.repeat 16#usize 0#u8) :=
      DatagramsEffect.sixteen_to_run (DatagramsEffect.sixteen_of_run (.short hadd16 hover))
    refine ⟨Std.Array.repeat 16#usize 0#u8, hrun, ?_⟩
    simp only [hle, ↓reduceIte, Std.Array.repeat_val, h16]

/-- `sixteen p at_` returns `p[at_..at_+16]` when it fits and sixteen zeros otherwise. -/
theorem sixteen_total (p : Slice U8) (at_ : Usize) (hbound : at_.val + 16 ≤ Usize.max) :
    ∃ a, sixteen p at_ = ok a ∧
      a.val = if at_.val + 16 ≤ p.length then
        (p.val.drop at_.val).take 16
      else List.replicate 16 0#u8 := by
  obtain ⟨a, hrun, hval⟩ := sixteen_run_val p at_ hbound
  exact ⟨a, DatagramsEffect.sixteen_of_run hrun, hval⟩

end DatagramsInterface
