import Driver

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_codec

namespace CodecInputProofs

section Count

variable (pc : U8 → Bool)

/-- How many leading bytes are in the class. -/
def cnt (l : List U8) : Nat := (l.takeWhile pc).length

theorem cnt_nil : cnt pc [] = 0 := by simp [cnt]

theorem cnt_cons (b : U8) (l : List U8) :
    cnt pc (b :: l) = if pc b = true then cnt pc l + 1 else 0 := by
  by_cases h : pc b = true <;> simp [cnt, List.takeWhile, h]

theorem cnt_le (l : List U8) : cnt pc l ≤ l.length := by
  induction l with
  | nil => simp [cnt_nil]
  | cons b l ih =>
    rw [cnt_cons, List.length_cons]
    split
    · omega
    · omega

/-- A window whose bytes are all in the class: the count goes on after it. -/
theorem cnt_window_all (m : Nat) (d : List U8) (h : cnt pc (d.take m) = m) :
    cnt pc d = m + cnt pc (d.drop m) := by
  induction d generalizing m with
  | nil =>
    simp only [List.take_nil, cnt_nil] at h
    subst h
    simp [cnt_nil]
  | cons b t ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.take_succ_cons, cnt_cons] at h
      by_cases hb : pc b = true
      · simp only [hb, ↓reduceIte, Nat.add_right_cancel_iff] at h
        simp only [cnt_cons, hb, ↓reduceIte, List.drop_succ_cons]
        rw [ih m h]
        omega
      · simp [hb] at h

/-- A window with a byte outside the class: the count ends inside it. -/
theorem cnt_window_stop (m : Nat) (d : List U8) (h : cnt pc (d.take m) < m) :
    cnt pc d = cnt pc (d.take m) := by
  induction d generalizing m with
  | nil => simp
  | cons b t ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp only [List.take_succ_cons, cnt_cons] at h ⊢
      by_cases hb : pc b = true
      · simp only [hb, ↓reduceIte, Nat.add_lt_add_iff_right] at h
        simp only [hb, ↓reduceIte]
        rw [ih m h]
      · simp [hb]

end Count

/-! ## The scan -/

section Scan

variable {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)

theorem in_class_eq (hC : ∀ b, CI.has b = ok (pc b)) (o : Option U8) :
    ascii.in_class CI o = ok (match o with | none => false | some b => pc b) := by
  cases o <;> simp [ascii.in_class, hC]

/-- A wrapping sum that does not wrap. -/
theorem usize_wadd_val (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.wrapping_add x y).val = x.val + y.val := by
  simp only [core.num.Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  rw [UScalar.size_def]
  have hmax : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [UScalar.max]
  have hpos := Nat.two_pow_pos UScalarTy.Usize.numBits
  rw [← UScalar.max_USize_eq] at h
  omega


theorem wide_loop_spec (hC : ∀ b, CI.has b = ok (pc b)) (window : Array U8 64#usize)
    (i : Usize) (hi : i.val ≤ 64) :
    ∃ j, ascii.wide_loop CI window i = ok j ∧
      j.val = i.val + cnt pc (window.val.drop i.val) := by
  generalize hk : 64 - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    have hlen : window.val.length = 64 := by simp
    have step :
        ascii.wide_loop CI window i =
          (match window.val[i.val]? with
          | none => ok i
          | some b => if pc b then ascii.wide_loop CI window
              (core.num.Usize.wrapping_add i 1#usize) else ok i) := by
      rw [ascii.wide_loop]
      simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, Array.to_slice, in_class_eq CI pc hC, Slice.from_val]
      cases window.val[i.val]? <;> simp
    by_cases hlt : i.val < 64
    · have hget : window.val[i.val]? = some window.val[i.val] := by simp [hlen, hlt]
      have hdrop : window.val.drop i.val = window.val[i.val] :: window.val.drop (i.val + 1) := by simp
      by_cases hb : pc window.val[i.val] = true
      · have hv : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          rw [usize_wadd_val i 1#usize (by scalar_tac)]
          simp
        obtain ⟨j, hj, hjv⟩ := ih (64 - (i.val + 1)) (by omega)
          (core.num.Usize.wrapping_add i 1#usize) (by omega) (by omega)
        refine ⟨j, by simpa [step, hget, hb] using hj, ?_⟩
        rw [hjv, hv, hdrop, cnt_cons]
        simp only [hb, ↓reduceIte]
        omega
      · refine ⟨i, by simp [step, hget, hb], ?_⟩
        rw [hdrop, cnt_cons]
        simp [hb]
    · have hget : window.val[i.val]? = none := by
        simp only [List.getElem?_eq_none_iff, hlen]
        omega
      refine ⟨i, by simp [step, hget], ?_⟩
      have : window.val.drop i.val = [] := by
        simp only [List.drop_eq_nil_iff, hlen]
        omega
      simp [this, cnt_nil]

end Scan

/-- A program that meets a specification returns a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

section Count

variable (pc : U8 → Bool)

/-- Past the bytes counted, the next byte is outside the class. -/
theorem cnt_drop_cnt (d : List U8) : cnt pc (d.drop (cnt pc d)) = 0 := by
  induction d with
  | nil => simp [cnt_nil]
  | cons b t ih =>
    by_cases hb : pc b = true
    · simp only [cnt_cons, hb, ↓reduceIte, List.drop_succ_cons]
      exact ih
    · simp [cnt_cons, hb]

end Count

section Leading

variable {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)

theorem wide_const : ascii.WIDE = 64#usize := by
  unfold ascii.WIDE
  rfl

/-- The ascii.wide step counts inside the 64 bytes from `frm`, when there are 64. -/
theorem wide_some (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize)
    (h : frm.val + 64 ≤ bytes.val.length) :
    ∃ c, ascii.wide CI bytes frm = ok (some c) ∧
      c.val = cnt pc ((bytes.val.drop frm.val).take 64) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have hadd := Usize.checked_add_bv_spec frm ascii.WIDE
  cases he : Usize.checked_add frm ascii.WIDE with
  | none =>
    rw [he] at hadd
    simp only [wide_const] at hadd
    scalar_tac
  | some e =>
    rw [he] at hadd
    simp only [wide_const] at hadd
    obtain ⟨_, hev, _⟩ := hadd
    have hev64 : e.val = frm.val + 64 := by simpa using hev
    have hrange : frm ≤ e ∧ e ≤ bytes.length := by
      constructor <;> scalar_tac
    let part : Slice U8 := Slice.from (bytes.val.slice frm.val e.val) (by
      have := bytes.val.slice_length_le frm.val e.val
      scalar_tac)
    have hpart : part.val = (bytes.val.drop frm.val).take 64 := by
      simp only [part, Slice.from_val, List.slice, hev64]
      congr 1
      omega
    have hplen : part.val.length = 64 := by
      rw [hpart, List.length_take, List.length_drop]
      omega
    let window : Array U8 64#usize := Array.repeat 64#usize 0#u8
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice window) part
        = ok part := by
      obtain ⟨v, hv, hveq⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 (Array.to_slice window) part
          (by simp [Array.to_slice, Slice.length, hplen, window]))
      rw [hv, hveq]
    have hwin : (Array.from_slice window part).val = part.val :=
      Array.from_slice_val window part (by simp [hplen])
    obtain ⟨c, hc, hcv⟩ := wide_loop_spec CI pc hC (Array.from_slice window part) 0#usize (by simp)
    refine ⟨c, ?_, ?_⟩
    · unfold ascii.wide
      simp only [lift, he, bind_ok, core.slice.Slice.get,
        core.slice.index.SliceIndexRangeUsizeSlice.get, hrange, and_self, ↓reduceIte,
        Array.to_slice_mut]
      change (do
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice window) part
        let i ← ascii.wide_loop CI (Array.from_slice window s1) 0#usize
        ok (some i)) = ok (some c)
      simp [hcopy, hc]
    · rw [hcv, hwin, hpart]
      simp

/-- With fewer than 64 bytes from `frm`, the ascii.wide step does nothing. -/
theorem wide_none (bytes : Slice U8) (frm : Usize) (h : bytes.val.length < frm.val + 64) :
    ascii.wide CI bytes frm = ok none := by
  have hadd := Usize.checked_add_bv_spec frm ascii.WIDE
  cases he : Usize.checked_add frm ascii.WIDE with
  | none => simp [ascii.wide, lift, he]
  | some e =>
    rw [he] at hadd
    simp only [wide_const] at hadd
    obtain ⟨_, hev, _⟩ := hadd
    have hev64 : e.val = frm.val + 64 := by simpa using hev
    have hrange : ¬ (frm.val ≤ e.val ∧ e.val ≤ bytes.val.length) := by
      omega
    simp [ascii.wide, lift, he, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
      hrange]

end Leading



section Loops

variable {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)

theorem l0_stop (bytes : Slice U8) (n : Usize) (found : Bool) :
    ascii.leading_loop0 CI bytes n false found = ok (n, found) := by
  rw [ascii.leading_loop0]
  rfl

theorem loop0_spec (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (n : Usize)
    (whole found : Bool) (hn : n.val ≤ bytes.val.length)
    (hinv : cnt pc bytes.val = n.val + cnt pc (bytes.val.drop n.val))
    (hw : whole = true → found = false)
    (hf : found = true → cnt pc (bytes.val.drop n.val) = 0) :
    ∃ n1 found1, ascii.leading_loop0 CI bytes n whole found = ok (n1, found1) ∧
      n1.val ≤ bytes.val.length ∧
      cnt pc bytes.val = n1.val + cnt pc (bytes.val.drop n1.val) ∧
      (found1 = true → cnt pc (bytes.val.drop n1.val) = 0) := by
  generalize hk : bytes.val.length - n.val = k
  induction k using Nat.strong_induction_on generalizing n whole found with
  | _ k ih =>
    cases whole with
    | false => exact ⟨n, found, l0_stop CI bytes n found, hn, hinv, hf⟩
    | true =>
      have hfound : found = false := hw rfl
      subst hfound
      have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
      by_cases h64 : n.val + 64 ≤ bytes.val.length
      · obtain ⟨c, hc, hcv⟩ := wide_some CI pc hC bytes n h64
        have hcle : c.val ≤ 64 := by
          rw [hcv]
          have := cnt_le pc ((bytes.val.drop n.val).take 64)
          rw [List.length_take] at this
          omega
        have hv : (core.num.Usize.wrapping_add n c).val = n.val + c.val :=
          usize_wadd_val n c (by omega)
        by_cases hc64 : c.val = 64
        · have hceq : c = ascii.WIDE := by
            rw [wide_const]
            scalar_tac
          have hall := cnt_window_all pc 64 (bytes.val.drop n.val) (by rw [← hcv, hc64])
          obtain ⟨n1, found1, hloop, h1, h2, h3⟩ :=
            ih (bytes.val.length - (n.val + 64)) (by omega)
              (core.num.Usize.wrapping_add n c) true false (by omega)
              (by rw [hv, hc64, hinv, hall, List.drop_drop]; omega)
              (fun _ => rfl) (fun h => by simp at h) (by omega)
          refine ⟨n1, found1, ?_, h1, h2, h3⟩
          rw [ascii.leading_loop0]
          simpa [hc, lift, hceq] using hloop
        · have hstop := cnt_window_stop pc 64 (bytes.val.drop n.val) (by rw [← hcv]; omega)
          have hne : ¬ c = ascii.WIDE := by
            intro h
            rw [h, wide_const] at hc64
            simp at hc64
          have hzero : cnt pc (bytes.val.drop (n.val + c.val)) = 0 := by
            rw [← List.drop_drop, hcv, ← hstop]
            exact cnt_drop_cnt pc _
          refine ⟨core.num.Usize.wrapping_add n c, true, ?_, by omega, ?_, ?_⟩
          · rw [ascii.leading_loop0]
            simpa [hc, lift, hne] using l0_stop CI bytes
              (core.num.Usize.wrapping_add n c) true
          · rw [hv, hzero, hinv, hstop, ← hcv]
            omega
          · intro _
            rw [hv]
            exact hzero
      · refine ⟨n, false, ?_, hn, hinv, fun h => by simp at h⟩
        rw [ascii.leading_loop0]
        simpa [wide_none CI bytes n (by omega)] using l0_stop CI bytes n false



theorem l1_stop (bytes : Slice U8) (n : Usize) :
    ascii.leading_loop1 CI bytes n false = ok n := by
  rw [ascii.leading_loop1]
  rfl

theorem l1_body (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (n : Usize) :
    ascii.leading_loop1 CI bytes n true =
      (match bytes.val[n.val]? with
      | none => ascii.leading_loop1 CI bytes n false
      | some b => if pc b = true then ascii.leading_loop1 CI bytes
          (core.num.Usize.wrapping_add n 1#usize) true
        else ascii.leading_loop1 CI bytes n false) := by
  rw [ascii.leading_loop1]
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, in_class_eq CI pc hC, ↓reduceIte]
  cases bytes.val[n.val]? with
  | none => simp
  | some b => by_cases hb : pc b = true <;> simp [hb]

theorem loop1_spec (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (n : Usize)
    (going : Bool) (hn : n.val ≤ bytes.val.length)
    (hinv : cnt pc bytes.val = n.val + cnt pc (bytes.val.drop n.val))
    (hg : going = false → cnt pc (bytes.val.drop n.val) = 0) :
    ∃ m, ascii.leading_loop1 CI bytes n going = ok m ∧ m.val = cnt pc bytes.val := by
  generalize hk : bytes.val.length - n.val = k
  induction k using Nat.strong_induction_on generalizing n going with
  | _ k ih =>
    cases going with
    | false => exact ⟨n, l1_stop CI bytes n, by rw [hinv, hg rfl]; omega⟩
    | true =>
      have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
      by_cases hlt : n.val < bytes.val.length
      · have hget : bytes.val[n.val]? = some bytes.val[n.val] := by simp [hlt]
        have hdrop : bytes.val.drop n.val = bytes.val[n.val] :: bytes.val.drop (n.val + 1) := by
          simp
        by_cases hb : pc bytes.val[n.val] = true
        · have hv : (core.num.Usize.wrapping_add n 1#usize).val = n.val + 1 := by
            rw [usize_wadd_val n 1#usize (by scalar_tac)]
            simp
          obtain ⟨m, hm, hmv⟩ := ih (bytes.val.length - (n.val + 1)) (by omega)
            (core.num.Usize.wrapping_add n 1#usize) true (by omega)
            (by rw [hv, hinv, hdrop, cnt_cons]; simp only [hb, ↓reduceIte]; omega)
            (fun h => by simp at h) (by omega)
          refine ⟨m, ?_, hmv⟩
          rw [l1_body CI pc hC]
          simpa [hget, hb] using hm
        · refine ⟨n, ?_, ?_⟩
          · rw [l1_body CI pc hC]
            simpa [hget, hb] using l1_stop CI bytes n
          · rw [hinv, hdrop, cnt_cons]
            simp [hb]
      · have hget : bytes.val[n.val]? = none := by
          simp only [List.getElem?_eq_none_iff]
          omega
        refine ⟨n, ?_, ?_⟩
        · rw [l1_body CI pc hC]
          simpa [hget] using l1_stop CI bytes n
        · have : bytes.val.drop n.val = [] := by
            simp only [List.drop_eq_nil_iff]
            omega
          rw [hinv, this, cnt_nil]
          omega


/-- `ascii.leading` gives the count of ascii.leading bytes in the class, for every slice. -/
theorem leading_spec (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) :
    ∃ n, ascii.leading CI bytes = ok n ∧ n.val = cnt pc bytes.val := by
  obtain ⟨n1, found1, h0, hn1, hinv1, hf1⟩ :=
    loop0_spec CI pc hC bytes 0#usize true false (by simp) (by simp) (fun _ => rfl)
      (fun h => by simp at h)
  obtain ⟨m, hm, hmv⟩ := loop1_spec CI pc hC bytes n1 (!found1) hn1 hinv1
    (fun h => hf1 (by simpa using h))
  refine ⟨m, ?_, hmv⟩
  unfold ascii.leading
  simp only [h0, bind_ok]
  simpa using hm


theorem short_loop_agrees (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8)
    (n : Usize) (going : Bool) (hn : n.val ≤ bytes.val.length) :
    ascii.leading_short_loop CI bytes n going = ascii.leading_loop1 CI bytes n going := by
  generalize hk : bytes.val.length - n.val = k
  induction k using Nat.strong_induction_on generalizing n going with
  | _ k ih =>
    cases going with
    | false => rw [ascii.leading_short_loop, l1_stop]; rfl
    | true =>
      rw [ascii.leading_short_loop, l1_body CI pc hC]
      simp only [↓reduceIte, core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, in_class_eq CI pc hC, bind_ok]
      cases hg : bytes.val[n.val]? with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ascii.leading_short_loop, l1_stop]
        rfl
      | some b =>
        by_cases hb : pc b = true
        · have hlt : n.val < bytes.val.length := by
            have : bytes.val[n.val]?.isSome := by simp [hg]
            simpa using this
          have hv : (core.num.Usize.wrapping_add n 1#usize).val = n.val + 1 := by
            rw [usize_wadd_val n 1#usize (by scalar_tac)]
            simp
          simp only [hb, ↓reduceIte, lift, bind_ok]
          exact ih (bytes.val.length - (n.val + 1)) (by omega)
            (core.num.Usize.wrapping_add n 1#usize) true (by omega) (by omega)
        · have hbf : pc b = false := by simpa using hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          rw [ascii.leading_short_loop, l1_stop]
          rfl

theorem leading_short_spec (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) :
    ∃ n, ascii.leading_short CI bytes = ok n ∧ n.val = cnt pc bytes.val := by
  rw [ascii.leading_short, short_loop_agrees CI pc hC bytes 0#usize true (by simp)]
  exact loop1_spec CI pc hC bytes 0#usize true (by simp) (by simp) (by simp)

end Loops

#print axioms leading_spec
#print axioms leading_short_spec

end CodecInputProofs
