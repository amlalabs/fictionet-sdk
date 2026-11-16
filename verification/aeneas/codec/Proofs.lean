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

/-- HTTP token characters from RFC 9110. -/
def tokenByte (b : U8) : Bool :=
  decide ((48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨
    (97 ≤ b.val ∧ b.val ≤ 122) ∨
    b ∈ ([33#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 42#u8, 43#u8,
      45#u8, 46#u8, 94#u8, 95#u8, 96#u8, 124#u8, 126#u8] : List U8))

theorem token_has_spec
    (ascii_alphanumeric : ∀ b : U8, core.num.U8.is_ascii_alphanumeric b =
      ok (decide ((48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨
        (97 ≤ b.val ∧ b.val ≤ 122)))) (b : U8) :
    ascii.Token.Insts.Fictionet_codecAsciiClass.has b = ok (tokenByte b) := by
  simp only [ascii.Token.Insts.Fictionet_codecAsciiClass.has, ascii.is_tchar,
    ascii_alphanumeric, bind_ok]
  split
  · simp_all [tokenByte]
    omega
  · split <;> simp_all [tokenByte] <;>
      simp_all only [UScalar.val, UScalar.ofNatCore,
        BitVec.toNat_ofNat, UScalarTy.numBits] <;> norm_num at *

theorem token_scan_spec
    (ascii_alphanumeric : ∀ b : U8, core.num.U8.is_ascii_alphanumeric b =
      ok (decide ((48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨
        (97 ≤ b.val ∧ b.val ≤ 122)))) (bytes : Slice U8) :
    ∃ n, ascii.leading ascii.Token.Insts.Fictionet_codecAsciiClass bytes = ok n ∧
      ascii.leading_short ascii.Token.Insts.Fictionet_codecAsciiClass bytes = ok n ∧
      n.val = cnt tokenByte bytes.val := by
  have hc := token_has_spec ascii_alphanumeric
  obtain ⟨n, hn, hv⟩ := leading_spec ascii.Token.Insts.Fictionet_codecAsciiClass tokenByte hc bytes
  obtain ⟨m, hm, hmv⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass tokenByte hc bytes
  have : m = n := by scalar_tac
  exact ⟨n, hn, this ▸ hm, hv⟩

#print axioms token_scan_spec

theorem usize_sat_add_val (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min Usize.max (a.val + b.val) := by
  change (min (UScalar.max .Usize) (a.val + b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.mod_eq_of_lt]
  · rw [UScalar.max_USize_eq]
  · have := Nat.min_le_left (UScalar.max .Usize) (a.val + b.val)
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    simp only [UScalar.max] at *
    omega

theorem usize_sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

theorem tail_byte_total (s : layout.Tail) (b : U8) :
    ∃ t, layout.Tail.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
  simp only [layout.Tail.Insts.Fictionet_codecParseBytewise.byte,
    layout.Tail.Insts.Fictionet_codecParseBytewise.full, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · simp only [lift, bind_ok]
    split <;> exact ⟨_, rfl⟩

theorem until_byte_total {D : U8} (s : parse.Until D) (b : U8) :
    ∃ t, parse.Until.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
  simp only [parse.Until.Insts.Fictionet_codecParseBytewise.byte,
    parse.Until.Insts.Fictionet_codecParseBytewise.full, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · simp only [lift, bind_ok]
      split <;> exact ⟨_, rfl⟩

theorem usize_add_one (n : Usize) (h : n.val + 1 ≤ Usize.max) :
    ∃ m, Usize.checked_add n 1#usize = some m ∧ m.val = n.val + 1 := by
  have hs := Usize.checked_add_bv_spec n 1#usize
  cases he : Usize.checked_add n 1#usize with
  | none => rw [he] at hs; scalar_tac
  | some m =>
    rw [he] at hs
    exact ⟨m, rfl, by simpa using hs.2.1⟩

theorem tail_feed (s : layout.Tail) (l : List U8) (hg : s.given = false)
    (hb : s.len.val + l.length ≤ Usize.max) :
    ∃ t, feed (·.given) (byteMeaning layout.Tail.Insts.Fictionet_codecParseBytewise) s l =
      (t, []) ∧ t.given = false ∧ t.out = s.out ∧ t.len.val = s.len.val + l.length := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, hg, rfl, by simp⟩
  | cons b l ih =>
    obtain ⟨n, hn, hnv⟩ := usize_add_one s.len (by simp only [List.length_cons] at hb; omega)
    let s2 : layout.Tail := { s with len := n }
    have hstep : byteMeaning layout.Tail.Insts.Fictionet_codecParseBytewise s b = s2 := by
      apply byteMeaning_of_eq
      simp [layout.Tail.Insts.Fictionet_codecParseBytewise.byte,
        layout.Tail.Insts.Fictionet_codecParseBytewise.full, hg, hn, lift, s2]
    obtain ⟨t, ht, htg, hto, htv⟩ := ih s2 hg (by
      simp only [s2, hnv, List.length_cons] at hb ⊢
      omega)
    refine ⟨t, by simpa only [feed, hg, Bool.false_eq_true, ↓reduceIte, hstep] using ht,
      htg, hto, ?_⟩
    simp only [s2, hnv] at htv
    simp only [List.length_cons]
    omega

theorem tail_run_eq_byte (s : layout.Tail) (r : Slice U8) (hg : s.given = false) :
    ∃ n t, layout.Tail.Insts.Fictionet_codecParseBytewise.run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (·.given) (byteMeaning layout.Tail.Insts.Fictionet_codecParseBytewise)
        s (r.val.take n.val) = (t, []) := by
  let n := core.cmp.impls.OrdUsize.min (Slice.len r)
    (core.num.Usize.saturating_sub core.num.Usize.MAX s.len)
  have hnv : n.val = min r.val.length (Usize.max - s.len.val) := by
    simp [n, usize_sat_sub_val, Slice.len]
  have hn : n.val ≤ r.val.length := by omega
  obtain ⟨t, ht, htg, hto, htv⟩ := tail_feed s (r.val.take n.val) hg (by
    rw [List.length_take, Nat.min_eq_left hn]
    scalar_tac)
  have he : t = { s with len := core.num.Usize.saturating_add s.len n } := by
    have hlen : t.len = core.num.Usize.saturating_add s.len n := by
      rw [List.length_take, Nat.min_eq_left hn] at htv
      have hs := usize_sat_add_val s.len n
      scalar_tac
    cases s
    cases t
    simp_all
  refine ⟨n, t, ?_, hn, ht⟩
  rw [he]
  simp [layout.Tail.Insts.Fictionet_codecParseBytewise.run,
    layout.Tail.Insts.Fictionet_codecParseBytewise.full, hg, lift, n]

theorem tail_lawful :
    Lawful layout.Tail.Insts.Fictionet_codecParseBytewise (·.given)
      (byteMeaning layout.Tail.Insts.Fictionet_codecParseBytewise) where
  full_eq _ := rfl
  byte_eq := byteMeaning_spec _ tail_byte_total
  run_eq := tail_run_eq_byte

#print axioms tail_run_eq_byte


theorem cnt_take_mem (pc : U8 → Bool) (l : List U8) (n : Nat) (hn : n ≤ cnt pc l) :
    ∀ b ∈ l.take n, pc b = true := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [cnt_cons] at hn
      by_cases ha : pc a = true
      · simp only [ha, ↓reduceIte] at hn
        intro b hb
        simp only [List.take_succ_cons, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ha
        · exact ih n (by omega) b hb
      · simp [ha] at hn

theorem until_feed {D : U8} (s : parse.Until D) (l : List U8) (hg : s.given = false)
    (hall : ∀ b ∈ l, b ≠ D)
    (hb : s.len.val + l.length ≤ Usize.max) :
    ∃ t, feed (·.given) (byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D)) s l =
      (t, []) ∧ t.given = false ∧ t.out = s.out ∧ t.len.val = s.len.val + l.length := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, hg, rfl, by simp⟩
  | cons b l ih =>
    obtain ⟨n, hn, hnv⟩ := usize_add_one s.len (by simp only [List.length_cons] at hb; omega)
    let s2 : parse.Until D := { s with len := n }
    have hstep : byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D) s b = s2 := by
      apply byteMeaning_of_eq
      simp [parse.Until.Insts.Fictionet_codecParseBytewise.byte,
        parse.Until.Insts.Fictionet_codecParseBytewise.full, hg, hn, lift, s2, hall b (by simp)]
    obtain ⟨t, ht, htg, hto, htv⟩ := ih s2 hg (fun b hb => hall b (by simp [hb])) (by
      simp only [s2, hnv, List.length_cons] at hb ⊢
      omega)
    refine ⟨t, by simpa only [feed, hg, Bool.false_eq_true, ↓reduceIte, hstep] using ht,
      htg, hto, ?_⟩
    simp only [s2, hnv] at htv
    simp only [List.length_cons]
    omega


theorem until_run_eq_byte {D : U8} (s : parse.Until D) (r : Slice U8)
    (hg : s.given = false) :
    ∃ n t, parse.Until.Insts.Fictionet_codecParseBytewise.run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (·.given) (byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D))
        s (r.val.take n.val) = (t, []) := by
  let pc := fun b : U8 => b != D
  obtain ⟨scan, hscan, hscanv⟩ := leading_spec
    (parse.Before.Insts.Fictionet_codecAsciiClass D) pc (fun _ => rfl) r
  let n := core.cmp.impls.OrdUsize.min scan
    (core.num.Usize.saturating_sub core.num.Usize.MAX s.len)
  have hnv : n.val = min (cnt pc r.val) (Usize.max - s.len.val) := by
    simp [n, usize_sat_sub_val, hscanv]
  have hcnt := cnt_le pc r.val
  have hn : n.val ≤ r.val.length := by omega
  have hall : ∀ b ∈ r.val.take n.val, b ≠ D := by
    intro b hb
    have hh := cnt_take_mem pc r.val n.val (by omega) b hb
    simpa [pc] using hh
  obtain ⟨t, ht, htg, hto, htv⟩ := until_feed s (r.val.take n.val) hg hall (by
    rw [List.length_take, Nat.min_eq_left hn]
    scalar_tac)
  have he : t = { s with len := core.num.Usize.saturating_add s.len n } := by
    have hlen : t.len = core.num.Usize.saturating_add s.len n := by
      rw [List.length_take, Nat.min_eq_left hn] at htv
      have hs := usize_sat_add_val s.len n
      scalar_tac
    cases s
    cases t
    simp_all
  refine ⟨n, t, ?_, hn, ht⟩
  rw [he]
  simp [parse.Until.Insts.Fictionet_codecParseBytewise.run,
    parse.Until.Insts.Fictionet_codecParseBytewise.full, hg, hscan, lift, n]

theorem until_lawful (D : U8) :
    Lawful (parse.Until.Insts.Fictionet_codecParseBytewise D) (·.given)
      (byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D)) where
  full_eq _ := rfl
  byte_eq := byteMeaning_spec _ until_byte_total
  run_eq := until_run_eq_byte

#print axioms until_run_eq_byte


theorem ber_length_run_eq_byte (s : ber.Length) (r : Slice U8) :
    ∃ n t, ber.Length.Insts.Fictionet_codecParseBytewise.run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (fullMeaning ber.Length.Insts.Fictionet_codecParseBytewise)
        (byteMeaning ber.Length.Insts.Fictionet_codecParseBytewise) s (r.val.take n.val) = (t, []) :=
  default_run_eq_byte _ _ s r

theorem ber_base128_run_eq_byte (s : ber.Base128) (r : Slice U8) :
    ∃ n t, ber.Base128.Insts.Fictionet_codecParseBytewise.run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (fullMeaning ber.Base128.Insts.Fictionet_codecParseBytewise)
        (byteMeaning ber.Base128.Insts.Fictionet_codecParseBytewise) s (r.val.take n.val) = (t, []) :=
  default_run_eq_byte _ _ s r

theorem leb128_run_eq_byte (s : leb128.Leb128) (r : Slice U8) :
    ∃ n t, leb128.Leb128.Insts.Fictionet_codecParseBytewise.run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (fullMeaning leb128.Leb128.Insts.Fictionet_codecParseBytewise)
        (byteMeaning leb128.Leb128.Insts.Fictionet_codecParseBytewise) s (r.val.take n.val) = (t, []) :=
  default_run_eq_byte _ _ s r

theorem array_run_eq_byte (N : Usize) (s : parse.ReadArray N) (r : Slice U8) :
    ∃ n t, (parse.ReadArray.Insts.Fictionet_codecParseBytewise N).run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (fullMeaning (parse.ReadArray.Insts.Fictionet_codecParseBytewise N))
        (byteMeaning (parse.ReadArray.Insts.Fictionet_codecParseBytewise N))
        s (r.val.take n.val) = (t, []) :=
  default_run_eq_byte _ _ s r

theorem uint_run_eq_byte {E T Err : Type} (N : Usize) (endian : parse.Endian E)
    (convert : core.convert.TryFrom T U64 Err) (s : parse.Uint E T N) (r : Slice U8) :
    ∃ n t, (parse.Uint.Insts.Fictionet_codecParseBytewise N endian convert).run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (fullMeaning (parse.Uint.Insts.Fictionet_codecParseBytewise N endian convert))
        (byteMeaning (parse.Uint.Insts.Fictionet_codecParseBytewise N endian convert))
        s (r.val.take n.val) = (t, []) :=
  default_run_eq_byte _ _ s r

theorem array_byte_total (N : Usize) (s : parse.ReadArray N) (b : U8) :
    ∃ t, parse.ReadArray.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
  by_cases hs : s.given = true <;> by_cases hh : s.have >= N
  all_goals simp [parse.ReadArray.Insts.Fictionet_codecParseBytewise.byte,
    parse.ReadArray.Insts.Fictionet_codecParseBytewise.full, hs, hh,
    lift, Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem array_lawful (N : Usize) :
    Lawful (parse.ReadArray.Insts.Fictionet_codecParseBytewise N)
      (fullMeaning (parse.ReadArray.Insts.Fictionet_codecParseBytewise N))
      (byteMeaning (parse.ReadArray.Insts.Fictionet_codecParseBytewise N)) := by
  apply lawful_default
  · apply fullMeaning_spec
    intro s
    simp only [parse.ReadArray.Insts.Fictionet_codecParseBytewise.full]
    split <;> exact ⟨_, rfl⟩
  · exact array_byte_total N
  · rfl

#print axioms ber_length_run_eq_byte
#print axioms ber_base128_run_eq_byte
#print axioms leb128_run_eq_byte
#print axioms array_run_eq_byte
#print axioms uint_run_eq_byte

section BerLength

variable (and_then_total : ∀ (o : Option Usize) (b : U8), ∃ v,
  core.option.Option.and_then
    ber.Length.advance_byte.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize o b = ok v)

include and_then_total

theorem ber_length_advance_total (s : ber.Length) (b : U8) :
    ∃ v, ber.Length.advance_byte s b = ok v := by
  unfold ber.Length.advance_byte
  repeat' first
    | exact ⟨_, rfl⟩
    | apply bind_total _ _ (and_then_total _ _); intro o
    | simp only [lift, bind_ok, bind_tc_eq, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | split

theorem ber_length_byte_total (s : ber.Length) (b : U8) :
    ∃ t, ber.Length.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
  simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
    ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨⟨r, t⟩, hr⟩ := ber_length_advance_total and_then_total s b
    simp only [hr, bind_ok]
    cases r with
    | Err _ => exact ⟨_, rfl⟩
    | Ok o => cases o <;> exact ⟨_, rfl⟩

theorem ber_length_lawful :
    Lawful ber.Length.Insts.Fictionet_codecParseBytewise (·.given)
      (byteMeaning ber.Length.Insts.Fictionet_codecParseBytewise) :=
  lawful_default _ _ (fun _ => rfl) (ber_length_byte_total and_then_total) rfl

end BerLength

section Sequence

variable {A B OA EA OB EB : Type} (PA : parse.Parse A OA EA) (BA : parse.Bytewise A)
  (PB : parse.Parse B OB EB) (BB : parse.Bytewise B)
  (fullA : A → Bool) (byteA : A → U8 → A) (fullB : B → Bool) (byteB : B → U8 → B)
  (lawA : Lawful BA fullA byteA) (lawB : Lawful BB fullB byteB)

include lawA lawB

theorem seq_full_total (s : parse.Seq A B) :
    ∃ b, parse.Seq.Insts.Fictionet_codecParseBytewise.full PA BA PB BB s = ok b := by
  unfold parse.Seq.Insts.Fictionet_codecParseBytewise.full
  repeat' first
    | exact ⟨_, rfl⟩
    | simp only [lawA.full_eq, lawB.full_eq]
    | split

theorem seq_byte_total (s : parse.Seq A B) (b : U8) :
    ∃ t, parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB s b = ok t := by
  obtain ⟨f, hf⟩ := seq_full_total PA BA PB BB fullA byteA fullB byteB lawA lawB s
  simp only [parse.Seq.Insts.Fictionet_codecParseBytewise.byte, hf, bind_ok]
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp [lawA.byte_eq, lawB.byte_eq]
  · exact ⟨_, rfl⟩

theorem seq_lawful :
    Lawful (parse.Seq.Insts.Fictionet_codecParseBytewise PA BA PB BB)
      (fullMeaning (parse.Seq.Insts.Fictionet_codecParseBytewise PA BA PB BB))
      (byteMeaning (parse.Seq.Insts.Fictionet_codecParseBytewise PA BA PB BB)) :=
  lawful_default _ _
    (fullMeaning_spec _ (seq_full_total PA BA PB BB fullA byteA fullB byteB lawA lawB))
    (seq_byte_total PA BA PB BB fullA byteA fullB byteB lawA lawB) rfl

omit lawA lawB in
theorem seq_run_eq_byte (s : parse.Seq A B) (r : Slice U8) :
    ∃ n t, (parse.Seq.Insts.Fictionet_codecParseBytewise PA BA PB BB).run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (fullMeaning (parse.Seq.Insts.Fictionet_codecParseBytewise PA BA PB BB))
        (byteMeaning (parse.Seq.Insts.Fictionet_codecParseBytewise PA BA PB BB))
        s (r.val.take n.val) = (t, []) :=
  default_run_eq_byte _ _ s r

end Sequence

section Repetition

variable {P O E : Type} (PP : parse.Parse P O E) (BP : parse.Bytewise P)
  (fullP : P → Bool) (byteP : P → U8 → P) (lawP : Lawful BP fullP byteP)

include lawP

theorem repeat_full_total (s : parse.Repeat P) :
    ∃ b, parse.Repeat.Insts.Fictionet_codecParseBytewise.full PP BP s = ok b := by
  unfold parse.Repeat.Insts.Fictionet_codecParseBytewise.full
  repeat' first
    | exact ⟨_, rfl⟩
    | simp only [lawP.full_eq]
    | split

theorem repeat_byte_total (s : parse.Repeat P) (b : U8) :
    ∃ t, parse.Repeat.Insts.Fictionet_codecParseBytewise.byte PP BP s b = ok t := by
  obtain ⟨f, hf⟩ := repeat_full_total PP BP fullP byteP lawP s
  simp only [parse.Repeat.Insts.Fictionet_codecParseBytewise.byte, hf, bind_ok]
  cases f
  · simp [lawP.byte_eq]
  · exact ⟨_, rfl⟩

theorem repeat_lawful :
    Lawful (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP)
      (fullMeaning (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP))
      (byteMeaning (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP)) :=
  lawful_default _ _
    (fullMeaning_spec _ (repeat_full_total PP BP fullP byteP lawP))
    (repeat_byte_total PP BP fullP byteP lawP) rfl

omit lawP in
theorem repeat_run_eq_byte (s : parse.Repeat P) (r : Slice U8) :
    ∃ n t, (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP).run s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧
      feed (fullMeaning (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP))
        (byteMeaning (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP))
        s (r.val.take n.val) = (t, []) :=
  default_run_eq_byte _ _ s r

end Repetition

#print axioms seq_run_eq_byte
#print axioms repeat_run_eq_byte


section BerBase128

variable (and_then_total : ∀ (o : Option U128) (b : U8), ∃ v,
    core.option.Option.and_then
      ber.Base128.advance_byte.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128 o b = ok v)
  (filter_total : ∀ (o : Option U128) (most : U128), ∃ v,
    core.option.Option.filter
      ber.Base128.advance_byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U128Bool o most = ok v)

include and_then_total filter_total

theorem ber_base128_advance_total (s : ber.Base128) (b : U8) :
    ∃ v, ber.Base128.advance_byte s b = ok v := by
  unfold ber.Base128.advance_byte
  repeat' first
    | exact ⟨_, rfl⟩
    | apply bind_total _ _ (and_then_total _ _); intro o
    | apply bind_total _ _ (filter_total _ _); intro o
    | simp only [lift, bind_ok, bind_tc_eq, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | split

theorem ber_base128_byte_total (s : ber.Base128) (b : U8) :
    ∃ t, ber.Base128.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
  simp only [ber.Base128.Insts.Fictionet_codecParseBytewise.byte,
    ber.Base128.Insts.Fictionet_codecParseBytewise.full, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨⟨r, t⟩, hr⟩ := ber_base128_advance_total and_then_total filter_total s b
    simp only [hr, bind_ok]
    cases r with
    | Err _ => exact ⟨_, rfl⟩
    | Ok o => cases o <;> exact ⟨_, rfl⟩

theorem ber_base128_lawful :
    Lawful ber.Base128.Insts.Fictionet_codecParseBytewise (·.given)
      (byteMeaning ber.Base128.Insts.Fictionet_codecParseBytewise) :=
  lawful_default _ _ (fun _ => rfl)
    (ber_base128_byte_total and_then_total filter_total) rfl

end BerBase128

section Leb128

variable (saturating_mul_total : ∀ a b : U32, ∃ v, core.num.U32.saturating_mul a b = ok v)
  (checked_shl_total : ∀ (a : U64) (b : U32), ∃ v, core.num.U64.checked_shl a b = ok v)

include saturating_mul_total checked_shl_total

theorem leb128_advance_total (s : leb128.Leb128) (b : U8) :
    ∃ v, leb128.Leb128.advance_byte s b = ok v := by
  unfold leb128.Leb128.advance_byte
  repeat' first
    | exact ⟨_, rfl⟩
    | apply bind_total _ _ (saturating_mul_total _ _); intro o
    | apply bind_total _ _ (checked_shl_total _ _); intro o
    | simp only [lift, bind_ok, bind_tc_eq, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | split

theorem leb128_byte_total (s : leb128.Leb128) (b : U8) :
    ∃ t, leb128.Leb128.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
  simp only [leb128.Leb128.Insts.Fictionet_codecParseBytewise.byte,
    leb128.Leb128.Insts.Fictionet_codecParseBytewise.full, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨⟨r, t⟩, hr⟩ := leb128_advance_total saturating_mul_total checked_shl_total s b
    simp only [hr, bind_ok]
    cases r with
    | Err _ => exact ⟨_, rfl⟩
    | Ok o => cases o <;> exact ⟨_, rfl⟩

theorem leb128_lawful :
    Lawful leb128.Leb128.Insts.Fictionet_codecParseBytewise (·.given)
      (byteMeaning leb128.Leb128.Insts.Fictionet_codecParseBytewise) :=
  lawful_default _ _ (fun _ => rfl)
    (leb128_byte_total saturating_mul_total checked_shl_total) rfl

end Leb128

section Unsigned

variable {E T Err : Type} (N : Usize) (endian : parse.Endian E)
  (convert : core.convert.TryFrom T U64 Err)
  (push_total : ∀ (s : U64) (count : U32) (b : U8), ∃ v, endian.push s count b = ok v)
  (convert_total : ∀ s, ∃ v, convert.try_from s = ok v)

include push_total convert_total

theorem uint_byte_total (s : parse.Uint E T N) (b : U8) :
    ∃ t, parse.Uint.Insts.Fictionet_codecParseBytewise.byte endian convert s b = ok t := by
  unfold parse.Uint.Insts.Fictionet_codecParseBytewise.byte
  repeat' first
    | exact ⟨_, rfl⟩
    | apply bind_total _ _ (push_total _ _ _); intro v
    | apply bind_total _ _ (convert_total _); intro v
    | simp only [lift, bind_ok, bind_tc_eq,
        parse.Uint.Insts.Fictionet_codecParseBytewise.full,
        core.result.Result.map, core.result.Result.map_err,
        P.Insts.CoreOpsFunctionFnOnceTupleTFed.call_once,
        parse.Fed.Last.constructor,
        parse.BytewiseUint.byte.closure.Insts.CoreOpsFunctionFnOnceTupleClause1_ErrorUintError.call_once]
    | split

theorem uint_lawful :
    Lawful (parse.Uint.Insts.Fictionet_codecParseBytewise N endian convert)
      (fullMeaning (parse.Uint.Insts.Fictionet_codecParseBytewise N endian convert))
      (byteMeaning (parse.Uint.Insts.Fictionet_codecParseBytewise N endian convert)) := by
  apply lawful_default
  · apply fullMeaning_spec
    intro s
    change ∃ b, parse.Uint.Insts.Fictionet_codecParseBytewise.full endian convert s = ok b
    unfold parse.Uint.Insts.Fictionet_codecParseBytewise.full
    repeat' first | exact ⟨_, rfl⟩ | split
  · exact uint_byte_total N endian convert push_total convert_total
  · rfl

end Unsigned


section Counted

variable {P V R W LE CE : Type} (L : layout.Layout P V error.Flaw R W LE)
  (into : core.convert.Into V U64) (convert : core.convert.TryFrom V U64 CE)

local notation "BC" => layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise L into convert
local notation "countedFull" => layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.full L into convert
local notation "countedByte" => layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.byte L into convert
local notation "countedSettle" => layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.settle L into convert
local notation "CountedState" => layout.Counted P V error.Flaw R W LE

variable (option_zero : ∀ o : Option Usize,
  core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize o (some 0#usize) =
    ok (decide (o = some 0#usize)))

include option_zero

theorem counted_full_payload (s : CountedState) (left : Usize)
    (hg : s.given = false) (hl : s.left = some left) (hp : left.val > 0) :
    countedFull s = ok false := by
  have hz : left ≠ 0#usize := by scalar_tac
  simp [layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.full,
    hg, hl, option_zero, hz, core.option.Option.is_none]

theorem counted_settle_positive (s : CountedState) (left : Usize)
    (hg : s.given = false) (hl : s.left = some left) (hp : left.val > 0) :
    countedSettle s = ok s := by
  have hz : left ≠ 0#usize := by scalar_tac
  cases s
  simp_all [layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.settle,
    core.option.Option.is_none]

theorem counted_settle_payload_total (s : CountedState) (left : Usize)
    (hl : s.left = some left) :
    ∃ t, countedSettle s = ok t := by
  unfold layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.settle
  repeat' first
    | exact ⟨_, rfl⟩
    | contradiction
    | simp_all only [core.option.Option.is_none, Option.isNone, lift, bind_ok, uncurry]
    | split


theorem counted_feed_payload (s : CountedState) (left n : Usize) (l : List U8)
    (hg : s.given = false) (hl : s.left = some left) (hp : left.val > 0)
    (hn : n.val = l.length) (hbound : n.val ≤ left.val) :
    ∃ t, feed (fullMeaning BC) (byteMeaning BC) s l = (t, []) ∧
      countedSettle { s with left := some (core.num.Usize.saturating_sub left n) } = ok t := by
  induction l generalizing s left n with
  | nil =>
    have he : core.num.Usize.saturating_sub left n = left := by
      have := usize_sat_sub_val left n
      scalar_tac
    have hs : { s with left := some left } = s := by rw [← hl]
    refine ⟨s, rfl, ?_⟩
    rw [he, hs]
    exact counted_settle_positive L into convert option_zero s left hg hl hp
  | cons b rest ih =>
    let left1 := core.num.Usize.saturating_sub left 1#usize
    let n1 := core.num.Usize.saturating_sub n 1#usize
    let s2 : CountedState := { s with left := some left1 }
    have hleft1 : left1.val = left.val - 1 := by simp [left1, usize_sat_sub_val]
    have hn1 : n1.val = rest.length := by
      simp [n1, usize_sat_sub_val, hn]
    have hs2 : s2.given = false := hg
    have hb : countedByte s b = countedSettle s2 := by
      simp [layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.byte,
        counted_full_payload L into convert option_zero s left hg hl hp, hl, lift, s2, left1]
    have hfull : fullMeaning BC s = false :=
      fullMeaning_of_eq BC s false
        (counted_full_payload L into convert option_zero s left hg hl hp)
    cases rest with
    | nil =>
      have he : core.num.Usize.saturating_sub left n = left1 := by
        have := usize_sat_sub_val left n
        simp only [List.length_cons, List.length_nil] at hn
        scalar_tac
      obtain ⟨t, ht⟩ := counted_settle_payload_total L into convert option_zero s2 left1 rfl
      have hstep := byteMeaning_of_eq BC s t b (hb.trans ht)
      refine ⟨t, by simp [feed, hfull, hstep], ?_⟩
      simpa only [he] using ht
    | cons c rest =>
      have hp1 : left1.val > 0 := by
        simp only [List.length_cons] at hn
        omega
      have hset := counted_settle_positive L into convert option_zero s2 left1 hs2 rfl hp1
      have hstep := byteMeaning_of_eq BC s s2 b (hb.trans hset)
      obtain ⟨t, ht, hsettle⟩ := ih s2 left1 n1 hs2 rfl hp1 hn1 (by
        simp only [List.length_cons] at hn hn1
        omega)
      have he : core.num.Usize.saturating_sub left1 n1 =
          core.num.Usize.saturating_sub left n := by
        have := usize_sat_sub_val left1 n1
        have := usize_sat_sub_val left n
        scalar_tac
      refine ⟨t, by simpa only [feed, hfull, Bool.false_eq_true, ↓reduceIte, hstep] using ht, ?_⟩
      simpa only [he] using hsettle


variable (fullP : R → Bool) (byteP : R → U8 → R)
  (lawP : Lawful L.parseBytewiseInst fullP byteP)
  (next_total : ∀ s, ∃ v,
    L.parseParseInst.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next s = ok v)
  (empty_total : ∃ v, L.EMPTY = ok v)
  (size_total : ∀ s, ∃ v, L.size s = ok v)
  (into_total : ∀ s, ∃ v, into.into s = ok v)
  (usize_convert_total : ∀ s, ∃ v,
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from s = ok v)
  (error_into_total : ∀ e, ∃ v, L.coreconvertIntoInst.into e = ok v)

include lawP next_total empty_total size_total into_total usize_convert_total error_into_total

omit lawP in
theorem counted_settle_total (s : CountedState) :
    ∃ t, countedSettle s = ok t := by
  unfold layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.settle
  repeat' first
    | exact ⟨_, rfl⟩
    | apply bind_total _ _ (next_total _); rintro ⟨o, r⟩
    | apply bind_total _ _ empty_total; intro v
    | apply bind_total _ _ (size_total _); intro v
    | apply bind_total _ _ (into_total _); intro v
    | apply bind_total _ _ (usize_convert_total _); intro v
    | apply bind_total _ _ (error_into_total _); intro v
    | simp only [option_zero, lift, bind_ok, Std.bind_assoc, uncurry]
    | split

omit next_total empty_total size_total into_total usize_convert_total error_into_total in
theorem counted_full_total (s : CountedState) :
    ∃ b, countedFull s = ok b := by
  unfold layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.full
  repeat' first
    | exact ⟨_, rfl⟩
    | simp only [option_zero, lawP.full_eq, bind_ok]
    | split

theorem counted_byte_total (s : CountedState) (b : U8) :
    ∃ t, countedByte s b = ok t := by
  unfold layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.byte
  obtain ⟨f, hf⟩ := counted_full_total L into convert option_zero fullP byteP lawP s
  simp only [hf, bind_ok]
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hl : s.left with
    | none =>
      simp only [lawP.byte_eq, bind_ok]
      exact counted_settle_total L into convert option_zero
        next_total empty_total size_total into_total usize_convert_total error_into_total _
    | some left =>
      simp only [lift, bind_ok]
      exact counted_settle_total L into convert option_zero
        next_total empty_total size_total into_total usize_convert_total error_into_total _
  · exact ⟨_, rfl⟩


omit next_total empty_total size_total into_total usize_convert_total error_into_total in
theorem counted_run_eq_byte (s : CountedState) (r : Slice U8) :
    ∃ n t, (BC).run s r = ok (n, t) ∧ n.val ≤ r.val.length ∧
      feed (fullMeaning BC) (byteMeaning BC) s (r.val.take n.val) = (t, []) := by
  obtain ⟨f, hf⟩ := counted_full_total L into convert option_zero fullP byteP lawP s
  have hfull : (BC).full s = ok f := hf
  change ∃ n t, layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.run
    L into convert s r = ok (n, t) ∧ _ ∧ _
  rw [layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.run]
  simp only [hf, bind_ok]
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hl : s.left with
    | none => exact ⟨0#usize, s, rfl, by simp, by simp [feed]⟩
    | some left =>
      have hg : s.given = false := by
        by_cases hg : s.given = true
        · simp [layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.full, hg] at hf
        · simpa using hg
      have hp : left.val > 0 := by
        have hn : left ≠ 0#usize := by
          intro hz
          simp [layout.CountedAPClause0_ValueFlawClause0_ParserClause0_EmitterClause0_Clause2_Error.Insts.Fictionet_codecParseBytewise.full,
            hg, hl, hz, option_zero] at hf
        scalar_tac
      let n := core.cmp.impls.OrdUsize.min (Slice.len r) left
      have hnv : n.val = min r.val.length left.val := by simp [n, Slice.len]
      have hn : n.val ≤ r.val.length := by omega
      obtain ⟨t, hfeed, ht⟩ := counted_feed_payload L into convert option_zero s left n
        (r.val.take n.val) hg hl hp (by simp [List.length_take, Nat.min_eq_left hn]) (by omega)
      refine ⟨n, t, ?_, hn, hfeed⟩
      simpa only [n, lift, bind_ok] using congrArg
        (fun result => Std.bind result (fun t => ok (n, t))) ht
  · exact ⟨0#usize, s, rfl, by simp, by simp [feed]⟩

theorem counted_lawful :
    Lawful BC (fullMeaning BC) (byteMeaning BC) where
  full_eq := fullMeaning_spec BC (counted_full_total L into convert option_zero
    fullP byteP lawP)
  byte_eq := byteMeaning_spec BC (counted_byte_total L into convert option_zero
    fullP byteP lawP next_total empty_total size_total into_total usize_convert_total error_into_total)
  run_eq s r _ := counted_run_eq_byte L into convert option_zero fullP byteP lawP s r

#print axioms counted_run_eq_byte

end Counted

section Listed

variable {T V E R W LE : Type} (L : layout.Layout T V E R W LE)
  (fullP : R → Bool) (byteP : R → U8 → R) (lawP : Lawful L.parseBytewiseInst fullP byteP)

local notation "BL" => layout.Listed.Insts.Fictionet_codecParseBytewise L
local notation "ListedState" => layout.Listed T V E R W LE

include lawP

theorem listed_full_eq (s : ListedState) :
    layout.Listed.Insts.Fictionet_codecParseBytewise.full L s =
      ok (s.given || (s.count.any (fun n => decide (s.done >= n)) || fullP s.part)) := by
  unfold layout.Listed.Insts.Fictionet_codecParseBytewise.full
  cases hg : s.given <;> cases hc : s.count <;>
    simp [core.option.Option.is_some_and, lawP.full_eq,
      layout.BytewiseListed.full.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once]
  split <;> simp_all

omit lawP in
theorem listed_loop_stop (s : ListedState) (result : core.result.Result Unit E) :
    layout.Listed.settle_loop L s false result = ok (result, s) := by
  rw [layout.Listed.settle_loop]
  rfl

omit lawP in
theorem listed_loop_error (s : ListedState) (e : E) :
    layout.Listed.settle_loop L s true (core.result.Result.Err e) =
      ok (core.result.Result.Err e, s) := by
  rw [layout.Listed.settle_loop]
  simp [core.result.Result.is_ok]

variable (next_quiet : ∀ s, fullP s = false →
  L.parseParseInst.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next s = ok (none, s))

include next_quiet

omit lawP in
theorem listed_settle_open (s : ListedState)
    (hc : s.count.any (fun n => decide (s.done >= n)) = false)
    (hf : fullP s.part = false) :
    layout.Listed.settle L s = ok (core.result.Result.Ok (), s) := by
  cases s with
  | mk part count done used inside given out =>
    simp only at hc hf
    rw [layout.Listed.settle, layout.Listed.settle_loop]
    cases count with
    | none =>
      simp [core.result.Result.is_ok, core.option.Option.is_some_and,
        next_quiet part hf, listed_loop_stop]
    | some n =>
      have hlt : ¬ done >= n := by simpa using hc
      simp [core.result.Result.is_ok, core.option.Option.is_some_and,
        layout.Listed.settle.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
        next_quiet part hf, listed_loop_stop, hlt]


variable (next_total : ∀ s, ∃ v,
    L.parseParseInst.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next s = ok v)
  (reset_total : ∀ s, ∃ v, L.parseParseInst.reset s = ok v)
  (from_total : ∀ e, ∃ v, L.coreconvertFromSelf_ErrorFlawInst.from e = ok v)
  (error_into_total : ∀ e, ∃ v, L.coreconvertIntoInst.into e = ok v)

include next_total reset_total from_total error_into_total
omit lawP next_quiet

omit reset_total in
theorem listed_settle_zero_total (s : ListedState) (hz : s.inside = 0#usize) :
    ∃ v, layout.Listed.settle_loop L s true (core.result.Result.Ok ()) = ok v := by
  rw [layout.Listed.settle_loop]
  repeat' first
    | exact ⟨_, rfl⟩
    | apply bind_total _ _ (next_total _); rintro ⟨o, r⟩
    | apply bind_total _ _ (from_total _); intro e
    | apply bind_total _ _ (error_into_total _); intro e
    | simp only [hz, core.result.Result.is_ok, core.option.Option.is_some_and,
        layout.Listed.settle.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
        core.convert.IntoFrom.into, lift, bind_ok,
        listed_loop_stop, listed_loop_error, layout.Listed.finish, layout.List.new, uncurry]
    | split

theorem listed_settle_total (s : ListedState) :
    ∃ v, layout.Listed.settle L s = ok v := by
  rw [layout.Listed.settle, layout.Listed.settle_loop]
  repeat' first
    | exact ⟨_, rfl⟩
    | apply bind_total _ _ (next_total _); rintro ⟨o, r⟩
    | apply bind_total _ _ (from_total _); intro e
    | apply bind_total _ _ (error_into_total _); intro e
    | apply bind_total _ _ (reset_total _); intro r
    | apply listed_settle_zero_total L next_total from_total error_into_total _ rfl
    | simp only [core.result.Result.is_ok, core.option.Option.is_some_and,
        layout.Listed.settle.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
        core.convert.IntoFrom.into, lift, bind_ok,
        listed_loop_stop, listed_loop_error, layout.Listed.finish, layout.List.new, uncurry]
    | split


include lawP next_quiet
omit next_total reset_total from_total error_into_total

theorem listed_feed_open (s : ListedState) (l : List U8) (part : R) (n : Usize)
    (hg : s.given = false)
    (hc : s.count.any (fun limit => decide (s.done >= limit)) = false)
    (hfeed : feed fullP byteP s.part l = (part, [])) (hf : fullP part = false)
    (hn : n.val = l.length) (hu : s.used.val + n.val ≤ Usize.max)
    (hi : s.inside.val + n.val ≤ Usize.max) :
    feed (fullMeaning BL) (byteMeaning BL) s l =
      ({ s with
          part := part
          used := core.num.Usize.saturating_add s.used n
          inside := core.num.Usize.saturating_add s.inside n }, []) := by
  induction l generalizing s part n with
  | nil =>
    have hp : s.part = part := (Prod.mk.inj hfeed).1
    have he (x : Usize) : core.num.Usize.saturating_add x n = x := by
      have := usize_sat_add_val x n
      scalar_tac
    simp only [feed, he]
    rw [← hp]
  | cons b rest ih =>
    have hfp := feed_open fullP byteP s.part part (b :: rest) hfeed hf
    have hparent : layout.Listed.Insts.Fictionet_codecParseBytewise.full L s = ok false := by
      simpa only [hg, hc, hfp, Bool.false_or, Bool.or_false] using
        listed_full_eq L fullP byteP lawP s
    have hmeaning := fullMeaning_of_eq BL s false hparent
    have htail : feed fullP byteP (byteP s.part b) rest = (part, []) := by
      simpa [feed, hfp] using hfeed
    have hfp1 := feed_open fullP byteP (byteP s.part b) part rest htail hf
    obtain ⟨used, hused, husedv⟩ := usize_add_one s.used (by
      simp only [List.length_cons] at hn
      omega)
    obtain ⟨inside, hins, hinsv⟩ := usize_add_one s.inside (by
      simp only [List.length_cons] at hn
      omega)
    let s2 : ListedState := { s with part := byteP s.part b, used, inside }
    have hsettle := listed_settle_open L fullP next_quiet s2 hc hfp1
    have hbyte : (BL).byte s b = ok s2 := by
      change layout.Listed.Insts.Fictionet_codecParseBytewise.byte L s b = ok s2
      rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte, hparent]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lawP.byte_eq, hused, hins, lift]
      dsimp only [s2] at hsettle
      simp only [hsettle, bind_ok, uncurry]
      rfl
    have hb := byteMeaning_of_eq BL s s2 b hbyte
    let n1 := core.num.Usize.saturating_sub n 1#usize
    have hn1 : n1.val = rest.length := by simp [n1, usize_sat_sub_val, hn]
    have huf : core.num.Usize.saturating_add used n1 =
        core.num.Usize.saturating_add s.used n := by
      have := usize_sat_add_val used n1
      have := usize_sat_add_val s.used n
      simp only [List.length_cons] at hn
      scalar_tac
    have hif : core.num.Usize.saturating_add inside n1 =
        core.num.Usize.saturating_add s.inside n := by
      have := usize_sat_add_val inside n1
      have := usize_sat_add_val s.inside n
      simp only [List.length_cons] at hn
      scalar_tac
    have ht := ih s2 part n1 hg hc htail hf hn1
      (by simp only [s2, husedv]; simp only [List.length_cons] at hn; omega)
      (by simp only [s2, hinsv]; simp only [List.length_cons] at hn; omega)
    simpa only [feed, hmeaning, Bool.false_eq_true, ↓reduceIte, hb, s2, huf, hif] using ht


include next_total reset_total from_total error_into_total
omit next_quiet

theorem listed_byte_total (s : ListedState) (b : U8) :
    ∃ t, layout.Listed.Insts.Fictionet_codecParseBytewise.byte L s b = ok t := by
  rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte,
    listed_full_eq L fullP byteP lawP s]
  repeat' first
    | exact ⟨_, rfl⟩
    | apply bind_total _ _ (listed_settle_total L next_total reset_total from_total error_into_total _)
      rintro ⟨result, state⟩
    | apply bind_total _ _ (from_total _); intro e
    | simp only [lawP.byte_eq, core.convert.IntoFrom.into, lift, bind_ok, uncurry]
    | split

include next_quiet

theorem listed_run_eq_byte (s : ListedState) (r : Slice U8) :
    ∃ n t, (BL).run s r = ok (n, t) ∧ n.val ≤ r.val.length ∧
      feed (fullMeaning BL) (byteMeaning BL) s (r.val.take n.val) = (t, []) := by
  by_cases hf : (s.given ||
    (s.count.any (fun limit => decide (s.done >= limit)) || fullP s.part)) = true
  · refine ⟨0#usize, s, ?_, by simp, by simp [feed]⟩
    change layout.Listed.Insts.Fictionet_codecParseBytewise.run L s r = _
    rw [layout.Listed.Insts.Fictionet_codecParseBytewise.run,
      listed_full_eq L fullP byteP lawP s]
    simp only [hf, bind_ok, ↓reduceIte]
  · have hfalse : (s.given ||
        (s.count.any (fun limit => decide (s.done >= limit)) || fullP s.part)) = false := by
      simpa using hf
    have hparts := Bool.or_eq_false_iff.mp hfalse
    have hg := hparts.1
    have hc := (Bool.or_eq_false_iff.mp hparts.2).1
    have hfp := (Bool.or_eq_false_iff.mp hparts.2).2
    have hfull : layout.Listed.Insts.Fictionet_codecParseBytewise.full L s = ok false := by
      simpa only [hfalse] using listed_full_eq L fullP byteP lawP s
    let available := core.cmp.impls.OrdUsize.min
      (core.cmp.impls.OrdUsize.min (Slice.len r)
        (core.num.Usize.saturating_sub core.num.Usize.MAX s.used))
      (core.num.Usize.saturating_sub core.num.Usize.MAX s.inside)
    have hav : available.val = min (min r.val.length (Usize.max - s.used.val))
        (Usize.max - s.inside.val) := by simp [available, Slice.len, usize_sat_sub_val]
    have hle : available.val ≤ r.val.length := by omega
    let piece : Slice U8 := Slice.from (r.val.take available.val) (by
      have := r.property
      simp only [List.length_take]
      scalar_tac)
    have hpv : piece.val = r.val.take available.val := by simp [piece]
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        r { «end» := available } = ok (some piece) := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show available ≤ r.length by scalar_tac, piece, List.slice]
    obtain ⟨n, part, hrun, hn, hfeed⟩ := lawP.run_eq s.part piece hfp
    have hnlen : n.val ≤ r.val.length := by
      rw [hpv, List.length_take] at hn
      omega
    have hnused : s.used.val + n.val ≤ Usize.max := by
      rw [hpv, List.length_take] at hn
      scalar_tac
    have hninside : s.inside.val + n.val ≤ Usize.max := by
      rw [hpv, List.length_take] at hn
      scalar_tac
    have hprefix : piece.val.take n.val = r.val.take n.val := by
      rw [hpv, List.take_take]
      congr 1
      rw [Nat.min_eq_left (by rw [hpv, List.length_take] at hn; omega)]
    rw [hprefix] at hfeed
    by_cases hnzero : n = 0#usize
    · have hp : part = s.part := by
        subst n
        simpa [feed] using (congrArg Prod.fst hfeed).symm
      refine ⟨n, s, ?_, hnlen, ?_⟩
      · change layout.Listed.Insts.Fictionet_codecParseBytewise.run L s r = _
        rw [layout.Listed.Insts.Fictionet_codecParseBytewise.run]
        simp [hfull, lift, available, hget, hrun, hnzero, hp]
      · simp [hnzero, feed]
    · have hnonempty : r.val.take n.val ≠ [] := by
        intro he
        have hlength := congrArg List.length he
        rw [List.length_take, Nat.min_eq_left hnlen] at hlength
        have hz : n = 0#usize := by scalar_tac
        exact hnzero hz
      let front := (r.val.take n.val).dropLast
      let b := (r.val.take n.val).getLast hnonempty
      have hsplit : r.val.take n.val = front ++ [b] :=
        (List.dropLast_append_getLast hnonempty).symm
      rw [hsplit] at hfeed
      obtain ⟨mid, hfront, hmid, hlast⟩ := feed_last fullP byteP s.part part front b hfeed
      have hlength : n.val = front.length + 1 := by
        have he := congrArg List.length hsplit
        simpa [List.length_take, Nat.min_eq_left hnlen] using he
      let nf : Usize := UScalar.ofNatCore front.length (by have := n.hmax; omega)
      have hnf : nf.val = front.length := by simp [nf]
      let before : ListedState := { s with
          part := mid
          used := core.num.Usize.saturating_add s.used nf
          inside := core.num.Usize.saturating_add s.inside nf }
      have hfrontParent := listed_feed_open L fullP byteP lawP next_quiet
        s front mid nf hg hc hfront hmid hnf (by omega) (by omega)
      have hbeforeFull : layout.Listed.Insts.Fictionet_codecParseBytewise.full L before = ok false := by
        simpa only [before, hg, hc, hmid, Bool.false_or, Bool.or_false] using
          listed_full_eq L fullP byteP lawP before
      obtain ⟨used, hused, husedv⟩ := usize_add_one before.used (by
        have := usize_sat_add_val s.used nf
        scalar_tac)
      obtain ⟨inside, hins, hinsv⟩ := usize_add_one before.inside (by
        have := usize_sat_add_val s.inside nf
        scalar_tac)
      have hue : used = core.num.Usize.saturating_add s.used n := by
        have := usize_sat_add_val s.used nf
        have := usize_sat_add_val s.used n
        scalar_tac
      have hie : inside = core.num.Usize.saturating_add s.inside n := by
        have := usize_sat_add_val s.inside nf
        have := usize_sat_add_val s.inside n
        scalar_tac
      let after : ListedState := { s with
          part := part
          used := core.num.Usize.saturating_add s.used n
          inside := core.num.Usize.saturating_add s.inside n }
      obtain ⟨⟨result, state⟩, hsettle⟩ :=
        listed_settle_total L next_total reset_total from_total error_into_total after
      dsimp only [after] at hsettle
      let final : ListedState := match result with
        | core.result.Result.Ok _ => state
        | core.result.Result.Err e => { state with given := true, out := some (core.result.Result.Err e) }
      have hbyte : (BL).byte before b = ok final := by
        change layout.Listed.Insts.Fictionet_codecParseBytewise.byte L before b = _
        rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte, hbeforeFull]
        dsimp only [before] at hused hins ⊢
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lawP.byte_eq, hlast,
          hused, hins, lift, hue, hie]
        cases result <;> simp [hsettle, final, uncurry]
      have hnpos : n.val ≠ 0 := by
        intro hz
        apply hnzero
        scalar_tac
      refine ⟨n, final, ?_, hnlen, ?_⟩
      · change layout.Listed.Insts.Fictionet_codecParseBytewise.run L s r = _
        rw [layout.Listed.Insts.Fictionet_codecParseBytewise.run]
        simp only [hfull, bind_ok, Bool.false_eq_true, ↓reduceIte, lift]
        change (do
          let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
            r { «end» := available }
          match o with
          | none => ok (0#usize, s)
          | some bytes => do
            let (count, child) ← L.parseBytewiseInst.run s.part bytes
            if count != 0#usize then
              let (res, st) ← layout.Listed.settle L
                { s with
                    part := child
                    used := core.num.Usize.saturating_add s.used count
                    inside := core.num.Usize.saturating_add s.inside count }
              match res with
              | core.result.Result.Ok _ => ok (count, st)
              | core.result.Result.Err e => ok (count, { st with given := true, out := some (core.result.Result.Err e) })
            else ok (count, { s with part := child })) = ok (n, final)
        cases result <;> simp [hget, hrun, hnpos, hsettle, final]
      · rw [hsplit, feed_append (fullMeaning BL) (byteMeaning BL) s before front [b] hfrontParent]
        have hmf := fullMeaning_of_eq BL before false hbeforeFull
        have hmb := byteMeaning_of_eq BL before final b hbyte
        simp [feed, hmf, hmb]

theorem listed_lawful :
    Lawful BL (fullMeaning BL) (byteMeaning BL) where
  full_eq := fullMeaning_spec BL (fun s => ⟨_, listed_full_eq L fullP byteP lawP s⟩)
  byte_eq := byteMeaning_spec BL (listed_byte_total L fullP byteP lawP
    next_total reset_total from_total error_into_total)
  run_eq s r _ := listed_run_eq_byte L fullP byteP lawP next_quiet
    next_total reset_total from_total error_into_total s r

#print axioms listed_run_eq_byte

end Listed

theorem leb128_reset_preserves_limits (s : leb128.Leb128) :
    leb128.Leb128.Insts.Fictionet_codecParseParseU64Leb128Error.reset s =
      leb128.Leb128.new s.most_bytes s.most := by
  rfl

theorem leb128_output_is_taken_once (s : leb128.Leb128) :
    leb128.Leb128.Insts.Fictionet_coreSourceResultFedU64Leb128Error.next s =
      ok (s.out, { s with out := none }) := by
  rfl

#print axioms ber_length_lawful
#print axioms ber_base128_lawful
#print axioms leb128_lawful
#print axioms array_lawful
#print axioms uint_lawful
#print axioms tail_lawful
#print axioms until_lawful
#print axioms seq_lawful
#print axioms repeat_lawful
#print axioms counted_lawful
#print axioms listed_lawful

end CodecInputProofs
