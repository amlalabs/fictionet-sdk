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

theorem usize_min_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  simp [core.cmp.impls.OrdUsize.min]
  split <;> scalar_tac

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

end CodecInputProofs
