module

public import HttpsigProofs.Lemmas.DisplayString
import all HttpsigProofs.Lemmas.DisplayString
import all Init.Data.String.Decode
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_advance
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_leading
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_set_leading

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

namespace DisplayValidation

open ByteArray.utf8DecodeChar?

private def firstLower (c : UInt8) : UInt8 :=
  if c = 224 then 160 else if c = 240 then 144 else 128

private def firstUpper (c : UInt8) : UInt8 :=
  if c = 237 then 159 else if c = 244 then 143 else 191

private theorem parse_ranges (a : UInt8) :
    (parseFirstByte a = .done ↔ a.toNat < 128) ∧
    (parseFirstByte a = .oneMore ↔ 192 ≤ a.toNat ∧ a.toNat ≤ 223) ∧
    (parseFirstByte a = .twoMore ↔ 224 ≤ a.toNat ∧ a.toNat ≤ 239) ∧
    (parseFirstByte a = .threeMore ↔ 240 ≤ a.toNat ∧ a.toNat ≤ 247) := by
  simp only [parseFirstByte_eq_done_iff, parseFirstByte_eq_oneMore_iff,
    parseFirstByte_eq_twoMore_iff, parseFirstByte_eq_threeMore_iff]
  let checked (i : Fin 256) :=
    let x := UInt8.ofNat i.val
    (x &&& 128 = 0 ↔ x.toNat < 128) ∧
    (x &&& 224 = 192 ↔ 192 ≤ x.toNat ∧ x.toNat ≤ 223) ∧
    (x &&& 240 = 224 ↔ 224 ≤ x.toNat ∧ x.toNat ≤ 239) ∧
    (x &&& 248 = 240 ↔ 240 ≤ x.toNat ∧ x.toNat ≤ 247)
  have proof : ∀ i, checked i := by decide +kernel
  have h := proof ⟨a.toNat, a.toNat_lt⟩
  simpa [checked] using h

private theorem cont_range (a : UInt8) :
    a.isUTF8ContinuationByte = true ↔ 128 ≤ a.toNat ∧ a.toNat ≤ 191 := by
  rw [UInt8.isUTF8ContinuationByte_iff_le_and_lt]
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
  omega

private theorem or_shift_six (a b : Nat) (bound : b < 64) :
    (a <<< 6) ||| b = a * 64 + b := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 6) bound a).symm

private theorem assemble_two_nat (a b : UInt8) :
    (assemble₂Unchecked a b).toNat = a.toNat % 32 * 64 + b.toNat % 64 := by
  rw [← UInt32.toNat_toBitVec, toBitVec_assemble₂Unchecked]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append, UInt8.toNat_toBitVec, Nat.reducePow]
  repeat rw [or_shift_six _ _ (Nat.mod_lt _ (by decide))]
  omega

private theorem assemble_three_nat (a b c : UInt8) :
    (assemble₃Unchecked a b c).toNat =
      (a.toNat % 16 * 64 + b.toNat % 64) * 64 + c.toNat % 64 := by
  rw [← UInt32.toNat_toBitVec, toBitVec_assemble₃Unchecked]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append, UInt8.toNat_toBitVec, Nat.reducePow]
  repeat rw [or_shift_six _ _ (Nat.mod_lt _ (by decide))]
  omega

private theorem assemble_four_nat (a b c d : UInt8) :
    (assemble₄Unchecked a b c d).toNat =
      ((a.toNat % 8 * 64 + b.toNat % 64) * 64 + c.toNat % 64) * 64 + d.toNat % 64 := by
  rw [← UInt32.toNat_toBitVec, toBitVec_assemble₄Unchecked]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append, UInt8.toNat_toBitVec, Nat.reducePow]
  repeat rw [or_shift_six _ _ (Nat.mod_lt _ (by decide))]
  omega

private theorem leading_bounds_nat (a : UInt8) :
    (firstLower a).toNat = (if a.toNat = 224 then 160 else if a.toNat = 240 then 144 else 128) ∧
    (firstUpper a).toNat = (if a.toNat = 237 then 159 else if a.toNat = 244 then 143 else 191) := by
  simp only [firstLower, firstUpper, ← UInt8.toNat_inj, UInt8.reduceToNat]
  constructor <;> split <;> first | rfl | (split <;> rfl)

private theorem verify_two (a b : UInt8) :
    verify₂ a b = true ∧ parseFirstByte a = .oneMore ↔
      194 ≤ a ∧ a ≤ 223 ∧ 128 ≤ b ∧ b ≤ 191 := by
  rw [(parse_ranges a).2.1]
  simp only [verify₂, UInt32.le_iff_toNat_le, UInt32.reduceToNat,
    UInt8.le_iff_toNat_le, UInt8.reduceToNat, assemble_two_nat]
  by_cases next : b.isUTF8ContinuationByte = true
  · have h := (cont_range b).mp next
    simp only [next, Bool.not_true, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    omega
  · have h := mt (cont_range b).mpr next
    simp [next]
    omega

private theorem verify_three (a b c : UInt8) :
    verify₃ a b c = true ∧ parseFirstByte a = .twoMore ↔
      224 ≤ a ∧ a ≤ 239 ∧ firstLower a ≤ b ∧ b ≤ firstUpper a ∧ 128 ≤ c ∧ c ≤ 191 := by
  rw [(parse_ranges a).2.2.1]
  have ⟨low, high⟩ := leading_bounds_nat a
  simp only [verify₃, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, UInt32.reduceToNat,
    UInt8.le_iff_toNat_le, UInt8.reduceToNat, assemble_three_nat, low, high]
  by_cases bOK : b.isUTF8ContinuationByte = true
  · have bRange := (cont_range b).mp bOK
    by_cases cOK : c.isUTF8ContinuationByte = true
    · have cRange := (cont_range c).mp cOK
      simp only [bOK, cOK, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false,
        decide_eq_true_eq]
      (repeat' split) <;> omega
    · have h := mt (cont_range c).mpr cOK
      have cNo : c.isUTF8ContinuationByte = false := by cases hb : c.isUTF8ContinuationByte <;> simp_all
      simp [bOK, cNo]
      omega
  · have h := mt (cont_range b).mpr bOK
    have bNo : b.isUTF8ContinuationByte = false := by cases hb : b.isUTF8ContinuationByte <;> simp_all
    simp [bNo]
    (repeat' split) <;> omega

private theorem verify_four (a b c d : UInt8) :
    verify₄ a b c d = true ∧ parseFirstByte a = .threeMore ↔
      240 ≤ a ∧ a ≤ 244 ∧ firstLower a ≤ b ∧ b ≤ firstUpper a ∧
      128 ≤ c ∧ c ≤ 191 ∧ 128 ≤ d ∧ d ≤ 191 := by
  rw [(parse_ranges a).2.2.2]
  have ⟨low, high⟩ := leading_bounds_nat a
  simp only [verify₄, UInt32.le_iff_toNat_le, UInt32.reduceToNat, UInt8.le_iff_toNat_le,
    UInt8.reduceToNat, assemble_four_nat, low, high]
  by_cases bOK : b.isUTF8ContinuationByte = true
  · have bRange := (cont_range b).mp bOK
    by_cases cOK : c.isUTF8ContinuationByte = true
    · have cRange := (cont_range c).mp cOK
      by_cases dOK : d.isUTF8ContinuationByte = true
      · have dRange := (cont_range d).mp dOK
        simp only [bOK, cOK, dOK, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false,
          decide_eq_true_eq]
        (repeat' split) <;> omega
      · have h := mt (cont_range d).mpr dOK
        have dNo : d.isUTF8ContinuationByte = false := by cases hb : d.isUTF8ContinuationByte <;> simp_all
        simp [bOK, cOK, dNo, h]
    · have h := mt (cont_range c).mpr cOK
      have cNo : c.isUTF8ContinuationByte = false := by cases hb : c.isUTF8ContinuationByte <;> simp_all
      simp [bOK, cNo]
      omega
  · have h := mt (cont_range b).mpr bOK
    have bNo : b.isUTF8ContinuationByte = false := by cases hb : b.isUTF8ContinuationByte <;> simp_all
    simp [bNo]
    (repeat' split) <;> omega

private def idle : sf.payload.Utf8 := ⟨0#u8, 128#u8, 191#u8⟩

private def remainingFor (c : UInt8) : U8 :=
  if c ≤ 223 then 1#u8 else if c ≤ 239 then 2#u8 else 3#u8

private def classified (c : UInt8) : Option (U8 × U8 × U8) :=
  if c < 128 then some (0#u8, 128#u8, 191#u8)
  else if 194 ≤ c ∧ c ≤ 244 then
    let lo := firstLower c
    let hi := firstUpper c
    some (remainingFor c, displayOctet ⟨lo.toNat, lo.toNat_lt⟩, displayOctet ⟨hi.toNat, hi.toNat_lt⟩)
  else none

private def acceptedState (r : Result (core.result.Result Unit sf.Error × sf.payload.Utf8)) :
    Option (U8 × U8 × U8) :=
  match r.match with
  | .ok (.Ok (), next) => some (next.remaining, next.first, next.last)
  | _ => none

private def leadState (c : U8) : sf.payload.Utf8 :=
  match c with
  | 224#uscalar => ⟨2#u8, 160#u8, 191#u8⟩
  | 237#uscalar => ⟨2#u8, 128#u8, 159#u8⟩
  | 240#uscalar => ⟨3#u8, 144#u8, 191#u8⟩
  | 244#uscalar => ⟨3#u8, 128#u8, 143#u8⟩
  | _ =>
    let n := 1 + (decide (c ≥ 224#u8)).toNat + (decide (c ≥ 240#u8)).toNat
    ⟨displayOctet ⟨n, by
      have h₁ := Bool.toNat_le (decide (c ≥ 224#u8))
      have h₂ := Bool.toNat_le (decide (c ≥ 240#u8))
      omega⟩, 128#u8, 191#u8⟩

private theorem set_leading_run (s : sf.payload.Utf8) (c : U8) :
    s.set_leading c = .ok (leadState c) := by
  unfold sf.payload.Utf8.set_leading leadState
  split <;> rename_i he
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [lift, bind_ok]
    obtain ⟨initial, inc, value⟩ := returns
      (U8.add_spec (x := 1#u8) (y := UScalar.cast_fromBool .U8 (c >= 224#u8)) (by scalar_tac))
    obtain ⟨total, add, totalVal⟩ := returns
      (U8.add_spec (x := initial) (y := UScalar.cast_fromBool .U8 (c >= 240#u8)) (by scalar_tac))
    rw [inc, bind_ok, add, bind_ok]
    congr 2
    apply UScalar.eq_imp
    simp [displayOctet, totalVal, value]

private theorem leadState_classified (c : UInt8) (range : 194 ≤ c ∧ c ≤ 244) :
    let s := leadState (displayOctet ⟨c.toNat, c.toNat_lt⟩)
    (s.remaining, s.first, s.last) =
      (remainingFor c,
        displayOctet ⟨(firstLower c).toNat, (firstLower c).toNat_lt⟩,
        displayOctet ⟨(firstUpper c).toNat, (firstUpper c).toNat_lt⟩) := by
  let check (i : Fin 256) :=
    let c := UInt8.ofNat i.val
    (194 ≤ c ∧ c ≤ 244) →
      let s := leadState (displayOctet ⟨c.toNat, c.toNat_lt⟩)
      (s.remaining, s.first, s.last) =
        (remainingFor c,
          displayOctet ⟨(firstLower c).toNat, (firstLower c).toNat_lt⟩,
          displayOctet ⟨(firstUpper c).toNat, (firstUpper c).toNat_lt⟩)
  have checked : ∀ i, check i := by decide +kernel
  have eq : check ⟨c.toNat, c.toNat_lt⟩ := checked _
  have okRange : 194 ≤ UInt8.ofNat c.toNat ∧ UInt8.ofNat c.toNat ≤ 244 := by simpa using range
  simpa using eq okRange

private theorem idle_advance (c : UInt8) :
    acceptedState (sf.payload.Utf8.advance idle (displayOctet ⟨c.toNat, c.toNat_lt⟩)) =
      classified c := by
  let b := displayOctet ⟨c.toNat, c.toNat_lt⟩
  change acceptedState (sf.payload.Utf8.advance idle b) = _
  rw [sf.payload.Utf8.advance, ite_eq_left (show idle.remaining = 0#u8 from rfl)]
  unfold sf.payload.Utf8.leading
  have val : b.val = c.toNat := by simp [b, displayOctet]
  have small : b < 128#u8 ↔ c < 128 := by
    rw [UScalar.lt_equiv, val, UInt8.lt_iff_toNat_lt]
    rfl
  have legal : (b < 194#u8 || b > 244#u8) = true ↔ ¬ (194 ≤ c ∧ c ≤ 244) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv]
    rw [val]
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
    change c.toNat < 194 ∨ 244 < c.toNat ↔ _
    omega
  by_cases ascii : c < 128
  · rw [ite_eq_left (small.mpr ascii)]
    simp [classified, ascii, acceptedState, idle]
  · rw [ite_eq_right (mt small.mp ascii)]
    by_cases range : 194 ≤ c ∧ c ≤ 244
    · rw [ite_eq_right (fun h => legal.mp h range), set_leading_run, bind_ok]
      have post := leadState_classified c range
      change ((leadState b).remaining, (leadState b).first, (leadState b).last) = _ at post
      simp only [acceptedState, Result.match.ok, post, classified, ascii, range, ite_false, true_and, ite_true]
    · rw [ite_eq_left (legal.mpr range)]
      simp [classified, ascii, range, acceptedState]

private theorem run_of_accepted {s : sf.payload.Utf8} {c n lo hi : U8}
    (h : acceptedState (s.advance c) = some (n, lo, hi)) :
    s.advance c = .ok (.Ok (), ⟨n, lo, hi⟩) := by
  rcases utf8_advance_total s c with ⟨next, run⟩ | run
  · rw [run] at h ⊢
    rcases next with ⟨remaining, first, last⟩
    simp only [acceptedState, Result.match.ok, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · rw [run] at h
    simp [acceptedState] at h

private theorem cons_of_step {s t : sf.payload.Utf8} {c : UInt8} {tail : List UInt8}
    (step : s.advance (displayOctet ⟨c.toNat, c.toNat_lt⟩) = .ok (.Ok (), t)) :
    DisplayUtf8Valid s (c :: tail) ↔ DisplayUtf8Valid t tail := by
  simp only [DisplayUtf8Valid, step, ok.injEq, Prod.mk.injEq, true_and, exists_eq_left']

private theorem cons_of_reject {s : sf.payload.Utf8} {c : UInt8} {tail : List UInt8}
    (step : acceptedState (s.advance (displayOctet ⟨c.toNat, c.toNat_lt⟩)) = none) :
    ¬ DisplayUtf8Valid s (c :: tail) := by
  rintro ⟨next, run, _⟩
  rw [run] at step
  simp [acceptedState] at step

private theorem cont_step (state : sf.payload.Utf8) (c : UInt8) (n : Nat)
    (remaining : state.remaining.val = n + 1) (q : n < 256) (tail : List UInt8) :
    DisplayUtf8Valid state (c :: tail) ↔
      state.first.val ≤ c.toNat ∧ c.toNat ≤ state.last.val ∧
      DisplayUtf8Valid ⟨displayOctet ⟨n, q⟩, 128#u8, 191#u8⟩ tail := by
  let b := displayOctet ⟨c.toNat, c.toNat_lt⟩
  have nonzero : state.remaining ≠ 0#u8 := by
    intro h
    rw [h] at remaining
    change 0 = n + 1 at remaining
    omega
  have val : b.val = c.toNat := by simp [b, displayOctet]
  by_cases bounds : state.first.val ≤ b.val ∧ b.val ≤ state.last.val
  · obtain ⟨smaller, sub, subVal⟩ := returns
      (U8.sub_spec (x := state.remaining) (y := 1#u8) (by scalar_tac))
    have eq : smaller = displayOctet ⟨n, q⟩ := by
      apply UScalar.eq_imp
      have := subVal.1
      change smaller.val = state.remaining.val - 1 at this
      simpa [displayOctet, remaining] using this
    have step : state.advance b = .ok (.Ok (), ⟨displayOctet ⟨n, q⟩, 128#u8, 191#u8⟩) := by
      simp [sf.payload.Utf8.advance, nonzero, bounds, sub, bind_ok, eq]
    rw [cons_of_step step]
    simp [← val, bounds]
  · have bad : b.val < state.first.val ∨ state.last.val < b.val := by omega
    have step : acceptedState (state.advance b) = none := by
      simp [sf.payload.Utf8.advance, nonzero, bad, acceptedState]
    rw [← val]
    exact iff_of_false (cons_of_reject step) (fun h => bounds ⟨h.1, h.2.1⟩)

private theorem unfinished (state : sf.payload.Utf8) (h : state.remaining.val ≠ 0) :
    ¬ DisplayUtf8Valid state [] := by
  have nz : state.remaining ≠ 0#u8 := by
    intro eq
    apply h
    rw [eq]
    rfl
  simp [DisplayUtf8Valid, sf.payload.Utf8.finish, nz]

private def ready (n : U8) (a : UInt8) : sf.payload.Utf8 :=
  ⟨n, displayOctet ⟨(firstLower a).toNat, (firstLower a).toNat_lt⟩,
    displayOctet ⟨(firstUpper a).toNat, (firstUpper a).toNat_lt⟩⟩

private theorem head_ascii (a : UInt8) (tail : List UInt8) (range : a < 128) :
    DisplayUtf8Valid idle (a :: tail) ↔ DisplayUtf8Valid idle tail := by
  apply cons_of_step
  apply run_of_accepted
  rw [idle_advance]
  simp [classified, range]

private theorem head_bad (a : UInt8) (tail : List UInt8)
    (notAscii : ¬ a < 128) (bad : ¬ (194 ≤ a ∧ a ≤ 244)) :
    ¬ DisplayUtf8Valid idle (a :: tail) := by
  apply cons_of_reject
  rw [idle_advance]
  simp [classified, notAscii, bad]

private theorem head_multi (a : UInt8) (tail : List UInt8) (range : 194 ≤ a ∧ a ≤ 244) :
    DisplayUtf8Valid idle (a :: tail) ↔ DisplayUtf8Valid (ready (remainingFor a) a) tail := by
  have notAscii : ¬ a < 128 := by
    simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at range ⊢
    omega
  apply cons_of_step
  apply run_of_accepted
  rw [idle_advance]
  simp [classified, notAscii, range]

private theorem ready_cont (n : U8) (a b : UInt8) (k : Nat)
    (hk : k < 256) (hn : n.val = k + 1) (tail : List UInt8) :
    DisplayUtf8Valid (ready n a) (b :: tail) ↔
      firstLower a ≤ b ∧ b ≤ firstUpper a ∧
      DisplayUtf8Valid ⟨displayOctet ⟨k, hk⟩, 128#u8, 191#u8⟩ tail := by
  simpa [ready, displayOctet, UInt8.le_iff_toNat_le] using
    cont_step (ready n a) b k hn hk tail

private theorem plain_cont (n : U8) (b : UInt8) (k : Nat)
    (hk : k < 256) (hn : n.val = k + 1) (tail : List UInt8) :
    DisplayUtf8Valid ⟨n, 128#u8, 191#u8⟩ (b :: tail) ↔
      128 ≤ b ∧ b ≤ 191 ∧
      DisplayUtf8Valid ⟨displayOctet ⟨k, hk⟩, 128#u8, 191#u8⟩ tail := by
  simpa [UInt8.le_iff_toNat_le] using
    cont_step ⟨n, 128#u8, 191#u8⟩ b k hn hk tail

private theorem more_one (a : UInt8) (range : a ≤ 223) : remainingFor a = 1#u8 := by
  simp [remainingFor, range]

private theorem more_two (a : UInt8) (low : 224 ≤ a) (high : a ≤ 239) :
    remainingFor a = 2#u8 := by
  have over : ¬ a ≤ 223 := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at low ⊢
    omega
  simp [remainingFor, over, high]

private theorem more_three (a : UInt8) (low : 240 ≤ a) : remainingFor a = 3#u8 := by
  have overFirst : ¬ a ≤ 223 := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at low ⊢
    omega
  have overSecond : ¬ a ≤ 239 := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at low ⊢
    omega
  simp [remainingFor, overFirst, overSecond]

private theorem parse_ascii (a : UInt8) : parseFirstByte a = .done ↔ a < 128 := by
  simpa [UInt8.lt_iff_toNat_lt] using (parse_ranges a).1

private theorem parse_two (a : UInt8) (lo : 194 ≤ a) (hi : a ≤ 223) :
    parseFirstByte a = .oneMore := by
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at lo hi
  exact (parse_ranges a).2.1.mpr (by omega)

private theorem parse_three (a : UInt8) (lo : 224 ≤ a) (hi : a ≤ 239) :
    parseFirstByte a = .twoMore := by
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at lo hi
  exact (parse_ranges a).2.2.1.mpr (by omega)

private theorem parse_four (a : UInt8) (lo : 240 ≤ a) (hi : a ≤ 244) :
    parseFirstByte a = .threeMore := by
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at lo hi
  exact (parse_ranges a).2.2.2.mpr (by omega)

private theorem lower_upper_two (a : UInt8) (hi : a ≤ 223) :
    firstLower a = 128 ∧ firstUpper a = 191 := by
  have ⟨loBound, hiBound⟩ := leading_bounds_nat a
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at hi
  rw [← UInt8.toNat_inj, ← UInt8.toNat_inj, loBound, hiBound]
  simp only [UInt8.reduceToNat]
  (repeat' split) <;> omega

private theorem validate_at_cons (a : UInt8) (tail : List UInt8) :
    (a :: tail).toByteArray.validateUTF8At 0 =
      match parseFirstByte a, tail with
      | .done, _ => true
      | .oneMore, b :: _ => verify₂ a b
      | .twoMore, b :: c :: _ => verify₃ a b c
      | .threeMore, b :: c :: d :: _ => verify₄ a b c d
      | _, _ => false := by
  unfold ByteArray.validateUTF8At
  split
  · split
    all_goals rename_i h kind
    all_goals have head : (a :: tail).toByteArray[0]'h = a := by rw [List.getElem_toByteArray]; rfl
    all_goals rw [head] at kind
    · simp [kind]
    · simp [kind, verify₁]
    · cases tail <;> simp [kind]
    · cases tail with
      | nil => simp [kind]
      | cons b tail => cases tail <;> simp [kind]
    · cases tail with
      | nil => simp [kind]
      | cons b tail =>
        cases tail with
        | nil => simp [kind]
        | cons c tail => cases tail <;> simp [kind]
  · simp_all

private theorem valid_at_ascii (a : UInt8) (tail : List UInt8) (ascii : a < 128) :
    (a :: tail).toByteArray.validateUTF8At 0 = true := by
  simp [validate_at_cons, (parse_ascii a).mpr ascii]

private theorem valid_at_two (a : UInt8) (tail : List UInt8) (lo : 194 ≤ a) (hi : a ≤ 223) :
    (a :: tail).toByteArray.validateUTF8At 0 = true ↔
      ∃ b more, tail = b :: more ∧ 128 ≤ b ∧ b ≤ 191 := by
  have kind := parse_two a lo hi
  cases tail with
  | nil => simp [validate_at_cons, kind]
  | cons b more =>
    simpa [validate_at_cons, kind, lo, hi] using verify_two a b

private theorem valid_at_three (a : UInt8) (tail : List UInt8) (lo : 224 ≤ a) (hi : a ≤ 239) :
    (a :: tail).toByteArray.validateUTF8At 0 = true ↔
      ∃ b c more, tail = b :: c :: more ∧ firstLower a ≤ b ∧ b ≤ firstUpper a ∧
        128 ≤ c ∧ c ≤ 191 := by
  have kind := parse_three a lo hi
  cases tail with
  | nil => simp [validate_at_cons, kind]
  | cons b tail =>
    cases tail with
    | nil => simp [validate_at_cons, kind]
    | cons c more =>
      simpa [validate_at_cons, kind, lo, hi] using verify_three a b c

private theorem valid_at_four (a : UInt8) (tail : List UInt8) (lo : 240 ≤ a) (hi : a ≤ 244) :
    (a :: tail).toByteArray.validateUTF8At 0 = true ↔
      ∃ b c d more, tail = b :: c :: d :: more ∧ firstLower a ≤ b ∧ b ≤ firstUpper a ∧
        128 ≤ c ∧ c ≤ 191 ∧ 128 ≤ d ∧ d ≤ 191 := by
  have kind := parse_four a lo hi
  cases tail with
  | nil => simp [validate_at_cons, kind]
  | cons b tail =>
    cases tail with
    | nil => simp [validate_at_cons, kind]
    | cons c tail =>
      cases tail with
      | nil => simp [validate_at_cons, kind]
      | cons d more =>
        simpa [validate_at_cons, kind, lo, hi] using verify_four a b c d

private theorem valid_at_bad (a : UInt8) (tail : List UInt8) (notAscii : ¬ a < 128)
    (bad : ¬ (194 ≤ a ∧ a ≤ 244)) :
    (a :: tail).toByteArray.validateUTF8At 0 = false := by
  cases kind : parseFirstByte a with
  | invalid => simp [validate_at_cons, kind]
  | done => exact (notAscii ((parse_ascii a).mp kind)).elim
  | oneMore =>
    cases tail with
    | nil => simp [validate_at_cons, kind]
    | cons b more =>
      have no : verify₂ a b = false := by
        rw [← Bool.not_eq_true]
        intro yes
        obtain ⟨lo, hi, _, _⟩ := (verify_two a b).mp ⟨yes, kind⟩
        exact bad ⟨lo, by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at *; omega⟩
      simp [validate_at_cons, kind, no]
  | twoMore =>
    cases tail with
    | nil => simp [validate_at_cons, kind]
    | cons b tail =>
      cases tail with
      | nil => simp [validate_at_cons, kind]
      | cons c more =>
        have no : verify₃ a b c = false := by
          rw [← Bool.not_eq_true]
          intro yes
          obtain ⟨lo, hi, _⟩ := (verify_three a b c).mp ⟨yes, kind⟩
          exact bad ⟨by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at *; omega, by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at *; omega⟩
        simp [validate_at_cons, kind, no]
  | threeMore =>
    cases tail with
    | nil => simp [validate_at_cons, kind]
    | cons b tail =>
      cases tail with
      | nil => simp [validate_at_cons, kind]
      | cons c tail =>
        cases tail with
        | nil => simp [validate_at_cons, kind]
        | cons d more =>
          have no : verify₄ a b c d = false := by
            rw [← Bool.not_eq_true]
            intro yes
            obtain ⟨lo, hi, _⟩ := (verify_four a b c d).mp ⟨yes, kind⟩
            exact bad ⟨by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at *; omega, hi⟩
          simp [validate_at_cons, kind, no]

@[local simp] private theorem displayOctet_zero : displayOctet 0 = 0#u8 := rfl
@[local simp] private theorem displayOctet_one : displayOctet 1 = 1#u8 := rfl
@[local simp] private theorem displayOctet_two : displayOctet 2 = 2#u8 := rfl

private theorem stream_step (a : UInt8) (tail : List UInt8) :
    DisplayUtf8Valid idle (a :: tail) ↔
      (a :: tail).toByteArray.validateUTF8At 0 = true ∧
      DisplayUtf8Valid idle ((a :: tail).drop (parseFirstByte a).utf8ByteSize) := by
  by_cases ascii : a < 128
  · rw [head_ascii a tail ascii, (parse_ascii a).mpr ascii, valid_at_ascii a tail ascii]
    simp [FirstByte.utf8ByteSize]
  by_cases range : 194 ≤ a ∧ a ≤ 244
  · rw [head_multi a tail range]
    by_cases two : a ≤ 223
    · rw [more_one a two, parse_two a range.1 two, valid_at_two a tail range.1 two]
      obtain ⟨lo, hi⟩ := lower_upper_two a two
      cases tail with
      | nil =>
        have incomplete := unfinished (ready 1#u8 a) (by change 1 ≠ 0; decide)
        simp [incomplete]
      | cons b more =>
        rw [ready_cont 1#u8 a b 0 (by decide) (by decide)]
        simp [lo, hi, idle, FirstByte.utf8ByteSize]
    · have mlo : 224 ≤ a := by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at *; omega
      by_cases three : a ≤ 239
      · rw [more_two a mlo three, parse_three a mlo three, valid_at_three a tail mlo three]
        cases tail with
        | nil =>
          have incomplete := unfinished (ready 2#u8 a) (by change 2 ≠ 0; decide)
          simp [incomplete]
        | cons b tail =>
          rw [ready_cont 2#u8 a b 1 (by decide) (by decide)]
          cases tail with
          | nil =>
            have incomplete := unfinished ⟨1#u8, 128#u8, 191#u8⟩ (by decide)
            simp [incomplete]
          | cons c more =>
            rw [plain_cont _ c 0 (by decide) (by decide)]
            simp [idle, FirstByte.utf8ByteSize]
      · have four : 240 ≤ a := by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at *; omega
        rw [more_three a four, parse_four a four range.2, valid_at_four a tail four range.2]
        cases tail with
        | nil =>
          have incomplete := unfinished (ready 3#u8 a) (by change 3 ≠ 0; decide)
          simp [incomplete]
        | cons b tail =>
          rw [ready_cont 3#u8 a b 2 (by decide) (by decide)]
          cases tail with
          | nil =>
            have incomplete := unfinished ⟨2#u8, 128#u8, 191#u8⟩ (by decide)
            simp [incomplete]
          | cons c tail =>
            rw [plain_cont _ c 1 (by decide) (by decide)]
            cases tail with
            | nil =>
              have incomplete := unfinished ⟨1#u8, 128#u8, 191#u8⟩ (by decide)
              simp [incomplete]
            | cons d more =>
              rw [plain_cont _ d 0 (by decide) (by decide)]
              simp [idle, FirstByte.utf8ByteSize]
  · rw [valid_at_bad a tail ascii range]
    simp [head_bad a tail ascii range]

private theorem extract_drop (bytes : List UInt8) (n : Nat) (bound : n ≤ bytes.length) :
    bytes.toByteArray.extract n bytes.toByteArray.size = (bytes.drop n).toByteArray := by
  conv_lhs =>
    rw [← List.take_append_drop n bytes, List.toByteArray_append]
  apply ByteArray.extract_append_eq_right
  · simp [Nat.min_eq_left bound]
  · simp

private theorem utf8_remaining (a : UInt8) (tail : List UInt8) (c : Char)
    (decoded : (a :: tail).toByteArray.utf8DecodeChar? 0 = some c) :
    c.utf8Size = (parseFirstByte a).utf8ByteSize := by
  have h : ((a :: tail).toByteArray.utf8DecodeChar? 0).isSome := by simp [decoded]
  have size := ByteArray.utf8Size_utf8DecodeChar (h := h)
  rw [UInt8.utf8ByteSize_eq_utf8ByteSize_parseFirstByte] at size
  simpa [ByteArray.utf8DecodeChar, decoded] using size

private theorem stream_iff_valid (bytes : List UInt8) :
    DisplayUtf8Valid idle bytes ↔ bytes.toByteArray.IsValidUTF8 := by
  have ordered (n : Nat) (bytes : List UInt8) (len : bytes.length ≤ n) :
      DisplayUtf8Valid idle bytes ↔ bytes.toByteArray.IsValidUTF8 := by
    induction n using Nat.strongRecOn generalizing bytes with
    | ind n ih =>
      cases bytes with
      | nil => simp [DisplayUtf8Valid, idle, sf.payload.Utf8.finish]
      | cons a tail =>
        rw [stream_step a tail, ByteArray.validateUTF8At_eq_isSome_utf8DecodeChar?]
        cases parsed : (a :: tail).toByteArray.utf8DecodeChar? 0 with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_and, false_iff]
          rintro ⟨cs, eq⟩
          cases cs with
          | nil => simp at eq
          | cons c cs =>
            rw [eq] at parsed
            simp at parsed
        | some c =>
          have size := utf8_remaining a tail c parsed
          have pos : 0 < (parseFirstByte a).utf8ByteSize := size ▸ c.utf8Size_pos
          have bound : c.utf8Size ≤ (a :: tail).length := by
            simpa using ByteArray.le_size_of_utf8DecodeChar?_eq_some parsed
          have split := ByteArray.eq_of_utf8DecodeChar?_eq_some parsed
          rw [extract_drop _ _ bound, size] at split
          have smaller : ((a :: tail).drop (parseFirstByte a).utf8ByteSize).length <
              (a :: tail).length := by simp; omega
          simp only [Option.isSome_some, true_and]
          rw [ih _ (by omega) _ (Nat.le_refl _), split, ← List.utf8Encode_singleton]
          exact ByteArray.isValidUTF8_utf8Encode_singleton_append_iff.symm
  exact ordered bytes.length bytes (Nat.le_refl _)

end DisplayValidation

/-- The translated streaming validator accepts exactly the octet sequences
    that decode as UTF-8 in the RFC model. -/
theorem displayUtf8Valid_iff_fromUTF8 (value : List UInt8) :
    DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value ↔
      (String.fromUTF8? value.toByteArray).isSome = true := by
  rw [show (⟨0#u8, 128#u8, 191#u8⟩ : sf.payload.Utf8) = DisplayValidation.idle from rfl,
    DisplayValidation.stream_iff_valid]
  unfold String.fromUTF8?
  split <;> simp_all

/-- On a Display String prefix, the translated Bare Item reader accepts exactly
    the RFC 9651 Bare Item parser's Display Strings. It returns the bounds of the
    encoded body, consumes its closing quote, and preserves the arena cursor. -/
theorem display_refines (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: 34#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      match StructuredFields.bare ('%' :: '"' :: body.map charOf) with
      | some (.display value, tail) =>
        ∃ start finish : Usize, result = .Ok (.Display ⟨start, finish⟩) ∧
          start.val = reader.at.val + 2 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
          next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
          ∃ bytes, StructuredFields.parseDisplay (body.map charOf) = some (bytes, tail) ∧
            String.fromUTF8? bytes.toByteArray = some value
      | _ => result = .Err .Syntax := by
  obtain ⟨result, next, run, used, checked⟩ := display_body_refines reader input body opening
  refine ⟨result, next, run, used, ?_⟩
  rw [StructuredFields.bare.eq_2]
  cases parsed : StructuredFields.parseDisplay (body.map charOf) with
  | none =>
    rw [parsed] at checked
    exact checked
  | some bodyResult =>
    obtain ⟨bytes, tail⟩ := bodyResult
    rw [parsed] at checked
    have useByteArray : (⟨bytes.toArray⟩ : ByteArray) = bytes.toByteArray := by
      cases h : bytes.toByteArray
      have data := congrArg ByteArray.data h
      simp at data
      simp [data]
    cases decoded : String.fromUTF8? (⟨bytes.toArray⟩ : ByteArray) with
    | none =>
      have invalid : ¬ DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ bytes := by
        rw [displayUtf8Valid_iff_fromUTF8, ← useByteArray, decoded]
        decide
      simpa [decoded] using checked.2 invalid
    | some value =>
      have valid : DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ bytes := by
        rw [displayUtf8Valid_iff_fromUTF8, ← useByteArray, decoded]
        rfl
      obtain ⟨start, finish, h, first, forward, stop, bound, suffix⟩ := checked.1 valid
      have bareValue :
          (do
            let p ← some (bytes, tail)
            let s ← String.fromUTF8? ⟨p.1.toArray⟩
            some (StructuredFields.Bare.display s, p.2)) = some (.display value, tail) := by
        simp [decoded]
      rw [bareValue]
      exact ⟨start, finish, h, first, forward, stop, bound, suffix, bytes, rfl,
        useByteArray ▸ decoded⟩

private theorem rfc_display_opening_rejected (rest : List Char) (missing : rest.head? ≠ some '"') :
    StructuredFields.bare ('%' :: rest) = none := by
  rw [StructuredFields.bare.eq_7]
  · rfl
  · decide
  · intro tail first remains
    subst rest
    exact missing rfl
  · decide
  · intros; contradiction
  · intros; contradiction
  · decide

/-- The RFC Display String dispatch agrees at every initial percent sign,
    including a missing opening quote. The successful result identifies the
    encoded span, the decoded Unicode value and the remaining input. -/
theorem display_prefix_refines (reader : sf.Reader) (input : Slice U8) (rest : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: rest) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      match StructuredFields.bare ('%' :: rest.map charOf) with
      | some (.display value, tail) =>
        ∃ body : List Char, rest.map charOf = '"' :: body ∧
          ∃ start finish : Usize, result = .Ok (.Display ⟨start, finish⟩) ∧
            start.val = reader.at.val + 2 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
            next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
            ∃ bytes, StructuredFields.parseDisplay body = some (bytes, tail) ∧
              String.fromUTF8? bytes.toByteArray = some value
      | _ => result = .Err .Syntax := by
  by_cases quote : rest.head? = some 34#u8
  · cases rest with
    | nil => simp at quote
    | cons c body =>
      have eq : c = 34#u8 := by simpa using quote
      subst c
      obtain ⟨result, next, run, used, checked⟩ := display_refines reader input body opening
      change ∃ result next, _ ∧ _ ∧
        match StructuredFields.bare ('%' :: '"' :: body.map charOf) with
        | some (.display value, tail) => _
        | _ => _
      refine ⟨result, next, run, used, ?_⟩
      cases parsed : StructuredFields.bare ('%' :: '"' :: body.map charOf) with
      | none =>
        rw [parsed] at checked
        exact checked
      | some pair =>
        obtain ⟨value, tail⟩ := pair
        rw [parsed] at checked
        cases value <;> first | exact checked | exact ⟨body.map charOf, rfl, checked⟩
  · have noQuote : (rest.map charOf).head? ≠ some '"' := by
      cases rest with
      | nil => simp
      | cons c body =>
        intro hc
        apply quote
        exact congrArg some ((display_classifiers c).1.mp (by simpa using hc))
    obtain ⟨next, run, used, _⟩ := display_opening_rejected reader input rest opening quote
    rw [rfc_display_opening_rejected _ noQuote]
    exact ⟨.Err .Syntax, next, run, used, rfl⟩

/-- A Display String dispatch stays within the input on every outcome. The
    successful result's encoded span decodes to the RFC Unicode value. -/
theorem display_prefix_bounded (reader : sf.Reader) (input : Slice U8) (rest : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: rest) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      match StructuredFields.bare ('%' :: rest.map charOf) with
      | some (.display value, tail) =>
        ∃ span : sf.Span, result = .Ok (.Display span) ∧
          span.start.val = reader.at.val + 2 ∧ span.start.val ≤ span.end.val ∧
          span.end.val + 1 = next.at.val ∧ (input.val.drop next.at.val).map charOf = tail ∧
          ∃ bytes, StructuredFields.parseDisplay
              (((input.val.drop span.start.val).take (span.end.val - span.start.val)).map charOf ++ ['"']) =
            some (bytes, []) ∧ String.fromUTF8? bytes.toByteArray = some value
      | _ => result = .Err .Syntax := by
  obtain ⟨result, next, run, used, checked⟩ := display_prefix_refines reader input rest opening
  obtain ⟨other, otherNext, otherRun, _, moves, bound⟩ := display_cursor_bounds reader input rest opening
  rw [run, ok.injEq, Prod.mk.injEq] at otherRun
  obtain ⟨rfl, rfl⟩ := otherRun
  refine ⟨result, next, run, used, moves, bound, ?_⟩
  cases parsed : StructuredFields.bare ('%' :: rest.map charOf) with
  | none =>
    rw [parsed] at checked
    exact checked
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    rw [parsed] at checked
    cases value <;> try exact checked
    rename_i value
    obtain ⟨body, form, start, finish, rfl, startVal, ordered, finishVal, _, suffix, bytes, scan, decoded⟩ :=
      checked
    refine ⟨⟨start, finish⟩, rfl, startVal, ordered, finishVal, suffix, bytes, ?_, decoded⟩
    have raw : (input.val.drop start.val).map charOf = body := by
      rw [startVal, ← List.drop_drop, opening]
      cases rest with
      | nil => simp at form
      | cons c rest => exact (List.cons.inj form).2
    have lenBody : body.length = input.val.length - start.val := by
      rw [← raw, List.length_map, List.length_drop]
    have lenTail : tail.length = input.val.length - next.at.val := by
      rw [← suffix, List.length_map, List.length_drop]
    have count : finish.val - start.val = body.length - tail.length - 1 := by omega
    change StructuredFields.parseDisplay
      (((input.val.drop start.val).take (finish.val - start.val)).map charOf ++ ['"']) = some (bytes, [])
    rw [count, List.map_take, raw]
    exact display_body_isolates body bytes tail scan

end HttpsigInterface
