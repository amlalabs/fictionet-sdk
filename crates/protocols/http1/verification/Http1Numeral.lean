import FictionetProtoHttp1
import Http1NumeralFacts
import Http1DecoderBody.HeadSpecs

/-! # Numerals: Content-Length and chunk-size digits

`crates/protocols/http1/src/http1/numeral.rs` reads a numeral in any number of
pieces against a configured limit `most`. RFC 9110 section 8.6 and RFC 9112
section 7.1 give a numeral an exact, unbounded value; the reader keeps the
exact value while it is at most `most` and otherwise only that it exceeds it,
never a wrapped or rounded one.

`Holds st v` says the state `st` stands for the value `v`. One theorem per
translated function (`new_spec`, `digit_spec`, `push_spec`,
`digits_loop_spec`, `digits_spec`, `decimal_spec`, `hex_spec`,
`amount_spec`), each caller using its callees' theorems. Each is a Hoare
triple: the function returns `ok` on every input, with the stated result.
The closing theorems join them to the specs: `decimal_length` to the shared
`HttpSemantics.ParseLength` of a Content-Length value, `hex_size` to
`Http1Spec`'s `chunk-size = 1*HEXDIG` and `hexValue`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1NumeralFacts
open Aeneas.Std.WP

namespace Http1Numeral

abbrev Numeral := http1.numeral.Numeral
abbrev Amount := http1.numeral.Amount

/-- `st` stands for the value `v` against its limit: the exact value while
`v` is at most the limit, and only the fact that it exceeds it otherwise. -/
def Holds (st : Numeral) (v : Nat) : Prop :=
  (v ≤ st.most.val → st.over = false ∧ st.value.val = v) ∧
  (st.most.val < v → st.over = true)

/-- What `amount` reports for the value `v` against the limit `most`, after
reading digits (`seen`) or none. -/
def Means (most : Nat) (seen : Bool) (v : Nat) : Amount → Prop
  | .Empty => seen = false
  | .Exceeds => seen = true ∧ most < v
  | .Value x => seen = true ∧ v ≤ most ∧ x.val = v

theorem new_eq (most : U64) :
    http1.numeral.Numeral.new most = ok ⟨most, 0#u64, false, false⟩ :=
  Http1DecoderBody.numeral_new_eq most

theorem new_spec (most : U64) :
    http1.numeral.Numeral.new most ⦃ st =>
      st.most = most ∧ st.seen = false ∧ Holds st 0 ⦄ := by
  rw [new_eq]
  rw [spec_ok]
  refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => ?_⟩
  simp at h

#print axioms new_spec

/-- A digit of `base` is a value below `base`; any other byte gives `base`
or more. -/
theorem digit_spec (x : U8) (base : U64) (hb : base.val = 10 ∨ base.val = 16) :
    http1.numeral.digit x base ⦃ d =>
      (d.val < base.val ↔ isDigitOf base.val x = true) ∧
      (isDigitOf base.val x = true → d.val = valueOf x) ⦄ := by
  have h48 : (core.num.U8.wrapping_sub x 48#u8).val = (x.val + 208) % 256 := by
    rw [core.num.U8.wrapping_sub_val_eq]; simp [U8.size, U8.numBits]
  have h65 : (core.num.U8.wrapping_sub x 65#u8).val = (x.val + 191) % 256 := by
    rw [core.num.U8.wrapping_sub_val_eq]; simp [U8.size, U8.numBits]
  have h97 : (core.num.U8.wrapping_sub x 97#u8).val = (x.val + 159) % 256 := by
    rw [core.num.U8.wrapping_sub_val_eq]; simp [U8.size, U8.numBits]
  have hx : x.val < 256 := by scalar_tac
  unfold http1.numeral.digit
  simp only [lift, bind_ok]
  split_ifs with hd h16 hu hl
  · rw [spec_ok]
    have hd' : (core.num.U8.wrapping_sub x 48#u8).val < 10 := by scalar_tac
    simp only [isDigitOf, valueOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at *
    refine ⟨by omega, fun _ => ?_⟩
    split_ifs <;> omega
  · rw [spec_ok]
    have hd' : ¬ (core.num.U8.wrapping_sub x 48#u8).val < 10 := by scalar_tac
    have h16' : base.val ≠ 16 := by
      intro h
      have he : base = 16#u64 := UScalar.eq_of_val_eq (by simpa using h)
      simp [he] at h16
    simp only [isDigitOf, valueOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at *
    refine ⟨by omega, fun h => by omega⟩
  · have hd' : ¬ (core.num.U8.wrapping_sub x 48#u8).val < 10 := by scalar_tac
    have hb16 : base.val = 16 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h16
      simp [h16]
    have hu' : (core.num.U8.wrapping_sub x 65#u8).val < 6 := by scalar_tac
    have hpre : (core.num.U8.wrapping_sub x 65#u8).val + (10#u8).val ≤ U8.max := by scalar_tac
    step as ⟨d, hdv⟩
    have hxr : 65 ≤ x.val ∧ x.val ≤ 70 := by omega
    have hdx : d.val = x.val - 55 := by omega
    simp only [isDigitOf, valueOf, hb16, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_self_eq_true, true_and]
    refine ⟨by omega, fun _ => ?_⟩
    split_ifs <;> omega
  · have hd' : ¬ (core.num.U8.wrapping_sub x 48#u8).val < 10 := by scalar_tac
    have hb16 : base.val = 16 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h16
      simp [h16]
    have hu' : ¬ (core.num.U8.wrapping_sub x 65#u8).val < 6 := by scalar_tac
    have hl' : (core.num.U8.wrapping_sub x 97#u8).val < 6 := by scalar_tac
    have hpre : (core.num.U8.wrapping_sub x 97#u8).val + (10#u8).val ≤ U8.max := by scalar_tac
    step as ⟨d, hdv⟩
    have hxr : 97 ≤ x.val ∧ x.val ≤ 102 := by omega
    have hdx : d.val = x.val - 87 := by omega
    simp only [isDigitOf, valueOf, hb16, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_self_eq_true, true_and]
    refine ⟨by omega, fun _ => ?_⟩
    split_ifs <;> omega
  · rw [spec_ok]
    have hd' : ¬ (core.num.U8.wrapping_sub x 48#u8).val < 10 := by scalar_tac
    have hb16 : base.val = 16 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h16
      simp [h16]
    have hu' : ¬ (core.num.U8.wrapping_sub x 65#u8).val < 6 := by scalar_tac
    have hl' : ¬ (core.num.U8.wrapping_sub x 97#u8).val < 6 := by scalar_tac
    simp only [isDigitOf, valueOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, hb16] at *
    refine ⟨by simp; omega, fun h => by omega⟩

#print axioms digit_spec

/-- Appending a digit `d` of a positive base `b` to the value `v`: the
state stands for `b * v + d`, and is marked as having seen a digit. -/
theorem push_spec (st : Numeral) (v : Nat) (d b : U64) (hb : 0 < b.val)
    (h : Holds st v) :
    http1.numeral.Numeral.push st d b ⦃ st' => st'.most = st.most ∧
      st'.seen = true ∧ Holds st' (b.val * v + d.val) ⦄ := by
  obtain ⟨hle, hgt⟩ := h
  have hbv : v ≤ b.val * v := Nat.le_mul_of_pos_left v hb
  unfold http1.numeral.Numeral.push
  cases hov : st.over with
  | true =>
    have hv : st.most.val < v := by
      by_contra hc
      have := (hle (by omega)).1
      simp_all
    simp only [↓reduceIte]
    rw [spec_ok]
    refine ⟨rfl, rfl, fun h => ?_, fun _ => rfl⟩
    simp only at h
    omega
  | false =>
    have hv : v ≤ st.most.val := by
      by_contra hc
      have := hgt (by omega)
      simp_all
    have hval := (hle hv).2
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hd
      have hd' : st.most.val < d.val := by scalar_tac
      rw [spec_ok]
      refine ⟨rfl, rfl, fun h => ?_, fun _ => rfl⟩
      simp only at h
      omega
    · rename_i hd
      have hd' : d.val ≤ st.most.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      split
      · rename_i hgt'
        have hlt : (st.most.val - d.val) / b.val < v := by
          have : i1.val < st.value.val := by scalar_tac
          rw [hi1, hi] at this
          omega
        have hmul : st.most.val - d.val < b.val * v := by
          have := (Nat.div_lt_iff_lt_mul hb).mp hlt
          rw [Nat.mul_comm] at this
          exact this
        rw [spec_ok]
        refine ⟨rfl, rfl, fun h => ?_, fun _ => rfl⟩
        simp only at h
        omega
      · rename_i hle'
        have hq' : v ≤ (st.most.val - d.val) / b.val := by
          have : st.value.val ≤ i1.val := by scalar_tac
          rw [hi1, hi] at this
          omega
        have hmul : b.val * v ≤ st.most.val - d.val := by
          have := (Nat.le_div_iff_mul_le hb).mp hq'
          rw [Nat.mul_comm] at this
          exact this
        have hbig : st.most.val ≤ U64.max := by scalar_tac
        have hm1 : st.value.val * b.val ≤ U64.max := by
          rw [hval, Nat.mul_comm]
          omega
        step as ⟨i2, hi2⟩
        have hm2 : i2.val + d.val ≤ U64.max := by
          rw [hi2, hval, Nat.mul_comm]
          omega
        step as ⟨i3, hi3⟩
        refine ⟨fun _ => ⟨rfl, ?_⟩, fun h => ?_⟩
        · simp only
          rw [hi3, hi2, hval, Nat.mul_comm]
        · simp only at h
          omega

#print axioms push_spec

theorem push_over (n : Numeral) (d b : U64) (hs : n.seen = true)
    (ho : n.over = true) : http1.numeral.Numeral.push n d b = ok n := by
  unfold http1.numeral.Numeral.push
  rw [ho]
  simp only [↓reduceIte]
  obtain ⟨most', value, seen, over⟩ := n
  simp_all

/-- The digits of `base` at the front of `l`. -/
abbrev run (base : Nat) (l : List U8) : List U8 := l.takeWhile (isDigitOf base)

theorem digits_stop (st : Numeral) (sl : Slice U8) (base : U64) (taken : Usize) :
    http1.numeral.Numeral.digits_loop st sl base taken false = ok (taken, st) := by
  rw [http1.numeral.Numeral.digits_loop]
  rfl

theorem digits_loop_step (st : Numeral) (sl : Slice U8) (base : U64) (taken : Usize) :
    http1.numeral.Numeral.digits_loop st sl base taken true = (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) sl taken
      match o with
      | none => http1.numeral.Numeral.digits_loop st sl base taken false
      | some byte =>
        let i ← http1.numeral.digit byte base
        let value ← lift (UScalar.cast .U64 i)
        if value < base then
          let self1 ← http1.numeral.Numeral.push st value base
          let taken1 ← taken + 1#usize
          http1.numeral.Numeral.digits_loop self1 sl base taken1 true
        else http1.numeral.Numeral.digits_loop st sl base taken false) := by
  rw [http1.numeral.Numeral.digits_loop]
  simp only [↓reduceIte]
  congr 1

/-- The loop reads exactly the digits of `base` from `taken` on, one push
per digit, and stops at the first other octet or the end. -/
theorem digits_loop_spec (st : Numeral) (v : Nat) (sl : Slice U8) (base : U64)
    (hb : base.val = 10 ∨ base.val = 16) (taken : Usize)
    (ht : taken.val ≤ sl.val.length) (h : Holds st v) :
    http1.numeral.Numeral.digits_loop st sl base taken true ⦃ n st' =>
      n.val = taken.val + (run base.val (sl.val.drop taken.val)).length ∧
      st'.most = st.most ∧
      st'.seen = (st.seen || !(run base.val (sl.val.drop taken.val)).isEmpty) ∧
      Holds st' (fold base.val v (run base.val (sl.val.drop taken.val))) ⦄ := by
  generalize hk : sl.val.length - taken.val = k
  induction k using Nat.strong_induction_on generalizing st v taken with
  | _ k ih =>
    have hmax : sl.val.length ≤ Usize.max := by scalar_tac
    have hbpos : 0 < base.val := by omega
    rw [http1.numeral.Numeral.digits_loop]
    by_cases hlt : taken.val < sl.val.length
    · have hget : sl.val[taken.val]? = some sl.val[taken.val] := by simp [hlt]
      have hdrop : sl.val.drop taken.val = sl.val[taken.val] :: sl.val.drop (taken.val + 1) := by
        simp
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        hget, bind_ok, ↓reduceIte]
      step with digit_spec sl.val[taken.val] base hb as ⟨d, hdlt, hdval⟩
      have hcast : (UScalar.cast .U64 d).val = d.val := U8.cast_U64_val_eq d
      simp only [lift, bind_ok]
      by_cases hdig : isDigitOf base.val sl.val[taken.val] = true
      · have hlt' : (UScalar.cast .U64 d) < base := by
          have := hdlt.mpr hdig
          scalar_tac
        simp only [hlt', ↓reduceIte]
        step with push_spec st v (UScalar.cast .U64 d) base hbpos h as ⟨st1, hm1, hs1, hh1⟩
        step as ⟨t1, ht1⟩
        rw [hcast, hdval hdig] at hh1
        step with ih (sl.val.length - (taken.val + 1)) (by omega)
          st1 (base.val * v + valueOf sl.val[taken.val]) t1 (by omega) hh1 (by omega)
          as ⟨n, st', hn, hm, hs, hh⟩
        rw [ht1] at hn hs hh
        simp only [run] at hn hs hh ⊢
        rw [hdrop, List.takeWhile_cons_of_pos hdig]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hn]
          simp
          omega
        · rw [hm, hm1]
        · rw [hs, hs1]
          simp
        · rw [fold_cons]
          exact hh
      · have hge : ¬ (UScalar.cast .U64 d) < base := by
          have : ¬ d.val < base.val := fun h' => hdig (hdlt.mp h')
          scalar_tac
        simp only [hge, ↓reduceIte, digits_stop]
        rw [spec_ok]
        rw [hdrop]
        simp only [run, List.takeWhile_cons_of_neg hdig]
        simp [fold_nil, h]
    · have hnone : sl.val[taken.val]? = none := by simp; omega
      have hdrop : sl.val.drop taken.val = [] := by simp; omega
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        hnone, bind_ok, ↓reduceIte, digits_stop, spec_ok, hdrop]
      simp [fold_nil, h]

#print axioms digits_loop_spec

theorem digits_spec (st : Numeral) (v : Nat) (sl : Slice U8) (base : U64)
    (hb : base.val = 10 ∨ base.val = 16) (h : Holds st v) :
    http1.numeral.Numeral.digits st sl base ⦃ n st' =>
      n.val = (run base.val sl.val).length ∧ st'.most = st.most ∧
      st'.seen = (st.seen || !(run base.val sl.val).isEmpty) ∧
      Holds st' (fold base.val v (run base.val sl.val)) ⦄ := by
  unfold http1.numeral.Numeral.digits
  step with digits_loop_spec st v sl base hb 0#usize (by simp) h as ⟨n, st', hn, hm, hs, hh⟩
  simp only [List.drop_zero, Nat.zero_add] at hn hs hh
  exact ⟨hn, hm, hs, hh⟩

#print axioms digits_spec

theorem digits_eq (st : Numeral) (sl : Slice U8) (base : U64) :
    http1.numeral.Numeral.digits st sl base =
      http1.numeral.Numeral.digits_loop st sl base 0#usize true := rfl

/-- `decimal` reads the DIGITs at the front of its input. -/
theorem decimal_spec (st : Numeral) (v : Nat) (sl : Slice U8) (h : Holds st v) :
    http1.numeral.Numeral.decimal st sl ⦃ n st' =>
      n.val = (run 10 sl.val).length ∧ st'.most = st.most ∧
      st'.seen = (st.seen || !(run 10 sl.val).isEmpty) ∧
      Holds st' (fold 10 v (run 10 sl.val)) ⦄ := by
  unfold http1.numeral.Numeral.decimal
  exact digits_spec st v sl 10#u64 (Or.inl rfl) h

#print axioms decimal_spec

/-- `hex` reads the HEXDIGs at the front of its input. -/
theorem hex_spec (st : Numeral) (v : Nat) (sl : Slice U8) (h : Holds st v) :
    http1.numeral.Numeral.hex st sl ⦃ n st' =>
      n.val = (run 16 sl.val).length ∧ st'.most = st.most ∧
      st'.seen = (st.seen || !(run 16 sl.val).isEmpty) ∧
      Holds st' (fold 16 v (run 16 sl.val)) ⦄ := by
  unfold http1.numeral.Numeral.hex
  exact digits_spec st v sl 16#u64 (Or.inr rfl) h

#print axioms hex_spec

theorem hex_eq (st : Numeral) (sl : Slice U8) :
    http1.numeral.Numeral.hex st sl = http1.numeral.Numeral.digits st sl 16#u64 := rfl

theorem amount_spec (st : Numeral) (v : Nat) (h : Holds st v) :
    http1.numeral.Numeral.amount st ⦃ a => Means st.most.val st.seen v a ⦄ := by
  obtain ⟨hle, hgt⟩ := h
  unfold http1.numeral.Numeral.amount
  cases hs : st.seen
  · simp [spec_ok, Means]
  · by_cases hv : st.most.val < v
    · simp [spec_ok, Means, hgt hv, hv]
    · have := hle (by omega)
      simp [spec_ok, Means, this.1, this.2]
      omega

#print axioms amount_spec

/-! ## Closing theorems -/

theorem takeWhile_all (p : U8 → Bool) (l : List U8) (h : l.all p = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.takeWhile_cons_of_pos h.1, ih h.2]

theorem run_all (p : U8 → Bool) (l : List U8) :
    (l.takeWhile p).length = l.length ↔ l.all p = true := by
  induction l with
  | nil => simp
  | cons x xs ih => by_cases hx : p x <;> simp [hx, ih]

/-- What a caller makes of a whole Content-Length value read with one
`decimal` call: the amount, when every octet was read as a digit, and
otherwise an invalid value. -/
def parsed (whole : Bool) : Amount → HttpSemantics.ParsedLength
  | .Empty => .invalid
  | .Exceeds => if whole then .exceedsCapacity else .invalid
  | .Value x => if whole then .accepted (some x.val) else .invalid

/-- RFC 9110 8.6: reading a Content-Length value with a limit `most` gives
the shared meaning's exact bounded conversion, `ParseLength (some most)`:
the exact length up to the limit, an explicit capacity refusal beyond it,
and invalid for an empty value or any non-digit. -/
theorem decimal_length (most : U64) (sl : Slice U8) :
    (do let st ← http1.numeral.Numeral.new most
        let (n, st') ← http1.numeral.Numeral.decimal st sl
        let a ← http1.numeral.Numeral.amount st'
        ok (n, a)) ⦃ n a =>
      HttpSemantics.ParseLength (some most.val)
        (match HttpSemantics.decimal sl.val with
         | none => .invalid
         | some k => .value k)
        (parsed (n.val == sl.val.length) a) ⦄ := by
  step with new_spec most as ⟨st, hm0, hs0, hh0⟩
  step with decimal_spec st 0 sl hh0 as ⟨n, st', hn, hm, hs, hh⟩
  step with amount_spec st' _ hh as ⟨a, ha⟩
  rw [hm, hm0] at ha
  rw [hs, hs0, Bool.false_or] at ha
  by_cases hw : n.val = sl.val.length
  · have hall : sl.val.all (isDigitOf 10) = true := (run_all _ _).mp (hn ▸ hw)
    have hrun : run 10 sl.val = sl.val := takeWhile_all _ _ hall
    rw [hrun] at ha
    have hwb : (n.val == sl.val.length) = true := by simp [hw]
    rw [hwb]
    cases hl : sl.val with
    | nil =>
      rw [hl] at ha
      have hdec : HttpSemantics.decimal ([] : List U8) = none := by decide
      simp only [hdec]
      cases a <;> simp_all [Means, parsed, HttpSemantics.ParseLength]
    | cons x xs =>
      rw [hl] at ha hall
      have hdec : HttpSemantics.decimal (x :: xs) = some (fold 10 0 (x :: xs)) :=
        (decimal_iff _ _).mpr ⟨by simp, hall, rfl⟩
      simp only [hdec, HttpSemantics.ParseLength, Option.any_some, decide_eq_true_eq]
      cases a with
      | Empty => simp [Means] at ha
      | Exceeds =>
        simp only [Means] at ha
        simp [parsed, ha.2]
      | Value y =>
        simp only [Means] at ha
        simp [parsed, ha.2.2, Nat.not_lt.mpr ha.2.1]
  · have hwb : (n.val == sl.val.length) = false := by simp [hw]
    rw [hwb]
    have hnot : ¬ sl.val.all (isDigitOf 10) = true := fun h => hw (hn ▸ (run_all _ _).mpr h)
    have hdec : HttpSemantics.decimal sl.val = none := by
      cases hd : HttpSemantics.decimal sl.val with
      | none => rfl
      | some k => exact absurd ((decimal_iff _ _).mp hd).2.1 hnot
    simp only [hdec, HttpSemantics.ParseLength]
    cases a <;> simp [parsed]

#print axioms decimal_length

/-- RFC 9112 7.1: on the octets of a chunk-size line, `hex` reads exactly
the line's leading HEXDIGs; it read some exactly when they form a
`chunk-size = 1*HEXDIG`, and `amount` then gives that size's exact
`hexValue` up to the limit, or that it exceeds the limit. -/
theorem hex_size (most : U64) (s : List UInt8) (sl : Slice U8)
    (hsl : sl.val = Http1Spec.Shared.bytes s) :
    (do let st ← http1.numeral.Numeral.new most
        let (n, st') ← http1.numeral.Numeral.hex st sl
        let a ← http1.numeral.Numeral.amount st'
        ok (n, a)) ⦃ n a =>
      n.val = (s.takeWhile Http1Spec.isHexdig).length ∧
      (n.val ≠ 0 ↔ Http1Spec.repMin 1 Http1Spec.HEXDIG (s.takeWhile Http1Spec.isHexdig)) ∧
      Means most.val (n.val ≠ 0) (Http1Spec.hexValue (s.takeWhile Http1Spec.isHexdig)) a ⦄ := by
  step with new_spec most as ⟨st, hm0, hs0, hh0⟩
  step with hex_spec st 0 sl hh0 as ⟨n, st', hn, hm, hs, hh⟩
  step with amount_spec st' _ hh as ⟨a, ha⟩
  rw [hm, hm0, hs, hs0, Bool.false_or] at ha
  have hrun : run 16 sl.val = Http1Spec.Shared.bytes (s.takeWhile Http1Spec.isHexdig) := by
    rw [hsl]
    exact takeWhile_hex s
  have hlen : n.val = (s.takeWhile Http1Spec.isHexdig).length := by
    rw [hn, hrun]
    simp [Http1Spec.Shared.bytes]
  have hallt : (s.takeWhile Http1Spec.isHexdig).all Http1Spec.isHexdig = true := by
    simp
  have hval : fold 16 0 (run 16 sl.val) = Http1Spec.hexValue (s.takeWhile Http1Spec.isHexdig) := by
    rw [hrun, fold_hex _ 0 hallt]
    rfl
  have hseen : (!(run 16 sl.val).isEmpty) = decide (n.val ≠ 0) := by
    rw [hlen, hrun]
    cases s.takeWhile Http1Spec.isHexdig <;> simp [Http1Spec.Shared.bytes]
  refine ⟨hlen, ?_, ?_⟩
  · rw [hexdigs_iff, hlen]
    constructor
    · intro h
      exact ⟨fun he => h (by simp [he]), hallt⟩
    · intro h he
      exact h.1 (List.eq_nil_of_length_eq_zero he)
  · rw [hval, hseen] at ha
    exact ha

#print axioms hex_size

end Http1Numeral
