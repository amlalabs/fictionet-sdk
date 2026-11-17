module

public import CodecMeaning
public import Proofs

@[expose] public section

/-! # `Uint`: a fixed-width unsigned number

`Uint<N, E, T>` reads a number of `N` bytes in byte order `E` as a `T`.
With `N = 0` or `N > 8` it refuses `Large` at once, taking no byte.
Otherwise, given at least `N` bytes, it takes exactly `N` and gives their
number (`Wire.beNat` for `Be`, `Wire.leNat` for `Le`) when `T` holds it,
and refuses `Large` after the `N` bytes when it does not. With fewer than
`N` bytes it takes them all and wants more; ending then refuses `Cut`,
unless no byte came.

The theorem is stated over the `Number` and `Endian` instances, with only
the laws of what they compute as hypotheses; the closing theorems prove
those laws for codec's instances and give the theorem without hypotheses
for each `Layout` that reads a number. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- A number parser starts with no bytes and no result. -/
theorem uint_new (E T : Type) (N : Usize) :
    parse.Uint.new E T N =
      ok (⟨0#u64, 0#usize, false, none, ()⟩ : parse.Uint E T N) := by
  unfold parse.Uint.new
  rfl

/-- The big-endian byte layout starts its number parser. -/
theorem u8_parser :
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser =
      ok (⟨0#u64, 0#usize, false, none, ()⟩ : parse.Uint parse.Be U8 1#usize) := by
  unfold U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser
  exact uint_new _ _ _

/-- The big-endian word layout starts its number parser. -/
theorem int16_be_parser :
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser
      parse.Be.Insts.Fictionet_codecParseEndian =
      ok (⟨0#u64, 0#usize, false, none, ()⟩ : parse.Uint parse.Be U16 2#usize) := by
  unfold layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser
  exact uint_new _ _ _

theorem int32_be_parser :
    layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.parser
      parse.Be.Insts.Fictionet_codecParseEndian =
      ok (⟨0#u64, 0#usize, false, none, ()⟩ : parse.Uint parse.Be U32 4#usize) := by
  unfold layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.parser
  exact uint_new _ _ _

/-! ## The laws of a byte order and a number type -/

section Laws

variable {E T : Type} (endian : parse.Endian E) (number : parse.Number T)

/-- What a byte order's `push` computes, read with `wire` (`beNat` or
`leNat`): adding byte `b` to the number of the bytes `pre`, of which there
are fewer than eight, gives the number of `pre ++ [b]`, starting from the
number 0 of no bytes. And `push` always returns. -/
structure PushReads (wire : Bytes → Nat) : Prop where
  push : ∀ (pre : Bytes) (so_far : U64) (k : U32) (b : U8), pre.length < 8 →
    k.val = pre.length → so_far.val = wire pre →
    ∃ v, endian.push so_far k b = ok v ∧ v.val = wire (pre ++ [b])
  total : ∀ (so_far : U64) (k : U32) (b : U8), ∃ v, endian.push so_far k b = ok v
  nil : wire [] = 0

/-- What a number type's `MAX`, `narrow` and `wide` compute: `MAX` is
`max`; a value at most `max` narrows to `ofNat` of it, whose `wide` is the
value again. And `narrow` always returns. -/
structure NumberReads (max : Nat) (ofNat : Nat → T) : Prop where
  max_eq : ∃ m : U64, number.MAX = ok m ∧ m.val = max
  narrow : ∀ v : U64, v.val ≤ max → number.narrow v = ok (ofNat v.val)
  wide : ∀ n, n ≤ max → ∃ w : U64, number.wide (ofNat n) = ok w ∧ w.val = n
  total : ∀ v, ∃ t, number.narrow v = ok t

end Laws

/-! ## The generic theorem -/

section Generic

variable {E T : Type} (N : Usize) (endian : parse.Endian E) (number : parse.Number T)

/-- The translated `Uint<N, E, T>`. -/
def uintParser : Parser (parse.Uint E T N) T parse.UintError where
  bytes := parse.Uint.Insts.Fictionet_codecParseBytewise N endian number
  next := parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next
  stop := parse.Uint.Insts.Fictionet_codecParseParseTUintError.end endian number

/-- What a full `Uint` gives for the number `n`: the value, or `Large` when
`T` does not hold it. -/
def uintOut (max : Nat) (ofNat : Nat → T) (n : Nat) :
    core.result.Result (parse.Fed T) parse.UintError :=
  if n ≤ max then .Ok (.Last (ofNat n)) else .Err .Large

/-- What `Uint<N, E, T>` reads, where `wire` is the byte order's number of
the bytes and `T` holds the numbers up to `max`, as `ofNat`. -/
def uintReads (wire : Bytes → Nat) (max : Nat) (ofNat : Nat → T) (l : Bytes) :
    Verdict T parse.UintError :=
  if N.val = 0 ∨ 8 < N.val then .refuse .Large 0
  else if N.val ≤ l.length then
    if wire (l.take N.val) ≤ max then .last (ofNat (wire (l.take N.val))) N.val
    else .refuse .Large N.val
  else .short (if l = [] then .nothing else .refuse .Cut)

theorem uint_full (s : parse.Uint E T N) :
    (uintParser N endian number).full s =
      (s.given || decide (N.val = 0) || decide (8 < N.val)) := by
  apply fullMeaning_of_eq
  simp only [uintParser, parse.Uint.Insts.Fictionet_codecParseBytewise,
    parse.Uint.Insts.Fictionet_codecParseBytewise.full]
  cases s.given
  · by_cases h0 : N = 0#usize
    · simp [h0]
    · have : N.val ≠ 0 := by intro h; apply h0; scalar_tac
      by_cases h8 : 8 < N.val
      · have : N > 8#usize := by scalar_tac
        simp [*]
      · have : ¬ N > 8#usize := by scalar_tac
        simp [*]
  · simp

variable {wire : Bytes → Nat} {max : Nat} {ofNat : Nat → T}

theorem uint_narrow (hn : NumberReads number max ofNat) (v : U64) :
    parse.narrow number v = ok (if v.val ≤ max then some (ofNat v.val) else none) := by
  obtain ⟨m, hm, hmv⟩ := hn.max_eq
  simp only [parse.narrow, hm, bind_ok]
  by_cases h : v.val ≤ max
  · have hle : v ≤ m := by scalar_tac
    simp [hle, h, hn.narrow v h]
  · have hle : ¬ v ≤ m := by scalar_tac
    simp [hle, h]

/-- A `Uint` that has taken the bytes `pre` and is still filling: its
number so far is the number of `pre`. -/
structure UintFilling (wire : Bytes → Nat) (s : parse.Uint E T N) (pre : Bytes) : Prop where
  given : s.given = false
  out : s.out = none
  have_eq : s.have.val = pre.length
  short : pre.length < N.val
  so_far : s.so_far.val = wire pre

/-- One byte into a `Uint` that is still filling: the number so far becomes
the number of the bytes so far, and when the `N`th byte comes the value is
given. -/
theorem uint_step (he : PushReads endian wire) (hn : NumberReads number max ofNat)
    (hN : N.val ≤ 8) (s : parse.Uint E T N) (pre : Bytes) (hs : UintFilling N wire s pre)
    (b : U8) :
    ∃ t, parse.Uint.Insts.Fictionet_codecParseBytewise.byte endian number s b = ok t ∧
      t.so_far.val = wire (pre ++ [b]) ∧ t.have.val = pre.length + 1 ∧
      (t.have.val < N.val → t.given = false ∧ t.out = none) ∧
      (N.val ≤ t.have.val → t.given = true ∧
        t.out = some (uintOut max ofNat (wire (pre ++ [b])))) := by
  have hshort := hs.short
  have hk : (UScalar.cast .U32 s.have).val = pre.length := by
    rw [UScalar.cast_val_eq, hs.have_eq]
    simp only [UScalarTy.numBits]
    omega
  obtain ⟨v, hv, hvv⟩ := he.push pre s.so_far _ b (by omega) hk hs.so_far
  have hsat : (core.num.Usize.saturating_add s.have 1#usize).val = pre.length + 1 := by
    have := usize_sat_add_val s.have 1#usize
    rw [hs.have_eq] at this
    scalar_tac
  have hfull : parse.Uint.Insts.Fictionet_codecParseBytewise.full endian number s = ok false := by
    simp only [parse.Uint.Insts.Fictionet_codecParseBytewise.full, hs.given,
      Bool.false_eq_true, ↓reduceIte]
    have h0 : N ≠ 0#usize := by intro h; rw [h] at hshort; simp at hshort
    have h8 : ¬ N > 8#usize := by scalar_tac
    simp [h0, h8]
  simp only [parse.Uint.Insts.Fictionet_codecParseBytewise.byte, hfull, Bool.false_eq_true,
    ↓reduceIte, bind_ok, lift, hv, uint_narrow number hn]
  by_cases hd : core.num.Usize.saturating_add s.have 1#usize ≥ N
  · have hd' : N.val ≤ pre.length + 1 := by scalar_tac
    simp only [hd, ↓reduceIte]
    by_cases hm : v.val ≤ max
    · simp only [hm, ↓reduceIte]
      refine ⟨_, rfl, hvv, hsat, fun h => by simp only at h; omega, fun _ => ⟨rfl, ?_⟩⟩
      simp [uintOut, ← hvv, hm]
    · simp only [hm, ↓reduceIte]
      refine ⟨_, rfl, hvv, hsat, fun h => by simp only at h; omega, fun _ => ⟨rfl, ?_⟩⟩
      simp [uintOut, ← hvv, hm]
  · have hd' : pre.length + 1 < N.val := by scalar_tac
    simp only [hd, ↓reduceIte]
    exact ⟨_, rfl, hvv, hsat, fun _ => ⟨hs.given, hs.out⟩, fun h => by simp only at h; omega⟩

theorem uint_feed (he : PushReads endian wire) (hn : NumberReads number max ofNat)
    (hN : N.val ≤ 8) (l : Bytes) : ∀ (s : parse.Uint E T N) (pre : Bytes),
    UintFilling N wire s pre →
    if pre.length + l.length < N.val then
      ∃ t, (uintParser N endian number).feed s l = (t, []) ∧ UintFilling N wire t (pre ++ l)
    else
      ∃ t, (uintParser N endian number).feed s l = (t, l.drop (N.val - pre.length)) ∧
        t.given = true ∧
        t.out = some (uintOut max ofNat (wire (pre ++ l.take (N.val - pre.length)))) := by
  induction l with
  | nil =>
    intro s pre hs
    simp only [List.length_nil, Nat.add_zero, hs.short, ↓reduceIte, List.append_nil]
    exact ⟨s, by simp [Parser.feed, feed], hs⟩
  | cons b l ih =>
    intro s pre hs
    have hfull : (uintParser N endian number).full s = false := by
      rw [uint_full, hs.given]
      have := hs.short
      simp only [Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    obtain ⟨t, hb, hts, hta, hopen, hdone⟩ := uint_step N endian number he hn hN s pre hs b
    have hbyte : (uintParser N endian number).byte s b = t := byteMeaning_of_eq _ _ _ _ hb
    have hfeed : (uintParser N endian number).feed s (b :: l) =
        (uintParser N endian number).feed t l := by
      simp only [Parser.feed, feed, hfull, Bool.false_eq_true, ↓reduceIte]
      rw [hbyte]
    have hk : N.val - pre.length = (N.val - pre.length - 1) + 1 := by
      have := hs.short; omega
    by_cases hlast : pre.length + 1 < N.val
    · obtain ⟨hg, ho⟩ := hopen (by rw [hta]; exact hlast)
      have ht : UintFilling N wire t (pre ++ [b]) :=
        ⟨hg, ho, by rw [hta]; simp, by simpa using hlast, hts⟩
      have hi := ih t (pre ++ [b]) ht
      rw [show (pre ++ [b]).length = pre.length + 1 by simp] at hi
      rw [hfeed]
      have hsub : N.val - (pre.length + 1) = N.val - pre.length - 1 := by omega
      have hdrop : (b :: l).drop (N.val - pre.length) = l.drop (N.val - (pre.length + 1)) := by
        rw [hk, List.drop_succ_cons, hsub]
      have htake : pre ++ (b :: l).take (N.val - pre.length) =
          pre ++ [b] ++ l.take (N.val - (pre.length + 1)) := by
        rw [hk, List.take_succ_cons, hsub]
        simp
      by_cases hc : pre.length + 1 + l.length < N.val
      · have hc' : pre.length + (b :: l).length < N.val := by simp; omega
        simp only [hc, hc', ↓reduceIte] at hi ⊢
        simpa using hi
      · have hc' : ¬ pre.length + (b :: l).length < N.val := by simp; omega
        simp only [hc, hc', ↓reduceIte] at hi ⊢
        rw [hdrop, htake]
        exact hi
    · have hN1 : pre.length + 1 = N.val := by have := hs.short; omega
      obtain ⟨hg, ho⟩ := hdone (by rw [hta]; omega)
      have htfull : (uintParser N endian number).full t = true := by rw [uint_full, hg]; rfl
      have hc' : ¬ pre.length + (b :: l).length < N.val := by simp; omega
      simp only [hc', ↓reduceIte]
      rw [hfeed]
      refine ⟨t, ?_, hg, ?_⟩
      · rw [show N.val - pre.length = 1 by omega]
        simp [Parser.feed, feed_full _ _ _ _ htfull]
      · rw [ho, show N.val - pre.length = 1 by omega]
        simp

/-- `Uint<N, E, T>`, from its start, reads `uintReads N wire max ofNat`,
given what its byte order's `push` and its number type compute. -/
theorem uint_reads (he : PushReads endian wire) (hn : NumberReads number max ofNat)
    (s : parse.Uint E T N) (hs : parse.Uint.new E T N = ok s) :
    (uintParser N endian number).ReadsFrom s (uintReads N wire max ofNat) := by
  simp only [parse.Uint.new, ok.injEq] at hs
  subst hs
  refine ⟨Parser.lawfulFrom_of_lawful _ (uint_lawful N endian number he.total
    (by obtain ⟨m, hm, _⟩ := hn.max_eq; exact ⟨m, hm⟩) hn.total) _, fun l => ?_⟩
  by_cases hbad : N.val = 0 ∨ 8 < N.val
  · have hfull : (uintParser N endian number).full
        { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () } =
          true := by
      rw [uint_full]
      rcases hbad with h | h <;> simp [h]
    simp only [uintReads, hbad, ↓reduceIte, Parser.MeetsAt, List.drop_zero]
    refine ⟨Nat.zero_le _, _,
      { so_far := 0#u64, «have» := 0#usize, given := true, out := none, kind := () },
      by simp [Parser.feed, feed_full _ _ _ _ hfull], hfull, ?_⟩
    simp only [uintParser, parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next,
      Bool.false_eq_true, ↓reduceIte]
    rcases hbad with h | h
    · have h0 : N = 0#usize := by scalar_tac
      simp [h0]
    · have h0 : N ≠ 0#usize := by intro h0; rw [h0] at h; simp at h
      have h8 : N > 8#usize := by scalar_tac
      simp [h0, h8]
  · have hN : N.val ≤ 8 := by omega
    have hN0 : N.val ≠ 0 := by omega
    have hstart : UintFilling N wire
        ({ so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () } :
          parse.Uint E T N) [] :=
      ⟨rfl, rfl, by simp, by simp; omega, by rw [he.nil]; rfl⟩
    have hf := uint_feed N endian number he hn hN l _ [] hstart
    simp only [List.length_nil, Nat.zero_add, List.nil_append, Nat.sub_zero] at hf
    by_cases hl : l.length < N.val
    · simp only [hl, ↓reduceIte] at hf
      obtain ⟨t, hft, ht⟩ := hf
      have hnext : (uintParser N endian number).next t = ok (none, t) := by
        have h0 : N ≠ 0#usize := by intro h; apply hN0; rw [h]; rfl
        have h8 : ¬ N > 8#usize := by scalar_tac
        have hg := ht.given
        have ho := ht.out
        rcases t with ⟨so, hv, g, o, k⟩
        simp only at hg ho
        subst hg ho
        simp [uintParser, parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next, h0, h8,
          core.option.Option.take]
      have hshort : ¬ N.val ≤ l.length := by omega
      simp only [uintReads, hbad, hshort, ↓reduceIte, Parser.MeetsAt]
      refine ⟨t, hft, ?_, hnext, ?_⟩
      · rw [uint_full, ht.given]
        simp only [Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      by_cases hnil : l = []
      · subst hnil
        have h0 : t.have = 0#usize := by have := ht.have_eq; scalar_tac
        simp only [↓reduceIte, Parser.Ends, uintParser,
          parse.Uint.Insts.Fictionet_codecParseParseTUintError.end, ht.given, h0,
          Bool.false_eq_true]
        exact ⟨t, t, rfl, hnext⟩
      · have h0 : t.have ≠ 0#usize := by
          intro h; apply hnil; have := ht.have_eq; rw [h] at this; simp at this
          exact this
        simp only [hnil, ↓reduceIte, Parser.Ends, uintParser,
          parse.Uint.Insts.Fictionet_codecParseParseTUintError.end, ht.given, h0,
          Bool.false_eq_true]
        exact ⟨t, rfl⟩
    · simp only [hl, ↓reduceIte] at hf
      obtain ⟨t, hft, hg, ho⟩ := hf
      have hlong : N.val ≤ l.length := by omega
      have hnext : (uintParser N endian number).next t =
          ok (some (uintOut max ofNat (wire (l.take N.val))), { t with out := none }) := by
        simp [uintParser, parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next, hg, ho,
          core.option.Option.take]
      have htf : (uintParser N endian number).full t = true := by rw [uint_full, hg]; rfl
      simp only [uintReads, hbad, hlong, ↓reduceIte]
      by_cases hm : wire (l.take N.val) ≤ max
      · simp only [hm, ↓reduceIte, Parser.MeetsAt]
        refine ⟨hlong, t, { t with out := none }, hft, htf, ?_⟩
        rw [hnext]
        simp [uintOut, hm]
      · simp only [hm, ↓reduceIte, Parser.MeetsAt]
        refine ⟨hlong, t, { t with out := none }, hft, htf, ?_⟩
        rw [hnext]
        simp [uintOut, hm]

end Generic

/-! ## Codec's byte orders and number types -/

section Instances

/-- The `ty` holding `n` modulo its range: `n` itself when `ty` holds it. -/
def uintOf (ty : UScalarTy) (n : Nat) : UScalar ty := ⟨BitVec.ofNat ty.numBits n⟩

theorem u64_size : U64.size = 2 ^ 64 := by
  rw [U64.size_def, U64.numBits_def]
  rfl

theorem uintOf_val (ty : UScalarTy) (n : Nat) : (uintOf ty n).val = n % 2 ^ ty.numBits := by
  show (BitVec.ofNat ty.numBits n).toNat = _
  rw [BitVec.toNat_ofNat]

/-- `Be::push` shifts the number so far up a byte and puts the byte below:
the big-endian number of the bytes so far, which stays below `2^(8·have)`
and so loses nothing to the shift. -/
theorem be_push : PushReads parse.Be.Insts.Fictionet_codecParseEndian beNat := by
  have shift : ∀ so_far : U64, ∃ v : U64, so_far <<< 8#i32 = ok v ∧
      v.val = (so_far.val <<< 8) % 2 ^ 64 := by
    intro so_far
    obtain ⟨v, hv, hvv, _⟩ := ok_of_spec (U64.ShiftLeft_IScalar_spec so_far 8#i32
      (by simp) (by simp))
    exact ⟨v, hv, by rw [hvv, u64_size]; rfl⟩
  refine ⟨?_, ?_, rfl⟩
  · intro pre so_far k b hlen _ hso
    obtain ⟨v, hv, hvv⟩ := shift so_far
    refine ⟨v ||| core.convert.num.FromU64U8.from b,
      by simp [parse.Be.Insts.Fictionet_codecParseEndian.push, hv, lift], ?_⟩
    have hlt : so_far.val < 2 ^ 56 := by
      have := beNat_lt pre
      have h7 : (256 : Nat) ^ pre.length ≤ 256 ^ 7 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (256 : Nat) ^ 7 = 2 ^ 56 := by norm_num
      omega
    have hb := val_lt b
    have hsh : (so_far.val <<< 8) % 2 ^ 64 = so_far.val <<< 8 := by
      apply Nat.mod_eq_of_lt
      rw [Nat.shiftLeft_eq]
      omega
    rw [UScalar.val_or, hvv, hsh, core.convert.num.FromU64U8.from_val_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb), Nat.shiftLeft_eq,
      beNat_append_byte, hso]
  · intro so_far k b
    obtain ⟨v, hv, _⟩ := shift so_far
    exact ⟨v ||| core.convert.num.FromU64U8.from b,
      by simp [parse.Be.Insts.Fictionet_codecParseEndian.push, hv, lift]⟩

/-- `Le::push` puts the byte `have` bytes up, above the number so far: the
little-endian number of the bytes so far. -/
theorem le_push : PushReads parse.Le.Insts.Fictionet_codecParseEndian leNat := by
  have step : ∀ (so_far : U64) (k : U32) (b : U8), k.val < 8 → ∃ v : U64,
      parse.Le.Insts.Fictionet_codecParseEndian.push so_far k b = ok v ∧
      v.val = so_far.val ||| (b.val * 2 ^ (8 * k.val)) := by
    intro so_far k b hk
    obtain ⟨k8, hk8, hk8v⟩ := ok_of_spec (U32.mul_spec (x := k) (y := 8#u32) (by scalar_tac))
    have hb := val_lt b
    obtain ⟨w, hw, hwv, _⟩ := ok_of_spec (U64.ShiftLeft_spec (core.convert.num.FromU64U8.from b)
      k8 (by simp at hk8v; scalar_tac))
    have hkk : k < 8#u32 := by scalar_tac
    refine ⟨so_far ||| w,
      by simp [parse.Le.Insts.Fictionet_codecParseEndian.push, hkk, lift, hk8, hw], ?_⟩
    rw [UScalar.val_or, hwv, core.convert.num.FromU64U8.from_val_eq, Nat.shiftLeft_eq]
    have hk8' : k8.val = 8 * k.val := by simp at hk8v; omega
    rw [hk8']
    congr 1
    apply Nat.mod_eq_of_lt
    have : b.val * 2 ^ (8 * k.val) < 256 * 2 ^ 56 := by
      have h1 : 2 ^ (8 * k.val) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc b.val * 2 ^ (8 * k.val) < 256 * 2 ^ (8 * k.val) :=
            Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
        _ ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_left _ h1
    rw [u64_size]
    omega
  refine ⟨?_, ?_, rfl⟩
  · intro pre so_far k b hlen hk hso
    obtain ⟨v, hv, hvv⟩ := step so_far k b (by omega)
    refine ⟨v, hv, ?_⟩
    have hlt : so_far.val < 2 ^ (8 * k.val) := by
      have := leNat_lt pre
      rw [hk, pow_mul]
      norm_num
      omega
    rw [hvv, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlt,
      Nat.shiftLeft_eq, leNat_append_byte, hso, hk, pow_mul]
    norm_num
    ring
  · intro so_far k b
    by_cases hk : k.val < 8
    · obtain ⟨v, hv, _⟩ := step so_far k b hk
      exact ⟨v, hv⟩
    · have hkk : ¬ k < 8#u32 := by scalar_tac
      exact ⟨so_far, by simp [parse.Le.Insts.Fictionet_codecParseEndian.push, hkk]⟩

/-- A number type of `ty`, whose `MAX` is the largest `ty`, whose `narrow`
keeps the low bits of `ty` and whose `wide` keeps the value. -/
theorem cast_number (ty : UScalarTy) (number : parse.Number (UScalar ty))
    (hmax : ∃ m : U64, number.MAX = ok m ∧ m.val = 2 ^ ty.numBits - 1)
    (hn : ∀ v, ∃ t, number.narrow v = ok t ∧ t.val = v.val % 2 ^ ty.numBits)
    (hw : ∀ x, ∃ w : U64, number.wide x = ok w ∧ w.val = x.val) :
    NumberReads number (2 ^ ty.numBits - 1) (uintOf ty) := by
  have hp : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  refine ⟨hmax, fun v _ => ?_, fun n hle => ?_, fun v => ?_⟩
  · obtain ⟨t, ht, htv⟩ := hn v
    rw [ht]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [htv, uintOf_val]
  · obtain ⟨w, hw, hwv⟩ := hw (uintOf ty n)
    refine ⟨w, hw, ?_⟩
    rw [hwv, uintOf_val]
    exact Nat.mod_eq_of_lt (by omega)
  · obtain ⟨t, ht, _⟩ := hn v
    exact ⟨t, ht⟩

/-- `u8`: `MAX` is 255, `narrow` and `wide` cast. -/
theorem u8_number : NumberReads U8.Insts.Fictionet_codecParseNumber 255 (uintOf .U8) := by
  apply cast_number .U8
  · refine ⟨_, by simp only [U8.Insts.Fictionet_codecParseNumber.MAX]; rfl, ?_⟩
    simp [U8.rMax]
  · intro v
    exact ⟨_, rfl, by simp⟩
  · intro x
    exact ⟨_, rfl, by simp⟩

/-- `u16`: `MAX` is 65535, `narrow` and `wide` cast. -/
theorem u16_number : NumberReads U16.Insts.Fictionet_codecParseNumber 65535 (uintOf .U16) := by
  apply cast_number .U16
  · refine ⟨_, by simp only [U16.Insts.Fictionet_codecParseNumber.MAX]; rfl, ?_⟩
    simp [U16.rMax]
  · intro v
    exact ⟨_, rfl, by simp⟩
  · intro x
    exact ⟨_, rfl, by simp⟩

/-- `u32`: `MAX` is `2^32 - 1`, `narrow` and `wide` cast. -/
theorem u32_number :
    NumberReads U32.Insts.Fictionet_codecParseNumber 4294967295 (uintOf .U32) := by
  apply cast_number .U32
  · refine ⟨_, by simp only [U32.Insts.Fictionet_codecParseNumber.MAX]; rfl, ?_⟩
    simp [U32.rMax]
  · intro v
    exact ⟨_, rfl, by simp⟩
  · intro x
    exact ⟨_, rfl, by simp⟩

/-- `u64`: `MAX` is `2^64 - 1`, `narrow` and `wide` keep the value. -/
theorem u64_number :
    NumberReads U64.Insts.Fictionet_codecParseNumber 18446744073709551615 (uintOf .U64) := by
  apply cast_number .U64
  · refine ⟨_, rfl, ?_⟩
    unfold U64.Insts.Fictionet_codecParseNumber.MAX
    simp [U64.rMax]
  · intro v
    exact ⟨_, rfl, by simp⟩
  · intro x
    exact ⟨_, rfl, rfl⟩

end Instances

/-! ## The layouts that read a number

Each `Layout` codec gives a number type, from the parser it starts with,
reads the number of its width in its byte order. -/

/-- `u8` (`Uint<1, Be, u8>`) reads one byte as its value. -/
theorem u8_reads (s : parse.Uint parse.Be U8 1#usize)
    (hs : U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser = ok s) :
    (layoutParser U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError).ReadsFrom
      s
      (uintReads 1#usize beNat 255 (uintOf .U8)) :=
  uint_reads 1#usize _ _ be_push u8_number s hs

/-- `Int<u16, Be>` reads two bytes as a big-endian `u16`. -/
theorem u16_be_reads (s : parse.Uint parse.Be U16 2#usize)
    (hs : layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser
      parse.Be.Insts.Fictionet_codecParseEndian = ok s) :
    (layoutParser
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Be.Insts.Fictionet_codecParseEndian)).ReadsFrom s
      (uintReads 2#usize beNat 65535 (uintOf .U16)) :=
  uint_reads 2#usize _ _ be_push u16_number s hs

/-- `Int<u16, Le>` reads two bytes as a little-endian `u16`. -/
theorem u16_le_reads (s : parse.Uint parse.Le U16 2#usize)
    (hs : layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser
      parse.Le.Insts.Fictionet_codecParseEndian = ok s) :
    (layoutParser
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Le.Insts.Fictionet_codecParseEndian)).ReadsFrom s
      (uintReads 2#usize leNat 65535 (uintOf .U16)) :=
  uint_reads 2#usize _ _ le_push u16_number s hs

/-- `Int<u32, Be>` reads four bytes as a big-endian `u32`. -/
theorem u32_be_reads (s : parse.Uint parse.Be U32 4#usize)
    (hs : layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.parser
      parse.Be.Insts.Fictionet_codecParseEndian = ok s) :
    (layoutParser
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
        parse.Be.Insts.Fictionet_codecParseEndian)).ReadsFrom s
      (uintReads 4#usize beNat 4294967295 (uintOf .U32)) :=
  uint_reads 4#usize _ _ be_push u32_number s hs

/-- `Int<u32, Le>` reads four bytes as a little-endian `u32`. -/
theorem u32_le_reads (s : parse.Uint parse.Le U32 4#usize)
    (hs : layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.parser
      parse.Le.Insts.Fictionet_codecParseEndian = ok s) :
    (layoutParser
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
        parse.Le.Insts.Fictionet_codecParseEndian)).ReadsFrom s
      (uintReads 4#usize leNat 4294967295 (uintOf .U32)) :=
  uint_reads 4#usize _ _ le_push u32_number s hs

/-- `Int<u64, Be>` reads eight bytes as a big-endian `u64`. -/
theorem u64_be_reads (s : parse.Uint parse.Be U64 8#usize)
    (hs : layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError.parser
      parse.Be.Insts.Fictionet_codecParseEndian = ok s) :
    (layoutParser
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
        parse.Be.Insts.Fictionet_codecParseEndian)).ReadsFrom s
      (uintReads 8#usize beNat 18446744073709551615 (uintOf .U64)) :=
  uint_reads 8#usize _ _ be_push u64_number s hs

/-- `Int<u64, Le>` reads eight bytes as a little-endian `u64`. -/
theorem u64_le_reads (s : parse.Uint parse.Le U64 8#usize)
    (hs : layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError.parser
      parse.Le.Insts.Fictionet_codecParseEndian = ok s) :
    (layoutParser
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
        parse.Le.Insts.Fictionet_codecParseEndian)).ReadsFrom s
      (uintReads 8#usize leNat 18446744073709551615 (uintOf .U64)) :=
  uint_reads 8#usize _ _ le_push u64_number s hs

#print axioms uint_reads
#print axioms u8_reads
#print axioms u16_be_reads
#print axioms u16_le_reads
#print axioms u32_be_reads
#print axioms u32_le_reads
#print axioms u64_be_reads
#print axioms u64_le_reads

section Parts

variable {E T : Type} (N : Usize) (endian : parse.Endian E) (number : parse.Number T)

/-- Ending the input never completes a `Uint` value, for every width, byte
order and number type. -/
theorem uint_no_end_value (wire : Bytes → Nat) (max : Nat) (ofNat : Nat → T) (l : Bytes) :
    (uintReads N wire max ofNat l).NoEndValue := by
  unfold uintReads
  split
  · trivial
  · split
    · split <;> trivial
    · split <;> trivial

/-- `Uint`'s `end` changes nothing, so ending it again is fine, for every
width, byte order and number type. -/
theorem uint_ends_again : (uintParser N endian number).EndsAgain := by
  intro s s2 h
  simp only [uintParser, parse.Uint.Insts.Fictionet_codecParseParseTUintError.end] at h ⊢
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [*]
  · split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp [*]
    · simp at h

/-- `Uint`'s `reset` gives its start state. -/
theorem uint_reset (s : parse.Uint E T N) :
    parse.Uint.Insts.Fictionet_codecParseParseTUintError.reset endian number s =
      parse.Uint.new E T N :=
  rfl

/-- After a number source gives no item, its next call also gives no item. -/
theorem uint_next_none_repeat (s t : parse.Uint E T N)
    (h : (uintParser N endian number).next s = ok (none, t)) :
    (uintParser N endian number).next t = ok (none, t) := by
  have htake {X : Type} (o : Option X) : core.option.Option.take o = (o, none) := rfl
  rcases s with ⟨so, hv, given, out, kind⟩
  simp only [uintParser, parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next,
    htake] at h
  split_ifs at h
  · change ok (out, (⟨so, hv, given, none, kind⟩ : parse.Uint E T N)) =
        ok (none, t) at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨ho, ht⟩ := h
    subst t
    subst out
    simp [uintParser, parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next, *]
  · simp at h
  · simp at h
  · change ok (out, (⟨so, hv, given, none, kind⟩ : parse.Uint E T N)) =
        ok (none, t) at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨ho, ht⟩ := h
    subst t
    subst out
    simp [uintParser, parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next, *]

end Parts

end CodecMeaning

#print axioms CodecMeaning.uint_next_none_repeat
