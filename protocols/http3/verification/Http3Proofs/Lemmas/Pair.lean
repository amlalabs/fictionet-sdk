import Http3Proofs.Lemmas.Common

set_option autoImplicit false

/-! # Two integers in a row: `ReadPair` (RFC 9114 sections 7.1 and 7.2.4)

The reader of a frame header (Type, Length) and of a setting (Identifier,
Value). Each integer is read as `Wire.Varint.decode` reads it, and checked by
the pair's rule (`Pair::first`, `Pair::second`) once its last octet is in.

* `PairFirst s p`: reading the first integer, `p` its octets so far.
* `PairSecond s x a q`: the first integer `x` took the octets `a` and passed
  its rule; `q` is the second integer's octets so far.
* `first_step`, `second_step`: one octet. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.Pair

variable {T : Type} (PI : http3.Pair T)

/-- One octet to a pair reader. -/
noncomputable abbrev pairByte := http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte PI

/-- Reading the first integer: `p` is its octets so far. -/
structure PairFirst (s : http3.ReadPair T) (p : List U8) : Prop where
  int : IntOn s.integer p
  first : s.first = none
  used : s.used.val = p.length
  done : s.done = false
  out : s.out = none

/-- The first integer `x` took the octets `a` and passed its rule; `q` is the
second integer's octets so far. -/
structure PairSecond (s : http3.ReadPair T) (x : quic.varint.VarInt) (a q : List U8) : Prop where
  int : IntOn s.integer q
  first : s.first = some x
  dec : Wire.Varint.decode (octs a) = some (x.value.val, [])
  width : x.width.val = a.length
  used : s.used.val = a.length + q.length
  done : s.done = false
  out : s.out = none

theorem dec_length (a : List U8) (v : Nat) (h : Wire.Varint.decode (octs a) = some (v, [])) :
    a.length ≤ 8 := by
  obtain ⟨b, t, rest, hl, hw, -, hr⟩ := decode_cases a v [] h
  have := widthOf_le b
  cases rest with
  | nil => rw [hl]; simp; omega
  | cons _ _ => simp at hr

theorem new_first : ∃ s, http3.ReadPair.new PI = ok s ∧ PairFirst s [] :=
  ⟨_, by simp only [http3.ReadPair.new, default_eq, bind_ok]; rfl, ⟨empty_on, rfl, rfl, rfl, rfl⟩⟩

theorem reset_first (s : http3.ReadPair T) :
    ∃ s', http3.ReadPair.Insts.Fictionet_codecParseParseTError.reset PI s = ok s' ∧
      PairFirst s' [] := by
  obtain ⟨s', h, hf⟩ := new_first PI
  exact ⟨s', by simp only [http3.ReadPair.Insts.Fictionet_codecParseParseTError.reset, h], hf⟩

theorem full_open (s : http3.ReadPair T) (hd : s.done = false) (ho : s.out = none) :
    http3.ReadPair.Insts.Fictionet_codecParseBytewise.full PI s = ok false := by
  simp [http3.ReadPair.Insts.Fictionet_codecParseBytewise.full, hd, ho,
    core.option.Option.is_some]

theorem byte_done (s : http3.ReadPair T) (hd : s.done = true) (b : U8) :
    pairByte PI s b = ok s := by
  simp [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte,
    http3.ReadPair.Insts.Fictionet_codecParseBytewise.full, hd]

theorem next_eq (s : http3.ReadPair T) :
    http3.ReadPair.Insts.Fictionet_codecMachineSourceResultFedError.next s =
      ok (s.out, { s with out := none }) := rfl

/-- One octet of the first integer: still not whole, or whole and then
checked by the first rule, which passes or refuses it. -/
theorem first_step (s : http3.ReadPair T) (p : List U8) (hs : PairFirst s p) (c : U8)
    (hF : ∀ x, ∃ r, PI.first x = ok r) :
    ∃ s', pairByte PI s c = ok s' ∧
      (PairFirst s' (p ++ [c]) ∨
       ∃ x : quic.varint.VarInt, Wire.Varint.decode (octs (p ++ [c])) = some (x.value.val, []) ∧
         x.width.val = (p ++ [c]).length ∧
         ((PI.first x = ok (.Ok ()) ∧ PairSecond s' x (p ++ [c]) []) ∨
          (∃ e, PI.first x = ok (.Err e) ∧ s'.done = true ∧ s'.out = some (.Err e)))) := by
  have hp := (intOn_short hs.int).2
  obtain ⟨m, hm, hmv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  obtain ⟨i, hi, hn⟩ := int_step s.integer p hs.int c
  have hfull := full_open PI s hs.done hs.out
  rcases hn with ⟨hon, hout⟩ | ⟨v, hout, hdec, hw⟩
  · refine ⟨{ s with integer := { i with out := none }, used := m }, ?_, Or.inl ⟨?_, hs.first,
      by simp [hmv, hs.used], hs.done, hs.out⟩⟩
    · simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_none,
        uncurry_apply_pair]
    · rw [clear_out i hout]; exact hon
  · obtain ⟨r, hr⟩ := hF v
    cases r with
    | Ok u =>
      cases u
      refine ⟨{ s with integer := quic.varint.Integer.EMPTY, first := some v, used := m }, ?_,
        Or.inr ⟨v, hdec, hw, Or.inl ⟨hr, empty_on, rfl, hdec, hw, by simp [hmv, hs.used],
          hs.done, hs.out⟩⟩⟩
      simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_last,
        uncurry_apply_pair, hs.first, hr, reset_eq]
    | Err e =>
      refine ⟨{ s with integer := { i with out := none }, used := m, done := true, out := some (.Err e) },
        ?_, Or.inr ⟨v, hdec, hw, Or.inr ⟨e, hr, rfl, rfl⟩⟩⟩
      simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_last,
        uncurry_apply_pair, hs.first, hr, Library.result_branch_err, Library.result_residual_same]

/-- One octet of the second integer: still not whole, or whole and then
checked by the second rule, which gives the pair or refuses it. -/
theorem second_step (s : http3.ReadPair T) (x : quic.varint.VarInt) (a q : List U8)
    (hs : PairSecond s x a q) (c : U8) (hS : ∀ x y, ∃ r, PI.second x y = ok r)
    (hO : ∀ x y, ∃ t, PI.of x y = ok t) :
    ∃ s', pairByte PI s c = ok s' ∧
      (PairSecond s' x a (q ++ [c]) ∨
       ∃ y : quic.varint.VarInt, Wire.Varint.decode (octs (q ++ [c])) = some (y.value.val, []) ∧
         y.width.val = (q ++ [c]).length ∧ s'.done = true ∧
         s'.used.val = a.length + (q ++ [c]).length ∧
         ((PI.second x y = ok (.Ok ()) ∧ ∃ t, PI.of x y = ok t ∧ s'.out = some (.Ok (.Last t))) ∨
          (∃ e, PI.second x y = ok (.Err e) ∧ s'.out = some (.Err e)))) := by
  have hp := (intOn_short hs.int).2
  have ha := dec_length a _ hs.dec
  obtain ⟨m, hm, hmv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  obtain ⟨i, hi, hn⟩ := int_step s.integer q hs.int c
  have hfull := full_open PI s hs.done hs.out
  rcases hn with ⟨hon, hout⟩ | ⟨v, hout, hdec, hw⟩
  · refine ⟨{ s with integer := { i with out := none }, used := m }, ?_, Or.inl ⟨?_, hs.first,
      hs.dec, hs.width, by simp [hmv, hs.used]; omega, hs.done, hs.out⟩⟩
    · simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_none,
        uncurry_apply_pair]
    · rw [clear_out i hout]; exact hon
  · obtain ⟨r, hr⟩ := hS x v
    cases r with
    | Ok u =>
      cases u
      obtain ⟨t, ht⟩ := hO x v
      refine ⟨{ s with integer := { i with out := none }, used := m, done := true, out := some (.Ok (.Last t)) },
        ?_, Or.inr ⟨v, hdec, hw, rfl, by simp [hmv, hs.used]; omega, Or.inl ⟨hr, t, ht, rfl⟩⟩⟩
      simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_last,
        uncurry_apply_pair, hs.first, hr, ht]
    | Err e =>
      refine ⟨{ s with integer := { i with out := none }, used := m, done := true, out := some (.Err e) },
        ?_, Or.inr ⟨v, hdec, hw, rfl, by simp [hmv, hs.used]; omega, Or.inr ⟨e, hr, rfl⟩⟩⟩
      simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_last,
        uncurry_apply_pair, hs.first, hr, Library.result_branch_err, Library.result_residual_same]

end Http3Rfc.Pair
