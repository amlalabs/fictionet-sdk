import Http3Proofs.Lemmas.Common

set_option autoImplicit false

/-! # State invariants for `ReadPair` (RFC 9114 sections 7.1 and 7.2.4)

The translated function effect lemmas for `ReadPair` live in
`Http3Proofs/Effect/ReadPair.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.Pair

/-- One octet to a pair reader. -/
noncomputable abbrev pairByte {T : Type} (PI : http3.Pair T) :=
  http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte PI

/-- Reading the first integer: `p` is its octets so far. -/
structure PairFirst {T : Type} (s : http3.ReadPair T) (p : List U8) : Prop where
  int : IntOn s.integer p
  first : s.first = none
  used : s.used.val = p.length
  done : s.done = false
  out : s.out = none

/-- The first integer `x` took the octets `a` and passed its rule; `q` is the
second integer's octets so far. -/
structure PairSecond {T : Type} (s : http3.ReadPair T) (x : quic.varint.VarInt) (a q : List U8) : Prop where
  int : IntOn s.integer q
  first : s.first = some x
  dec : Wire.Varint.decode (octs a) = some (x.value.val, [])
  width : x.width.val = a.length
  used : s.used.val = a.length + q.length
  done : s.done = false
  out : s.out = none

/-- Outcome of completing the first integer in `ReadPair`. -/
structure FirstIntDone {T : Type} (PI : http3.Pair T) (s' : http3.ReadPair T) (p : List U8) (c : U8) where
  x : quic.varint.VarInt
  dec : Wire.Varint.decode (octs (p ++ [c])) = some (x.value.val, [])
  width : x.width.val = (p ++ [c]).length
  outcome : (PI.first x = ok (.Ok ()) ∧ PairSecond s' x (p ++ [c]) []) ∨
    (∃ e, PI.first x = ok (.Err e) ∧ s'.done = true ∧ s'.out = some (.Err e))

/-- Outcome of completing the second integer in `ReadPair`. -/
structure SecondIntDone {T : Type} (PI : http3.Pair T) (s' : http3.ReadPair T)
    (x : quic.varint.VarInt) (a q : List U8) (c : U8) where
  y : quic.varint.VarInt
  dec : Wire.Varint.decode (octs (q ++ [c])) = some (y.value.val, [])
  width : y.width.val = (q ++ [c]).length
  done : s'.done = true
  used : s'.used.val = a.length + (q ++ [c]).length
  outcome : (PI.second x y = ok (.Ok ()) ∧ ∃ t, PI.of x y = ok t ∧ s'.out = some (.Ok (.Last t))) ∨
    (∃ e, PI.second x y = ok (.Err e) ∧ s'.out = some (.Err e))

theorem dec_length (a : List U8) (v : Nat) (h : Wire.Varint.decode (octs a) = some (v, [])) :
    a.length ≤ 8 := by
  obtain ⟨d⟩ := decode_cases a v [] h
  have := widthOf_le d.head
  cases hr : d.rest with
  | nil => rw [d.list_eq, hr]; simp; have := d.width_eq; omega
  | cons _ _ => have hre := d.rest_eq; rw [hr] at hre; simp at hre

end Http3Rfc.Pair
