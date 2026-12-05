import Http3Proofs.Lemmas.Common
import QuicProofs.Lemmas.WriterFacts
import QuicProofs.Lemmas.WriterRfc
import CodecMeaning.Emit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Pure definitions and step adapters for QUIC's variable-length integer writer -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.PutInt

/-- The writer holds `n` octets still to write, the top `n` octets of its
`bytes`, which are those of `m`. -/
structure PutAt (p : quic.varint.PutInteger) (n m : Nat) : Prop where
  left : p.left.val = n
  le : n ≤ 8
  lt : m < 256 ^ n
  bytes : p.bytes.val = m * 2 ^ (64 - 8 * n)

/-- One call to an emitter `I` on buffer `out`, with continuation invariant `R`. -/
structure EmitStep {S : Type} (I : fictionet_codec.emit.Emit S) (R : S → Wire.Bytes → Prop)
    (e : S) (W : Wire.Bytes) (out : Slice U8) where
  n : Usize
  done : Bool
  e' : S
  out' : Slice U8
  emitted : I.emit e out = ok ((n, done), e', out')
  len_eq : n.val = min W.length out.val.length
  out_eq : out'.val = W.take n.val ++ out.val.drop n.val
  done_iff : done = true ↔ n.val = W.length
  cont : R e' (W.drop n.val)

theorem emit_step_mk {S : Type} {I : fictionet_codec.emit.Emit S} {R : S → Wire.Bytes → Prop}
    {e : S} {W : Wire.Bytes} {out : Slice U8} (st : EmitStep I R e W out) :
    ∃ (n : Usize) (done : Bool) (e' : S) (out' : Slice U8),
      I.emit e out = ok ((n, done), e', out') ∧
      n.val = min out.val.length W.length ∧
      out'.val = W.take n.val ++ out.val.drop n.val ∧
      (done = true ↔ n.val = W.length) ∧
      R e' (W.drop n.val) := by
  exists st.n, st.done, st.e', st.out'
  refine ⟨st.emitted, st.len_eq.trans (Nat.min_comm _ _), st.out_eq, ?_⟩
  exact ⟨st.done_iff, st.cont⟩

theorem emit_step_of {S : Type} {I : fictionet_codec.emit.Emit S}
    {e : S} {W : Wire.Bytes} (h : CodecMeaning.Writes I e W) (out : Slice U8) :
    Nonempty (EmitStep I (CodecMeaning.Writes I) e W out) := by
  have hs := h.step out
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    n := _
    done := _
    e' := _
    out' := _
    emitted := by assumption
    len_eq := by rwa [Nat.min_comm]
    out_eq := by assumption
    done_iff := by assumption
    cont := by assumption
  }⟩

theorem u8_sat_sub_val (a b : U8) :
    (core.num.U8.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U8.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U8.numBits
  scalar_tac

theorem drop_set_after {α : Type} (l : List α) (i : Nat) (x : α) (k : Nat) (h : i < k) :
    (l.set i x).drop k = l.drop k := by
  induction l generalizing i k with
  | nil => simp
  | cons y l ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => simp
      | succ i => simp only [List.set_cons_succ, List.drop_succ_cons]; exact ih i k (by omega)

/-- The octets of `v` in width `2^k`: the value under the two bits `k`. -/
def encOf (k : Nat) (v : Nat) : Wire.Bytes := beBytes (2 ^ k) (k * 2 ^ (8 * 2 ^ k - 2) + v)

theorem encOf_encodes (k : Fin 4) (v : Nat) (hv : v < 2 ^ (8 * 2 ^ k.val - 2)) :
    Wire.Varint.Encodes v (octs (encOf k.val v)) := by
  refine ⟨k, by simp [encOf], hv, ?_⟩
  rw [value_octs, encOf, beNat_beBytes]
  apply Nat.mod_eq_of_lt
  exact QuicWriterRfc.tag_lt k v hv

theorem shift_bound (x a b : Nat) (h : x < 2 ^ a) (hab : a + b = 64) : x * 2 ^ b < 2 ^ 64 := by
  rw [← hab, pow_add]; exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos b)

theorem shl_val (x : U64) (n : Nat) (y : I32) (hy : IScalar.toNat y = n) (h0 : 0 ≤ y.val)
    (h1 : y.val < 64) (hx : x.val * 2 ^ n < 2 ^ 64) :
    ∃ z : U64, x <<< y = ok z ∧ z.val = x.val * 2 ^ n := by
  obtain ⟨z, hz, hzv, -⟩ := Library.ok_of_spec (U64.ShiftLeft_IScalar_spec x y h0 h1)
  refine ⟨z, hz, ?_⟩
  rw [hzv, hy, Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  simpa [U64.size, U64.numBits] using hx

theorem or_add (v t : Nat) (k : Nat) (hv : v < 2 ^ k) : v ||| t * 2 ^ k = t * 2 ^ k + v := by
  rw [Nat.or_comm, ← Nat.shiftLeft_eq]
  exact (Nat.shiftLeft_add_eq_or_of_lt hv t).symm

end Http3Rfc.PutInt
