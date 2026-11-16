import QuicRules

open Aeneas Aeneas.Std Result fictionet_proto_hpack fictionet_proto_qpack

namespace QpackRules

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame.from
  lift bind_ok
  qpack.Prefix.base.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once

@[local step] private theorem lift_total {T : Type} (x : T) :
    lift x ⦃fun r => r = x⦄ := by simp [lift]

@[local step] private theorem ok_or_total {T E : Type} (o : Option T) (e : E) :
    core.option.Option.ok_or o e ⦃fun _ => True⦄ := by
  cases o <;> simp [core.option.Option.ok_or]

@[local step] private theorem branch_total {T E : Type} (r : core.result.Result T E) :
    core.result.Result.Insts.CoreOpsTry.branch r ⦃fun _ => True⦄ := by
  cases r <;> simp

@[local step] private theorem residual_total {T E : Type} (r : core.result.Result Never E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) r ⦃fun _ => True⦄ := by
  cases r with
  | Ok n => cases n
  | Err e => simp

@[local step] private theorem delta_total (o : Option U64) :
    core.option.Option.and_then
      qpack.Prefix.base.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64 o ()
      ⦃fun _ => True⦄ := by
  cases o <;> simp [core.option.Option.and_then]

/-- Prefix construction always returns a value or a protocol error,
including zero capacity and overflowing capacities. RFC 9204 section 4.5.1. -/
theorem prefix_encode_total (base : qpack.Base) (maximum : U64) :
    ∃ result, qpack.Prefix.of base maximum = ok result := by
  have h : qpack.Prefix.of base maximum ⦃fun _ => True⦄ := by
    unfold qpack.Prefix.of
    step*
  obtain ⟨r, he, _⟩ := Feed.ok_of_spec h
  exact ⟨r, he⟩

/-- Prefix decoding has no panic or loop on any inputs.
RFC 9204 sections 4.5.1.1 and 4.5.1.2. -/
theorem prefix_decode_total (p : qpack.Prefix) (maximum inserted : U64) :
    ∃ result, qpack.Prefix.base p maximum inserted = ok result := by
  have h : qpack.Prefix.base p maximum inserted ⦃fun _ => True⦄ := by
    unfold qpack.Prefix.base
    cases p.sign <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> step*
  obtain ⟨r, he, _⟩ := Feed.ok_of_spec h
  exact ⟨r, he⟩

private theorem sub_zero (x : U64) : U64.checked_sub x 0#u64 = some x := by
  have hs := U64.checked_sub_bv_spec x 0#u64
  cases h : U64.checked_sub x 0#u64 with
  | none => simp [h] at hs
  | some y =>
    rw [h] at hs
    have hy : y = x := Feed.u64_eq (by simpa using hs.2.1)
    simp [hy]

private theorem add_zero (x : U64) : U64.checked_add 0#u64 x = some x := by
  have hs := U64.checked_add_bv_spec 0#u64 x
  cases h : U64.checked_add 0#u64 x with
  | none => simp [h] at hs; scalar_tac
  | some y =>
    rw [h] at hs
    have hy : y = x := Feed.u64_eq (by simpa using hs.2.1)
    simp [hy]

/-- With no required insertions, the encoder writes a nonnegative delta
from zero and the decoder recovers the base, even at capacity zero.
RFC 9204 sections 4.5.1.1 and 4.5.1.2. -/
theorem zero_required_roundtrip (base maximum inserted : U64) :
    ∃ p,
      qpack.Prefix.of ⟨0#u64, base⟩ maximum = ok (.Ok p) ∧
      qpack.Prefix.base p maximum inserted = ok (.Ok ⟨0#u64, base⟩) := by
  refine ⟨⟨0#u64, false, base⟩, ?_, ?_⟩
  · simp [qpack.Prefix.of, sub_zero]
  · simp [qpack.Prefix.base, add_zero, core.option.Option.ok_or]

/-- A negative base cannot be decoded when the Required Insert Count is
zero. RFC 9204 section 4.5.1.2 requires rejection. -/
theorem zero_required_negative (delta maximum inserted : U64) :
    qpack.Prefix.base ⟨0#u64, true, delta⟩ maximum inserted = ok (.Err .Base) := by
  have hs := U64.checked_sub_bv_spec 0#u64 delta
  unfold qpack.Prefix.base
  simp only [ite_true, lift, bind_ok, core.option.Option.and_then,
    qpack.Prefix.base.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]
  cases h : U64.checked_sub 0#u64 delta with
  | none => simp [core.option.Option.ok_or]
  | some x =>
    rw [h] at hs
    have hx : x = 0#u64 := Feed.u64_eq (by scalar_tac)
    subst x
    have hz : U64.checked_sub 0#u64 1#u64 = none := by rfl
    simp [hz, core.option.Option.ok_or]

/-- All five QPACK field line representations select the integer prefix
and flags specified by RFC 9204 sections 4.5.2 through 4.5.6. -/
theorem field_prefix (byte : U8) :
    qpack.FieldSection.impl.kind byte = ok (
      if byte.val ≥ 128 then (.Indexed (decide (byte.val % 128 ≥ 64)), 6#u8)
      else if byte.val ≥ 64 then
        (.NameRef (decide (byte.val % 64 ≥ 32)) (decide (byte.val % 32 ≥ 16)), 4#u8)
      else if byte.val ≥ 32 then (.LiteralName (decide (byte.val % 32 ≥ 16)), 3#u8)
      else if byte.val ≥ 16 then (.PostBase, 4#u8)
      else (.PostBaseName (decide (byte.val ≥ 8)), 3#u8)) := by
  unfold qpack.FieldSection.impl.kind
  simp only [lift, bind_ok]
  have bits : ∀ n : Nat, n < 256 →
      ((n &&& 128 != 0) = decide (n ≥ 128)) ∧
      ((n &&& 64 != 0) = decide (n % 128 ≥ 64)) ∧
      ((n &&& 32 != 0) = decide (n % 64 ≥ 32)) ∧
      ((n &&& 16 != 0) = decide (n % 32 ≥ 16)) ∧
      ((n &&& 8 != 0) = decide (n % 16 ≥ 8)) := by decide +kernel
  have bit (mask : U8) : (byte &&& mask != 0#u8) =
      decide (byte.val &&& mask.val ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, UScalar.eq_equiv, UScalar.val_and]
    rfl
  have hb := bits byte.val (by scalar_tac)
  have b128 : (byte &&& 128#u8 != 0#u8) = decide (byte.val ≥ 128) := by
    rw [bit]
    exact hb.1
  have b64 : (byte &&& 64#u8 != 0#u8) = decide (byte.val % 128 ≥ 64) := by
    rw [bit]
    exact hb.2.1
  have b32 : (byte &&& 32#u8 != 0#u8) = decide (byte.val % 64 ≥ 32) := by
    rw [bit]
    exact hb.2.2.1
  have b16 : (byte &&& 16#u8 != 0#u8) = decide (byte.val % 32 ≥ 16) := by
    rw [bit]
    exact hb.2.2.2.1
  have b8 : (byte &&& 8#u8 != 0#u8) = decide (byte.val % 16 ≥ 8) := by
    rw [bit]
    exact hb.2.2.2.2
  simp only [b128, b64, b32, b16, b8, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega

/-- Literal field construction retains both spans and Huffman flags,
and the never indexed bit. RFC 9204 section 4.5.6. -/
theorem literal_spans (state : qpack.FieldSection) (textName value : hpack.Literal)
    (neverIndexed : Bool) (hk : state.kind = .LiteralName neverIndexed)
    (hn : state.name = some textName) :
    qpack.FieldSection.line state value =
      ok (.LiteralWithLiteralName neverIndexed textName value) := by
  simp [qpack.FieldSection.line, hk, hn]

end QpackRules
