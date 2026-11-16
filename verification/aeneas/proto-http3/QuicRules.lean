import QuicVarint

open Aeneas Aeneas.Std Result fictionet_proto_http3 fictionet_proto_quic

namespace QuicRules

/-- HTTP frame types forbidden by RFC 9114 section 7.2.8 are rejected;
all other types pass the frame type gate, including unknown types. -/
theorem frame_kind (kind : U64) :
    http3.allowed_kind kind = ok (decide (kind.val ≠ 2 ∧ kind.val ≠ 6 ∧
      kind.val ≠ 8 ∧ kind.val ≠ 9)) := by
  have h2 : (2#64#uscalar : U64).val = 2 := rfl
  have h6 : (6#64#uscalar : U64).val = 6 := rfl
  have h8 : (8#64#uscalar : U64).val = 8 := rfl
  have h9 : (9#64#uscalar : U64).val = 9 := rfl
  unfold http3.allowed_kind
  split <;> simp_all

/-- Reserved identifiers follow RFC 9114 sections 6.2.3 and 7.2.8.
The predicate is total over every machine integer, including values
outside the wire integer range. -/
theorem reserved (value : U64) :
    ∃ result, http3.is_reserved value = ok result ∧
      (result = true ↔ 33 ≤ value.val ∧ value.val ≤ 2 ^ 62 - 1 ∧
        (value.val - 33) % 31 = 0) := by
  unfold http3.is_reserved
  have hm : http3.MAX_VARINT = ok 4611686018427387903#u64 := by
    have h : http3.MAX_VARINT ⦃fun r => r = 4611686018427387903#u64⦄ := by
      unfold http3.MAX_VARINT quic.MAX_VARINT
      step as ⟨v, hv, _⟩
      step as ⟨w, hw, _⟩
      apply Feed.u64_eq
      scalar_tac
    obtain ⟨_, he, rfl⟩ := Feed.ok_of_spec h
    exact he
  simp only [hm, bind_ok]
  split
  · split
    · apply Feed.ok_of_spec
      step as ⟨n, hn, _⟩
      step as ⟨result, hr⟩
      simp_all
    · exact ⟨false, rfl, by scalar_tac⟩
  · exact ⟨false, rfl, by scalar_tac⟩

private theorem sub_some (x y z : U64) (h : U64.checked_sub x y = some z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have hs := U64.checked_sub_bv_spec x y
  rw [h] at hs
  exact ⟨hs.1, hs.2.1⟩

private theorem sub_none (x y : U64) (h : U64.checked_sub x y = none) :
    x.val < y.val := by
  have hs := U64.checked_sub_bv_spec x y
  simpa [h] using hs

/-- The ACK gap rule of RFC 9000 section 19.3.1 is accepted exactly when
neither subtraction underflows. On success the returned lower packet
number accounts for both the gap and the inclusive range length. -/
theorem ack_range (low : U64) (range : quic.AckRange) :
    ∃ result, quic.range_low low range = ok result ∧
      match result with
      | .Ok next => range.gap.value.val + 2 + range.len.value.val ≤ low.val ∧
          next.val + range.gap.value.val + 2 + range.len.value.val = low.val
      | .Err error => error = .Range ∧
          low.val < range.gap.value.val + 2 + range.len.value.val := by
  unfold quic.range_low
  simp only [lift, bind_ok, core.option.Option.and_then,
    quic.range_low.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
    quic.range_low.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]
  cases hgap : U64.checked_sub low range.gap.value with
  | none =>
    have := sub_none _ _ hgap
    exact ⟨.Err .Range, by simp, by simp; omega⟩
  | some afterGap =>
    have hg := sub_some _ _ _ hgap
    cases htwo : U64.checked_sub afterGap 2#u64 with
    | none =>
      have := sub_none _ _ htwo
      refine ⟨.Err .Range, by simp [htwo], ?_⟩
      have : (2#u64).val = 2 := by simp
      simp only [true_and]
      omega
    | some afterTwo =>
      have ht := sub_some _ _ _ htwo
      cases hlen : U64.checked_sub afterTwo range.len.value with
      | none =>
        have := sub_none _ _ hlen
        refine ⟨.Err .Range, by simp [htwo, hlen], ?_⟩
        constructor
        · rfl
        · have : (2#u64).val = 2 := by simp
          omega
      | some next =>
        have hl := sub_some _ _ _ hlen
        refine ⟨.Ok next, by simp [htwo, hlen], ?_⟩
        have : (2#u64).val = 2 := by simp
        constructor <;> omega

end QuicRules
