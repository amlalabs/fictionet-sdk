import Http1BridgeFieldKnown

/-! # Bridge: `send.rs`, the one-row section of a token list

`send::token_list` reads a value as the one-row section `single_row` makes:
the row's value is the whole value. `single_row_joined` says that section
holds the spec octets of the bytes as its combined value. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc.SendTokenList

/-- The row `send::single_row` makes over `bytes`: its value is all of it. -/
def oneRow (bytes : Slice U8) : http1.lines.Row :=
  { http1.lines.Row.EMPTY with value_end := UScalar.cast .U32 (Slice.len bytes) }

theorem single_row_joined (bytes : Slice U8) (hlen : bytes.val.length < 2 ^ 32) :
    ∃ r, http1.send.single_row bytes = ok r ∧
      Http1Bridge.Field.Joined bytes (Array.to_slice r) 1 (Http1Bridge.sb bytes) := by
  have hl : (Slice.len bytes).val = bytes.val.length := by simp [Slice.len]
  have hc : (UScalar.cast .U32 (Slice.len bytes) : U32).val = bytes.val.length := by
    rw [Http1Bridge.Field.cast_u32_usize _ (by rw [hl]; omega), hl]
  have hvs : (oneRow bytes).value_start.val = 0 := by simp [oneRow, http1.lines.Row.EMPTY]
  have hve : (oneRow bytes).value_end.val = bytes.val.length := hc
  have hnx : (oneRow bytes).next.val = 0 := by simp [oneRow, http1.lines.Row.EMPTY]
  refine ⟨Array.make 1#usize [oneRow bytes], ?_, ?_⟩
  · unfold http1.send.single_row
    simp only [lift, bind_ok, oneRow]
  · unfold Http1Bridge.Field.Joined
    have hv : (Array.to_slice (Array.make 1#usize [oneRow bytes])).val = [oneRow bytes] := rfl
    rw [hv]
    have hseg : Http1Bridge.Field.seg bytes.val (oneRow bytes).value_start.val
        (oneRow bytes).value_end.val = Http1Bridge.sb bytes := by
      rw [hvs, hve, Http1Bridge.Field.seg_eq bytes.val (Nat.zero_le _) (le_of_eq rfl)]
      simp [Http1Bridge.sb]
    have hr : [oneRow bytes][0]? = some (oneRow bytes) := rfl
    have ht : Http1Bridge.Field.Tail bytes.val [oneRow bytes] (oneRow bytes).next.val [] := by
      rw [hnx]
      exact Http1Bridge.Field.Tail.last
    have h := Http1Bridge.Field.Tail.line (j := 0) (t := []) (r := oneRow bytes) hr
      (by rw [hvs, hve]; omega) (by rw [hve]) ht
    rw [hseg, List.append_nil] at h
    exact h

#print axioms single_row_joined

end Http1Rfc.SendTokenList
