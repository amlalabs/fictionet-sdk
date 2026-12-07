import FictionetLayerIp
import Ip.Spec.HostRules
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.Wire
import Library
import CoreProofs.Lemmas.Loop.Stride

/-! The ingress option scan reads the framed loose and strict source-route kinds.

`source_routed_eq` reads the translated wrapper. The scan proves one
round for `Loop.loopStrideSearch_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpEffect

private theorem wire_drop_index (options : Slice U8) (position : Usize)
    (below : position.val < options.length) :
    ∃ byte, Slice.index_usize options position = ok byte ∧
      (wire options.val).drop position.val =
        UInt8.ofBitVec byte.bv :: (wire options.val).drop (position.val + 1) := by
  obtain ⟨byte, read, value⟩ := Library.ok_of_spec (Slice.index_usize_spec options position below)
  have belowWire : position.val < (wire options.val).length := by rw [wire_length]; exact below
  refine ⟨byte, read, ?_⟩
  rw [List.drop_eq_getElem_cons belowWire]
  congr 1
  simp [wire, value]

private theorem source_routed_loop_eq (options : Slice U8) (bounded : options.length ≤ 40)
    (fuel : Nat) (position : Usize) (fits : options.length - position.val ≤ fuel) :
    v4.source_routed_loop options position =
      ok ((optionList fuel ((wire options.val).drop position.val)).any sourceRoute) := by
  refine Loop.loopStrideSearch_eq (v4.source_routed_loop options) options.length
    (fun fuel index => (optionList fuel ((wire options.val).drop index.val)).any sourceRoute)
    ?_ ?_ fuel position fits
  · intro fuel position past
    have outside : ¬ position < Slice.len options := by scalar_tac
    have empty : (wire options.val).drop position.val = [] := by
      rw [List.drop_eq_nil_iff, wire_length]
      exact past
    rw [v4.source_routed_loop]
    cases fuel <;> simp only [outside, ↓reduceIte, empty, optionList, List.any_nil]
  · intro fuel position below advance
    have within : position < Slice.len options := by scalar_tac
    rw [v4.source_routed_loop]
    simp only [within, ↓reduceIte]
    obtain ⟨kind, readKind, dropKind⟩ := wire_drop_index options position below
    rw [readKind, bind_ok, dropKind]
    have kindValue : (UInt8.ofBitVec kind.bv).toNat = kind.val := rfl
    by_cases stop : kind = 0#u8
    · simp [stop, optionList]
    · have stopValue : (UInt8.ofBitVec kind.bv).toNat ≠ 0 :=
        fun eq => stop (UScalar.eq_of_val_eq (kindValue ▸ eq))
      by_cases nop : kind = 1#u8
      · obtain ⟨next, nextRun, nextValue⟩ :=
          Library.ok_of_spec (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        rw [ite_eq_right stop, ite_eq_left nop, nextRun, bind_ok]
        rw [advance next (by scalar_tac), show next.val = position.val + 1 by scalar_tac]
        rw [nop]; rfl
      · have nopValue : (UInt8.ofBitVec kind.bv).toNat ≠ 1 :=
          fun eq => nop (UScalar.eq_of_val_eq (kindValue ▸ eq))
        obtain ⟨next, nextRun, nextValue⟩ :=
          Library.ok_of_spec (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        simp only [stop, nop, ↓reduceIte, nextRun, bind_ok, optionList, stopValue, nopValue]
        change next.val = position.val + 1 at nextValue
        by_cases last : next >= Slice.len options
        · have empty : (wire options.val).drop (position.val + 1) = [] := by
            rw [List.drop_eq_nil_iff, wire_length, ← nextValue]
            scalar_tac
          simp only [last, ↓reduceIte, empty, List.any_nil]
        · have nextBelow : next.val < options.length := by scalar_tac
          obtain ⟨length, readLength, dropLength⟩ := wire_drop_index options next nextBelow
          rw [← nextValue, dropLength]
          simp only [last, ↓reduceIte]
          have routeValue :
              sourceRoute (UInt8.ofBitVec kind.bv :: UInt8.ofBitVec length.bv ::
                ((wire options.val).drop (next.val + 1)).take ((UInt8.ofBitVec length.bv).toNat - 2)) =
                ((kind = 131#u8) || (kind = 137#u8)) := by
            have codeEq (code : U8) : (kind.val == code.val) = decide (kind = code) := by
              by_cases same : kind = code
              · simp [same]
              · have different : kind.val ≠ code.val := fun eq => same (UScalar.eq_of_val_eq eq)
                simp [same, different]
            change ((kind.val == (131#u8 : U8).val) || (kind.val == (137#u8 : U8).val)) = _
            rw [codeEq, codeEq]
          by_cases route : ((kind = 131#u8) || (kind = 137#u8)) = true
          · simp only [route, ↓reduceIte, List.any_cons, routeValue, Bool.true_or]
          · have misses : ((kind = 131#u8) || (kind = 137#u8)) = false :=
              Bool.eq_false_iff.mpr route
            simp only [misses, Bool.false_eq_true, ↓reduceIte, List.any_cons, routeValue,
              Bool.false_or, readLength, bind_ok, lift]
            let len : Usize := UScalar.cast .Usize length
            let offset := if len < 2#usize then 2#usize else len
            have offsetRun : (if len < 2#usize then ok 2#usize else ok len) = ok offset := by
              unfold offset; split <;> rfl
            have offsetValue : offset.val = 2 + (length.val - 2) := by
              have lenValue : len.val = length.val := U8.cast_Usize_val_eq length
              unfold offset
              split <;> scalar_tac
            have sumFits : position.val + offset.val ≤ Usize.max := by
              have : length.val < 256 := by scalar_tac
              scalar_tac
            obtain ⟨after, afterRun, afterValue⟩ :=
              Library.ok_of_spec (Usize.add_spec (x := position) (y := offset) sumFits)
            change position + offset = ok after at afterRun
            change after.val = position.val + offset.val at afterValue
            rw [show (if UScalar.cast .Usize length < 2#usize then ok 2#usize
                 else ok (UScalar.cast .Usize length)) = ok offset from offsetRun,
              bind_ok, afterRun, bind_ok, advance after (by omega), List.drop_drop]
            have lengthValue : (UInt8.ofBitVec length.bv).toNat = length.val := rfl
            rw [lengthValue, show after.val = next.val + 1 + (length.val - 2) by omega]

/-- The option scan returns whether the validated IPv4 header carries a source route. -/
theorem source_routed_eq (h : fictionet_proto_ip.ipv4.Header) (p : Slice U8)
    (wellFormed : WellFormed4 (wire p.val)) (header : h.header_len.val = v4HeaderLen (wire p.val)) :
    v4.source_routed h p = ok ((options4 (wire p.val)).any sourceRoute) := by
  have first : v4.HEADER.val = 20 := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have lower : 20 ≤ h.header_len.val := by
    have ihl := wellFormed.fields.ihl_ge_5
    rw [header, v4HeaderLen]
    omega
  have upper : h.header_len.val ≤ p.length := by
    change h.header_len.val ≤ p.val.length
    rw [header, v4HeaderLen, ← wire_length p.val]
    exact wellFormed.fields.header_le_total.trans wellFormed.fields.total_le_len
  have headerBound : h.header_len.val ≤ 60 := by
    rw [header, v4HeaderLen]
    have ihl : v4Ihl (wire p.val) < 16 := by unfold v4Ihl; omega
    omega
  change v4.source_routed h p =
    ok ((optionList (v4HeaderLen (wire p.val))
      (((wire p.val).take (v4HeaderLen (wire p.val))).drop 20)).any sourceRoute)
  rw [← header, v4.source_routed]
  by_cases short : h.header_len ≤ v4.HEADER
  · have equal : h.header_len.val = 20 := by scalar_tac
    simp only [short, ↓reduceIte, equal, List.drop_take, Nat.sub_self, List.take_zero,
      optionList, List.any_nil]
  · rw [ite_eq_right short, Slice.index_SliceIndexRangeUsizeSliceInst]
    obtain ⟨options, read, value, length⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := v4.HEADER, «end» := h.header_len } p (by scalar_tac) upper)
    change options.length = h.header_len.val - v4.HEADER.val at length
    rw [first] at length
    have size : options.length ≤ 40 := by omega
    have enough : options.length - (0#usize : Usize).val ≤ h.header_len.val := by omega
    rw [read, bind_ok, source_routed_loop_eq options size h.header_len.val _ enough, value]
    simp only [List.slice, wire_drop, wire_take, first, List.drop_take]
    rfl

end IpEffect
