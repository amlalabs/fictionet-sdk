module

public import HttpsigProofs.Lemmas.Interface
public import FictionetProtoHttpsig.Groups.sf_Reader_push
public import FictionetProtoHttpsig.Groups.sf_Span_of
import all FictionetProtoHttpsig.Groups.sf_Error
import all FictionetProtoHttpsig.Groups.sf_Reader_push
import all FictionetProtoHttpsig.Groups.sf_Span_of

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- At capacity, the translated insertion returns Capacity and preserves the
    arena and cursor. With room, it updates exactly the next slot. -/
theorem push_capacity (reader : sf.Reader) (nodes : Slice sf.Node) (node : sf.Node) :
    if reader.used.val < nodes.val.length then
      ∃ next out, sf.Reader.push reader nodes node =
          .ok (.Ok reader.used, next, out) ∧
        next.at = reader.at ∧ next.used.val = reader.used.val + 1 ∧
        next.used.val ≤ nodes.val.length ∧ out.val.length = nodes.val.length ∧
        out.val = nodes.val.set reader.used.val node
    else
      sf.Reader.push reader nodes node = .ok (.Err .Capacity, reader, nodes) := by
  by_cases room : reader.used.val < nodes.val.length
  · have within : reader.used < Slice.len nodes := (UScalar.lt_equiv _ _).mpr (by simpa)
    have below : ¬ reader.used ≥ Slice.len nodes := not_le_of_gt within
    obtain ⟨out, written, outEq⟩ :=
      returns (Slice.update_spec nodes reader.used node room)
    have bound := Slice.length_ineq nodes
    obtain ⟨used, inc, usedEq⟩ := returns
      (Usize.add_spec (x := reader.used) (y := 1#usize) (by scalar_tac))
    have nextVal : used.val = reader.used.val + 1 := usedEq
    rw [ite_eq_left room]
    refine ⟨{ reader with used := used }, out, ?_, rfl, nextVal, ?_, ?_, ?_⟩
    · simp [sf.Reader.push, below, written, inc, bind_ok]
    · change used.val ≤ nodes.val.length
      omega
    · simp [outEq]
    · simp [outEq]
  · have full : reader.used ≥ Slice.len nodes :=
      le_of_not_gt (fun h => room (by simpa using (UScalar.lt_equiv _ _).mp h))
    simp [room, sf.Reader.push, full]

/-- The translated single-octet writer updates one slot and advances by one.
    A full buffer and its cursor are preserved on refusal. -/
theorem write_byte_capacity (writer : sf.payload.Writer) (out : Slice U8) (octet : U8) :
    if writer.at.val < out.val.length then
      ∃ next result, sf.payload.Writer.push writer out octet = .ok (.Ok (), next, result) ∧
        next.at.val = writer.at.val + 1 ∧ next.at.val ≤ out.val.length ∧
        result.val.length = out.val.length ∧ result.val = out.val.set writer.at.val octet
    else
      sf.payload.Writer.push writer out octet = .ok (.Err .Capacity, writer, out) := by
  by_cases room : writer.at.val < out.val.length
  · have within : writer.at < Slice.len out := (UScalar.lt_equiv _ _).mpr (by simpa)
    have below : ¬ writer.at ≥ Slice.len out := not_le_of_gt within
    obtain ⟨result, written, outEq⟩ := returns (Slice.update_spec out writer.at octet room)
    have bound := Slice.length_ineq out
    obtain ⟨pos, inc, nextEq⟩ := returns
      (Usize.add_spec (x := writer.at) (y := 1#usize) (by scalar_tac))
    have nextVal : pos.val = writer.at.val + 1 := nextEq
    rw [ite_eq_left room]
    refine ⟨⟨pos⟩, result, ?_, nextVal, ?_, ?_, ?_⟩
    · simp [sf.payload.Writer.push, below, written, inc, bind_ok]
    · change pos.val ≤ out.val.length
      omega
    · simp [outEq]
    · simp [outEq]
  · have full : writer.at ≥ Slice.len out :=
      le_of_not_gt (fun h => room (by simpa using (UScalar.lt_equiv _ _).mp h))
    simp [room, sf.payload.Writer.push, full]

/-- Slice access through a parsed span requires an ordered pair of offsets
    within the input. Every other pair returns a wire-syntax error. -/
theorem span_bounds (span : sf.Span) (input : Slice U8) :
    if span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length then
      ∃ payload, sf.Span.of span input = .ok (.Ok payload) ∧
        payload.val = input.val.slice span.start.val span.end.val ∧
        payload.val.length = span.end.val - span.start.val
    else
      sf.Span.of span input = .ok (.Err .Syntax) := by
  by_cases ends : span.end.val ≤ input.val.length
  · have hEnd : ¬ span.end > Slice.len input := by simpa using ends
    by_cases ordered : span.start.val ≤ span.end.val
    · have hStart : span.start ≤ span.end := by simpa
      have notReversed := not_lt_of_ge hStart
      obtain ⟨payload, run, sliceEq, size⟩ := returns
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          ⟨span.start, span.end⟩ input hStart ends)
      rw [ite_eq_left (And.intro ordered ends)]
      exact ⟨payload, by simp [sf.Span.of, hEnd, notReversed, run, bind_ok], sliceEq, size⟩
    · have reversed : span.start > span.end := by
        exact (UScalar.lt_equiv _ _).mpr (Nat.lt_of_not_ge ordered)
      simp [sf.Span.of, ordered, hEnd, reversed]
  · have pastEnd : span.end > Slice.len input :=
      (UScalar.lt_equiv _ _).mpr (by simpa using Nat.lt_of_not_ge ends)
    simp [sf.Span.of, ends, pastEnd]

end HttpsigInterface
