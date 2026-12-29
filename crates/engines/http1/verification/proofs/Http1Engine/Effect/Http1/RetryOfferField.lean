import Http1Engine.Effect.Http1.RetryOfferRows
import Http1BridgeFieldLine

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {H L : Usize} {bd : Bounds} {s t : Scanner} {rs rt : Array Row L} {f : Found}

open CodecMeaning CodecInputProofs Field Http1Spec Http1Spec.Ref fictionet_codec

def width (row : Row) : Nat := row.value_end.val - row.value_start.val

private theorem lineShort (l : Bytes) : (lineValue l).length ≤ l.length := by
  unfold lineValue dropWsLeft
  apply (dropWsRight_length _).trans
  simp only [dropWhile_eq_drop, List.length_drop]
  omega

theorem field (bytes : Slice U8) (row : Row) (order : row.start.val ≤ row.end.val)
    (unused : row.value_end.val = 0) :
    ∃ p, http1.field.field_line bytes row = ok p ∧ width p.2 ≤ row.end.val - row.start.val := by
  by_cases fits : row.end.val ≤ bytes.val.length
  · obtain ⟨out, run, unchanged, recorded⟩ := field_line_spec bytes row order fits
    refine ⟨_, run, ?_⟩
    by_cases good : lineShape row.clean row.bare_cr (seg bytes.val row.start.val row.end.val) = .Field
    · refine (recorded good).elim fun ne values => ?_
      refine values.elim fun vs ends => ?_
      refine ends.elim fun ve spec => ?_
      have bound := lineShort (seg bytes.val row.start.val row.end.val)
      rw [seg_length _ order fits] at bound
      simp [width, spec.1, Field.recorded, spec.2.2.2, bound]
    · simp [width, unchanged good, unused]
  refine ⟨(.Bad, row), ?_, by simp [width, unused]⟩
  unfold http1.field.field_line
  simp only [lift, bind_ok]
  obtain ⟨line, read, val⟩ := part_spec bytes 0#usize (UScalar.cast .Usize row.end)
  rw [cast_usize_u32, range, ite_eq_right (by simp [fits])] at val
  rw [read, bind_ok, at_eq line, bind_ok]
  have noSpace : (decide (at16 line.val (UScalar.cast .Usize row.start).val = UScalar.cast .U16 32#u8) ||
      decide (at16 line.val (UScalar.cast .Usize row.start).val = UScalar.cast .U16 9#u8)) = false := by
    rw [val, at16, List.getElem?_nil]
    decide
  simp only [noSpace, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨tl, tail, tv⟩ := tail_spec line (UScalar.cast .Usize row.start)
  obtain ⟨n, count, nv⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass
    (fun b => isTchar (Http1ChunkLine.specByte b)) Http1ChunkLine.token_spec tl
  have zero : n.val = 0 := by simp [nv, tv, val, CodecInputProofs.cnt]
  have eq : core.num.Usize.wrapping_add (UScalar.cast .Usize row.start) n =
      UScalar.cast .Usize row.start := UScalar.eq_of_val_eq (by
    rw [wadd_val _ _ (by scalar_tac), zero, Nat.add_zero])
  rw [tail, bind_ok, count, bind_ok, ite_eq_left eq]

end Http1EnginePorts.Offer
