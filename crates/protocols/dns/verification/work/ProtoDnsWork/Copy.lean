import DnsEncEmitLoop
import DnsEncFlatRData
import FictionetProtoDnsCounted.dns_message_Piece_copy
import ProtoDnsWork.Gives

/-! # The work to copy a piece

Each octet is copied once. -/

open Aeneas Aeneas.Std Result Counted DnsEncEmit

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

theorem get_range_ok {bytes part : Slice U8} {start stop : Usize}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start, «end» := stop } = ok (some part)) :
    start.val ≤ stop.val ∧ stop.val ≤ bytes.length ∧ part.length = stop.val - start.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at run
  split at run
  case isTrue inside =>
    simp only [ok.injEq, Option.some.injEq] at run
    subst run
    refine ⟨inside.1, inside.2, ?_⟩
    simp [Slice.length, List.slice] at inside ⊢
    omega
  · simp at run

/-- A span inside the octets is as long as the piece it stands for. -/
theorem span_ok {span : fictionet_codec.parse.Span} {bytes part : Slice U8} {c : Nat}
    (run : (fictionet_codec.Counted.parse.Span.of span bytes).run = ok (some part, c)) :
    part.length = (pieceOcts bytes (.Bytes span)).length := by
  obtain ⟨_, _, long⟩ := get_range_ok ((fictionet_codec.Counted.parse.Span.of.erase span bytes _).mpr ⟨_, run⟩)
  rw [pieceOcts, DnsEncFlatRData.slice_length _ (by simp [DnsEncWalk.spec, Slice.length] at *; omega), long]

theorem dns_message.copy_part.work (part : Slice U8) (at' : Usize) (out : Slice U8) (written : Usize) :
    Bounded (dns_message.copy_part part at' out written) (part.length + 2) := by
  unfold dns_message.copy_part
  refine .bind_sub .tick (fun _ _ _ => ?_) (by omega)
  iterate 5 refine .bind_lift fun _ _ => ?_
  refine .bind_lift fun found got => ?_
  refine .bind_lift fun _ _ => ?_
  cases found with
  | none => bound_walk
  | some found =>
    have := get_range_ok got
    bound_walk
    all_goals omega

theorem dns_message.copy_fixed.work {N : Usize} (part : Std.Array U8 N) (at' : Usize) (out : Slice U8) (written : Usize) :
    Bounded (dns_message.copy_fixed part at' out written) (N.val + 3) := by
  have whole : ∀ octets, Std.lift part.to_slice = ok octets → octets.length = N.val := by
    intro _ is
    simp only [Std.lift, ok.injEq] at is
    simp [← is]
  unfold dns_message.copy_fixed
  bound_walk
  all_goals grind

theorem dns_message.Piece.copy.work (piece : dns_message.Piece) (bytes : Slice U8) (at' : Usize) (out : Slice U8) (written : Usize) :
    Bounded (dns_message.Piece.copy piece bytes at' out written) ((pieceOcts bytes piece).length + 14) := by
  have header := pieceOcts_len_header bytes
  have question := pieceOcts_len_question bytes
  have record := pieceOcts_len_record bytes
  unfold dns_message.Piece.copy
  bound_walk
  all_goals grind [dns_message.Header.pz_write.cost, fictionet_codec.Counted.parse.Span.of.cost, span_ok]

end fictionet_proto_dns.Counted
