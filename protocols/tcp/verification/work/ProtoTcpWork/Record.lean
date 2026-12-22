import FictionetProtoTcpCounted.segment_be64_in
import CoreProofs.Lemmas.CountedBound
import ProtoTcpWork.Loops.SegmentSackBlocksLoop
import FictionetProtoTcpCounted.segment_record
import FictionetProtoTcpCounted.segment_sack_blocks_loop

/-! # Work of `segment.sack_blocks` and `segment.record`

`sack_blocks` is one step and its loop's rounds over `[at, end)`; `record`
is one step and the larger of a 16-bit read, a 64-bit read and the SACK
blocks. `record_work_of` states it by the option's length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.sack_blocks_work (summary : segment.Summary) (area : Slice Std.U8)
    («at» : Std.Usize) («end» : Std.Usize) :
    Bounded (segment.sack_blocks summary area «at» «end»)
      (1 + ((«end».val - «at».val) / 8) * (1 + segment.be64_in.cost)) := by
  have loop := segment.sack_blocks_loop_rounds_le
  unfold segment.sack_blocks
  bound_done

theorem segment.record_work (summary : segment.Summary) (kind : Std.U8) (area : Slice Std.U8)
    («at» : Std.Usize) («end» : Std.Usize) :
    Bounded (segment.record summary kind area «at» «end»)
      (2 + segment.be16_in.cost + segment.be64_in.cost +
        ((«end».val - «at».val) / 8) * (1 + segment.be64_in.cost)) := by
  have blocks := segment.sack_blocks_work
  unfold segment.record
  bound_done

/-- `record` of an option of `length` octets at `x`, its body read from
`x + 2` to `x + length`: the SACK blocks it may read are `(length - 2) / 8`. -/
theorem segment.record_work_of (summary : segment.Summary) (kind : Std.U8) (area : Slice Std.U8)
    (x length «at» «end» : Std.Usize) (hat : x + 2#usize = ok «at») (hend : x + length = ok «end») :
    Bounded (segment.record summary kind area «at» «end»)
      (2 + segment.be16_in.cost + segment.be64_in.cost +
        ((length.val - 2) / 8) * (1 + segment.be64_in.cost)) := by
  have e : «end».val - «at».val = length.val - 2 := by
    have := Counted.uscalar_add_ok hat
    have := Counted.uscalar_add_ok hend
    scalar_tac
  have h := segment.record_work summary kind area «at» «end»
  rwa [e] at h

end fictionet_proto_tcp.Counted
