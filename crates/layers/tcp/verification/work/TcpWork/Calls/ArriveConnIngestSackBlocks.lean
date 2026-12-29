import TcpWork.Explore.Tactic
import TcpWork.Loops.ArriveConnIngestSackBlocksLoop
import TcpWork.Keeps.ArriveConnIngestSackBlocksLoop
import TcpWork.Keeps.ArriveConnEpRoundCheck
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Calls.AssembleRunsPruneBelow
import TcpWork.Keeps.AssembleRunsPruneBelow
import TcpWork.Calls.OutputConnSkipSacked
import TcpWork.Keeps.OutputConnSkipSacked

/-! # Work of `arrive.Conn.ingest_sack_blocks`

The runs below the acknowledgment dropped, the segment's at most four SACK blocks, each looked for and recorded on the
scoreboard (`ingest_sack_blocks_loop`, each round walking the board's runs,
which grow by at most one a round), then a walk for the first hole at SND.NXT. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The loop at the walk's sizes: at most `4` rounds, the board holding at
most `NS` runs throughout. -/
theorem arrive.Conn.ingest_sack_blocks_loop.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (base mx : Std.U64) (r : assemble.Runs E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspect_new : Bool)
    (limit : Std.Usize) (last una : Std.U64) (covered : Bool) (i : Std.Usize) (learned : Bool)
    (_NE NS _NF _L : Nat) (hlimit : limit.val - i.val ≤ 4) (hruns : r.len.val + 4 ≤ NS) :
    Bounded (arrive.Conn.ingest_sack_blocks_loop i1 i2 base mx r sack inspect_new limit last una covered i
        learned)
      (4 * (11 + 2 * seq.lift_seq.cost + seq.max64.cost + 6 * NS)) :=
  (arrive.Conn.ingest_sack_blocks_loop_rounds_le_of i1 i2 base mx r sack inspect_new limit last una covered
    i learned NS (by omega)).mono (Nat.mul_le_mul_right _ hlimit)

explore_def arrive.Conn.ingest_sack_blocks

theorem arrive.Conn.ingest_sack_blocks.work {B E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : Std.U8) (inspect_new : Bool) (new_una : Std.U64) (NE NS NF L : Nat)
    (hS : self.sacked.len.val + 4 ≤ NS) :
    Bounded (arrive.Conn.ingest_sack_blocks i1 i2 i3 i4 self sack sack_len inspect_new new_una)
      (arrive.Conn.ingest_sack_blocks.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  explore_work h

end fictionet_layer_tcp.Counted
