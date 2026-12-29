import TcpWork.Keeps.ArriveConnIngestSackBlocksLoop
import TcpWork.Keeps.ArriveConnEpRoundCheck
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.AssembleRunsPruneBelow
import TcpWork.Keeps.OutputConnSkipSacked

/-! # `arrive.Conn.ingest_sack_blocks` adds at most four runs to the scoreboard

A segment carries at most four SACK blocks; each adds at most one run. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.ingest_sack_blocks.keeps {B E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : Std.U8) (inspect_new : Bool) (new_una : Std.U64) (out : Bool × conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.ingest_sack_blocks i1 i2 i3 i4 self sack sack_len inspect_new new_una).run =
      ok (out, c)) :
    Grows self out.2 0 4 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.ingest_sack_blocks at h
  explore_keep h

end fictionet_layer_tcp.Counted
