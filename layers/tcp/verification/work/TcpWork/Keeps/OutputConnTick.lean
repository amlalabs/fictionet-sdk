import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.output_Conn_backoff_waiting_first
import TcpWork.Keeps.ConnConnEndTimeWait
import TcpWork.Keeps.AliveConnDiscardAndClose
import TcpWork.Keeps.AliveConnIdleDue
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.OutputConnRetransmitTimeout

/-! # What `output.Conn.tick` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.tick.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.tick coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold output.Conn.tick at h
  explore_keep h

end fictionet_layer_tcp.Counted
