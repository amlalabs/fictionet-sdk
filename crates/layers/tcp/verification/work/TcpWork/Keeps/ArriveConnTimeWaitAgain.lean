import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_time_wait_again
import TcpWork.Keeps.ConnConnEnterTimeWait

/-! # What `arrive.Conn.time_wait_again` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.time_wait_again.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (flags : Std.U8) (sequence : Std.U32)
  (text : Std.Usize)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.time_wait_again coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self flags sequence text).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.time_wait_again at h
  explore_keep h

end fictionet_layer_tcp.Counted
