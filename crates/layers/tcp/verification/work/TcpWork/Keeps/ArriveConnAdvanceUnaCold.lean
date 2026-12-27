import TcpWork.Explore.Tactic
import TcpLayer.Effect.Arrive.AdvanceUnaCold
import FictionetLayerTcpCounted.congestion_icbrt_loop
import TcpWork.Keeps.ConnConnClearLimitedTransmit
import TcpWork.Calls.AssembleRunsPruneBelow
import TcpWork.Keeps.AssembleRunsPruneBelow
import TcpWork.Keeps.ArriveConnSampleFromAck
import TcpWork.Keeps.ArriveConnEpRoundAck
import TcpWork.Keeps.ArriveConnRecoveryAcked
import TcpWork.Keeps.ArriveConnAdvanceUnaCubic
import TcpWork.Keeps.ArriveConnFinishFastRecovery
import TcpWork.Keeps.ConnConnRefreshColdMask
import FictionetLayerTcpCounted.arrive_Conn_advance_una_cold

/-! # What `arrive.Conn.advance_una_cold` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.note_cubic_limited_ack.keeps {B : Type _} {E : Type _}
    (iR : core.convert.AsRef B (Slice Std.U8)) (iM : core.convert.AsMut B (Slice Std.U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (acked : Std.U64) (out : conn.Conn B E) (cost : Nat)
    (run : (arrive.Conn.note_cubic_limited_ack iR iM eR eM row acked).run = ok (out, cost)) :
    Grows row out 0 0 0 := by
  have step := (arrive.Conn.note_cubic_limited_ack.erase iR iM eR eM row acked out).mpr ⟨cost, run⟩
  rw [TcpEffect.note_cubic_limited_ack_eq] at step
  obtain rfl := (Library.ok_inj step).symm
  exact ⟨le_rfl, le_rfl, le_rfl⟩

theorem arrive.Conn.advance_una_cold.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (una : Std.U64) (ack : Std.U64)
  (acked : Std.U64) (stamps : Option (Std.U32 × Std.U32)) (ece_block : Bool)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.advance_una_cold coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self una ack acked stamps ece_block).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.advance_una_cold at h
  explore_keep h

end fictionet_layer_tcp.Counted
