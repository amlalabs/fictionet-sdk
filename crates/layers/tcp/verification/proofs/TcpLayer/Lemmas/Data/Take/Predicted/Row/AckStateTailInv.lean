import TcpLayer.Effect.Tcp.TakePredictedStateAckRun
import TcpLayer.Effect.Arrive.ArriveAckWith

/-! # The row `Tcp::take_predicted_state_ack` opens, as `arrive_ack_with` opens it

`TakePredictedStateAckRun` states the row the pure-ACK branch outside ESTABLISHED
hands to `advance_una` as `PredictedOpened`: `ack_of_syn` when it is due, else the
row as it came. On an ACK past SND.UNA that is the row `arrive_ack_with` opens on
the same segment (`ArriveAckWithOpened`), and back:
`predicted_opened_of_arrive`, `arrive_opened_of_predicted`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataTakePredictedStateAckTail

variable {M Bf Rn Rw Ow : Type}

theorem predicted_opened_of_arrive (mem : memory.Memory M Bf Rn Rw Ow)
    {x opened : conn.Conn Bf Rn} {seg : arrive.Seg} {ack : U64}
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false) (hlt : x.incarnation.send.una < ack)
    (h : TcpEffect.ArriveAckWithOpened mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst x seg ack opened) :
    TcpEffect.PredictedOpened mem x seg.seq seg.window ack opened := by
  cases h with
  | ackOfSyn due offered_ok run =>
    rw [TcpEffect.offeredBy_of_no_syn _ _ noSyn] at offered_ok
    exact .ackOfSyn due.1 offered_ok run
  | kept notDue =>
    exact .kept fun due => notDue ⟨due, (TcpLayerArrive.uscalar_lt_iff _ _).mp hlt⟩

theorem arrive_opened_of_predicted (mem : memory.Memory M Bf Rn Rw Ow)
    {x opened : conn.Conn Bf Rn} {seg : arrive.Seg} {seqWire : U32} {window : U16} {ack : U64}
    (hseq : seg.seq = seqWire) (hwin : seg.window = window)
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false) (hlt : x.incarnation.send.una < ack)
    (h : TcpEffect.PredictedOpened mem x seqWire window ack opened) :
    TcpEffect.ArriveAckWithOpened mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst x seg ack opened := by
  subst hseq hwin
  cases h with
  | ackOfSyn due offered_ok run =>
    exact .ackOfSyn ⟨due, (TcpLayerArrive.uscalar_lt_iff _ _).mp hlt⟩
      ((TcpEffect.offeredBy_of_no_syn _ _ noSyn).trans offered_ok) run
  | kept notDue => exact .kept fun due => notDue due.1

end TcpLayerTopDataTakePredictedStateAckTail
