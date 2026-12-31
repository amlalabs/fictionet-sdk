import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.FinAckedIdle
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Data.General.Predicted.AckState
import TcpLayer.Lemmas.Data.Take.Predicted.HostAckState
import TcpLayer.Lemmas.Data.Take.Predicted.Row.TakeWindowReports

/-! # A pure ACK outside ESTABLISHED starts no wait after its window step

`take_window` ran `start_wait`; `after_ack` then keeps what `start_wait` reads, or the ACK took our FIN in CLOSING
or LAST-ACK and nothing is left to send. So the `start_wait` that ends the general path changes nothing on the row
the predicted path writes (`ack_state_waited`). -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataTakePredictedHostAckState

set_option autoImplicit false

namespace TcpLayerTopDataTakePredictedStateAck

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row y w : conn.Conn Bf Rn} {now1 : U64} {seg : arrive.Seg}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {st : arrive.Step} {ack : U64}

/-- `row`'s run of `after_ack`, on a row `y` that `start_wait` leaves alone, answers such a row. -/
theorem ack_state_waited (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (slot : SlotSome mem s at_ row)
    (still : TcpEffect.waitedRow y = y) (fin : y.send.fin = row.send.fin)
    (state : y.state = row.state ∨ y.state = .Established ∨ y.state = .FinWait1)
    (after : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok (st, w))
    (run : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now1 > row.now then now1 else row.now } seg sack sack_len = ok (st, w))
    (lifted : seq.lift_seq row.send.una seg.ack = ok ack) (issued : row.send.iss.val ≤ row.send.una.val)
    (past : row.send.una < ack) (sent : ack ≤ row.send.max) : TcpEffect.waitedRow w = w := by
  have idle (closing : y.state = .Closing ∨ y.state = .LastAck) (acked : TcpEffect.FinAcked y)
      (una : w.send.una = y.send.una) : TcpEffect.waitedRow w = w := by
    obtain ⟨_, finSent, finPast⟩ := acked
    have rowState : row.state = .Closing ∨ row.state = .LastAck := by
      rcases state with same | other | other
      · rwa [same] at closing
      all_goals rw [other] at closing; rcases closing with e | e <;> cases e
    have later : row.now.val ≤ (if now1 > row.now then now1 else row.now).val := by
      split
      · rename_i ahead
        exact Nat.le_of_lt ahead
      · exact Nat.le_refl _
    have wf := TcpLayerTopCloseFrame.slotWf_now laws (config.places (slotRecordId at_ row)) (rows.slot_wf at_ row slot) rfl later
    obtain ⟨text, finGone⟩ := TcpLayerTopCloseArriveFinAcked.fin_acked_idle wf
      (rows.cold_mask_sound at_ row slot) rowState run lifted (.of_advancing issued past sent)
      (fin.symm.trans finSent) (by rw [una]; exact finPast)
    exact TcpEffect.waitedRow_idle text finGone
  cases TcpEffect.after_ack_to_run _ _ _ _ after with
  | unchanged _ => exact still
  | fin_wait_1_idle_on _ _ arm _ idle_ =>
    rw [TcpEffect.arm_fin_wait_2_eq] at arm
    obtain rfl := Library.ok_inj arm
    rw [TcpEffect.arm_idle_eq] at idle_
    obtain rfl := Library.ok_inj idle_
    unfold TcpEffect.armedFinWait2
    split <;> exact waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl
  | fin_wait_1_idle_off _ _ arm _ =>
    rw [TcpEffect.arm_fin_wait_2_eq] at arm
    obtain rfl := Library.ok_inj arm
    unfold TcpEffect.armedFinWait2
    split <;> exact waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl
  | closing acked state enter =>
    obtain ⟨_, enter', -⟩ := TcpLayerTopDataArriveAck.conn_enter_time_wait_spec _ _ _ _ y y.now
    obtain rfl := Library.ok_inj (enter'.symm.trans enter)
    exact idle (.inl state) acked rfl
  | last_ack acked state close =>
    rw [TcpEffect.close_row_eq] at close
    obtain rfl := Library.ok_inj close
    exact idle (.inr state) acked rfl

/-- Owing a segment leaves such a row such a row. -/
theorem owedAfter_waited (still : TcpEffect.waitedRow w = w) (u : U64) :
    TcpEffect.waitedRow (TcpLayerTopDataGeneralPredictedAckState.owedAfter w u) =
      TcpLayerTopDataGeneralPredictedAckState.owedAfter w u := by
  unfold TcpLayerTopDataGeneralPredictedAckState.owedAfter
  split
  · exact waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl
  · exact still

end TcpLayerTopDataTakePredictedStateAck
