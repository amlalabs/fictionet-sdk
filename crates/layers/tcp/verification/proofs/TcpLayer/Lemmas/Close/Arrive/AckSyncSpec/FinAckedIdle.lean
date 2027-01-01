import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.SlotWf
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync

/-! # The ACK of our FIN in CLOSING and LAST-ACK leaves nothing to send

The FIN sits right after the text of the send buffer (`ConnectedRowWfWith.fin_sent`), so an ACK past it takes
all the text, and the FIN is not unsent either (`fin_acked_idle`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveAckSyncSpec
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveFinAcked

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : RowPlaces} {matched : Prop} {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {step : arrive.Step} {ack at_ : U64}

/-- Past the ACK of our FIN no text and no FIN is left to send. -/
theorem fin_acked_idle (wf : RowSlotWfWith laws config matched c) (cold : ColdMaskSound c)
    (state : c.state = .Closing ∨ c.state = .LastAck)
    (run : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (step, c2))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack) (inside : TcpEffect.AckInside c ack)
    (sent : c.send.fin = .Sent at_)
    (acked : at_.val < c2.send.una.val) :
    c2.send_buffer.len = 0#usize ∧ TcpEffect.finUnsent c2 = false := by
  have open_ := wf.connected (by rcases state with e | e <;> rw [e] <;> trivial)
  have low := open_.una_le_next
  have high := open_.next_le_max
  have limit := open_.max_lt_limit
  have edge := open_.edge_lt_limit
  have received := open_.next_le_edge
  have fits : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    have := span_of_room open_.send_room
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨_, _, _, run', lifted', -, inRange, -, -, -, -, sendAfter, -⟩ :=
    arrive_ack_with_sync_total_detail_spec _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len
      (by rcases state with e | e <;> simp [e]) cold
      (wf.send_wf (by rcases state with is | is <;> exact LetGo.not_of_state is)) wf.planning wf.sack_board open_.iss_min
      (by have := open_.iss_le_una; omega) open_.iss_le_una (by omega) (by omega) (by omega) (by omega)
      open_.send_shift_le open_.congestion_wf open_.config_valid open_.estimate_bounded fits
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans run')
  obtain rfl := Library.ok_inj (lifted.symm.trans lifted')
  have facts := inRange inside
  have una : c2.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    rw [facts.una_after]
    split <;> rfl
  constructor
  · obtain ⟨-, -, advanced, same⟩ := sendAfter inside
    have fin := open_.fin_sent at_ sent
    refine UScalar.eq_of_val_eq ?_
    rw [una] at acked
    split at acked
    · rename_i advances
      rw [(advanced advances).1, sent]
      rcases Nat.lt_or_ge at_.val c.send.una.val with gone | held
      · rw [fin.2 gone, Nat.zero_sub]
        rfl
      · have ends := fin.1 held
        unfold textStart at ends
        dsimp only
        show _ = 0
        omega
    · rename_i still
      rw [same still]
      exact fin.2 acked
  · have next := (facts.cursor low high).1
    have transition := facts.fin_transition.2 (by simp only [sent]; exact decide_eq_true (una ▸ acked))
    rcases state with closing | last
    · have fin : c2.incarnation.send.fin = .Sent at_ := (transition.2.1 closing).2.2.2.2.2.1.trans sent
      unfold TcpEffect.finUnsent
      rw [fin]
      refine decide_eq_false fun unsent => ?_
      have unsent : c2.send.next.val ≤ at_.val := unsent
      omega
    · exact TcpEffect.finUnsent_none c2 (transition.2.2.1 last).2.2.2.2.2.2.1

end TcpLayerTopCloseArriveFinAcked
