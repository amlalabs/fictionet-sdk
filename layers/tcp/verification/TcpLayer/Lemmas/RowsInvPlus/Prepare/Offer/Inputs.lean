import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.IdleRestart
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Assembly
/-! # TcpLayerTopRowsInvPlusPrepare: OfferRowPlusInputs -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowTickOfferAndPreparePlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `OfferRowInputs` extended with `seatNoHandoff` (`row.isn = .Due → first_handoff = .None`). -/
structure OfferRowPlusInputs (row : conn.Conn Bf Rn) (clk : U64) : Prop
    extends TcpLayerTopTimersOfferRow.OfferRowInputs row clk where
  seatNoHandoff : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss → row.retrans.first_handoff = .None
  seatPassive : TcpLayerTopRowReads.IsnDuePassive row

/-- Assemble `OfferRowPlusInputs` from `TcpTopInvPlus` and `SlotSome`: `rto` from
`DueInv.unacked_rto_armed` when the row owes nothing and from `RowReads.rto_armed`
otherwise (the row's clock is at most the host clock); `seatClean` and
`seatNoHandoff` from `RowReads.seat_reads`, and the send buffer bound from its
`RingWf`. -/
theorem offerRowPlusInputs_of_residual
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (slot : SlotSome mem s i row) :
    OfferRowPlusInputs row (effNow s now) := by
  obtain ⟨cs, _, rowsP, notBefore, due⟩ := H.witness
  have hBuf : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val :=
    TcpLayerTopTimersOfferRowInputs.send_buf_len_le_u64_sub_limit (rowsP.1.slot_wf i row slot).send_ring
  refine
    { rto := fun four hold unaLtMax => by
        cases ho : row.owes
        · exact TcpLayerTopTimersOfferRowInputs.offerRow_rto_of_not_owes mem now H.toRel rowsP.1
            notBefore due slot four ho hold unaLtMax
        · have bounds := (rowsP.1.slot_wf i row slot).connected
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, inc, last, _⟩ := bounds four
          have hnow : row.now.val ≤ (effNow s now).val :=
            Nat.le_trans (H.toRel.clock_inv.row_now_le i row slot)
              (by rw [effNow_val]; exact Nat.le_max_right _ _)
          rcases (rowsP.reads slot last).rto_armed four hold unaLtMax with f | sat
          · exact Or.inr (Or.inl f)
          · exact Or.inr (Or.inr (Nat.le_trans sat (Nat.add_le_add_right hnow _)))
      seatClean := fun hDue hSt hMax => by
        have four : HasFourTuple row.state := by rcases hSt with st | st <;> rw [st] <;> trivial
        have bounds := (rowsP.1.slot_wf i row slot).connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, inc, last, _⟩ := bounds four
        exact ⟨((rowsP.reads slot last).seat_reads hSt hMax hDue).1, fun _ => hBuf⟩
      seatNoHandoff := fun hDue hSt hMax => by
        have four : HasFourTuple row.state := by rcases hSt with st | st <;> rw [st] <;> trivial
        have bounds := (rowsP.1.slot_wf i row slot).connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, inc, last, _⟩ := bounds four
        exact ((rowsP.reads slot last).seat_reads hSt hMax hDue).2.1
      seatPassive := fun hSt hMax hDue => by
        have four : HasFourTuple row.state := by rw [hSt]; trivial
        have bounds := (rowsP.1.slot_wf i row slot).connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, inc, last, _⟩ := bounds four
        exact (rowsP.reads slot last).isn_due_passive hSt hMax hDue }

end RowTickOfferAndPreparePlus

end TcpLayerTopRowsInvPlusPrepare
