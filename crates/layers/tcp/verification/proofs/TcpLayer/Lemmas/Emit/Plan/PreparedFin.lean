import TcpLayer.Inv.TopInv.RowDefs.SlotWf
import TcpLayer.Lemmas.Emit.Plan.FinPlace
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits

/-! # The FIN of a prepared segment

`prepared_fin_place`: the send window has room for it (`plan_fin_place`).
`iss_lt_una_of_fin_at_una`: at SND.UNA it comes after our SYN was acknowledged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts fin_bit_of_no_syn_fin)

set_option autoImplicit false

namespace TcpLayerTopEmitPlanFinPlace

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {matched : Prop} {row : conn.Conn Bf Rn} {built : output.Built} {len : Usize}

/-- The FIN of a prepared segment has its place in the send window. -/
theorem prepared_fin_place
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (wf : ConnectedRowWfWith laws matched row)
    (unacked : row.state = .SynReceived → row.send.una = row.send.iss)
    (bit : built.plan.flags.val.testBit 0 = true) :
    TcpEffect.FinRoom row.send (built.plan.seq.val + built.plan.text.val) ∧ row.state ≠ .TimeWait := by
  have occupies : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    intro clear
    have := fin_bit_of_no_syn_fin clear
    rw [this] at bit
    cases bit
  obtain ⟨source, same, -, planned⟩ := ready.plan_source (.inr occupies)
  have sameSend : source.incarnation.send = row.incarnation.send := by
    have read := congrArg (fun c : conn.Conn Bf Rn => c.incarnation.send) same
    exact read
  have sameState : source.incarnation.state = row.incarnation.state := by
    have read := congrArg (fun c : conn.Conn Bf Rn => c.incarnation.state) same
    exact read
  have limits := wf.send_window_limit
  have maxLimit := wf.max_lt_limit
  have unaNext := wf.una_le_next
  have nextMax := wf.next_le_max
  have place := plan_fin_place _ _ _ _
    (c := source) ⟨by
      rw [sameSend]
      have := seq.LIMIT_val
      simp only [conn.Conn.send] at limits maxLimit unaNext nextMax
      scalar_tac, by
      rw [sameSend]
      have := seq.LIMIT_val
      simp only [conn.Conn.send] at limits maxLimit unaNext nextMax
      scalar_tac⟩ (by
      rw [sameSend, sameState]
      exact unacked) (by rw [sameSend]; exact nextMax) planned bit
  unfold FinPlace at place
  rw [sameSend] at place
  exact ⟨place, ready.occupied_not_time_wait (.inr occupies)⟩

/-- A FIN alone at SND.UNA comes after our SYN was acknowledged: it sits at SND.NXT past the
ISS, or right after the queued text (`FinOk`, `fin_sent`). -/
theorem iss_lt_una_of_fin_at_una {plan : output.Plan}
    (wf : ConnectedRowWfWith laws matched row) (flags : PlanFlagFacts row plan)
    (finOk : TcpLayerSegmentFin.FinOk row plan) (bit : plan.flags.val.testBit 0 = true)
    (noText : plan.text.val = 0) (atUna : plan.seq.val = row.send.una.val) :
    row.send.iss.val < row.send.una.val := by
  obtain ⟨called, -, -, covers, -⟩ := finOk bit
  have issUna := wf.iss_le_una
  have fromNext : plan.seq = row.incarnation.send.next →
      row.incarnation.send.next ≠ row.incarnation.send.iss → row.send.iss.val < row.send.una.val := by
    intro start notIss
    have value : plan.seq.val = row.incarnation.send.next.val := by rw [start]
    have distinct : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
      fun h => notIss (UScalar.eq_of_val_eq h)
    simp only [conn.Conn.send] at issUna atUna ⊢
    omega
  cases state : row.incarnation.send.fin with
  | None => exact absurd state called
  | Queued =>
    obtain ⟨start, notIss⟩ := flags.fin_queued_at_next bit state
    exact fromNext start notIss
  | Sent finAt =>
    rcases flags.fin_sent_fresh bit finAt state with ends | ⟨start, notIss⟩
    · have placed : row.incarnation.send.una.val ≤ finAt.val →
          finAt.val = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) +
            row.send_buffer.len.val := (wf.fin_sent finAt state).1
      simp only [conn.Conn.send] at atUna ⊢
      have := placed (by omega)
      omega
    · exact fromNext start notIss

end TcpLayerTopEmitPlanFinPlace
