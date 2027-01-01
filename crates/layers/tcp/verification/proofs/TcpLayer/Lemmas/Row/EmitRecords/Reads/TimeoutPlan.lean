import TcpLayer.Lemmas.Timers.Plan.AwaitingPlan
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.FirstAtUna
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax

/-! # The segment timeout recovery plans

In timeout recovery a planned segment that uses sequence space starts at SND.NXT, also when the first octet is
owed again, or repairs the path (`timeout_plan_start`). Below SND.MAX it starts next to what the timer sent again
(`timeout_plan_near`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (PlanPathRetry)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The SYN/FIN-masked SYN bit is the SYN bit. -/
theorem syn_and_eq_mask (f : U8) :
    ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = (f &&& arrive.SYN) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_and, UScalar.val_and, UScalar.val_or]
  have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
  have hf : (arrive.FIN : U8).val = 1 := arrive.FIN_val
  rw [hs, hf, Nat.land_assoc, show ((2 : Nat) ||| 1) &&& 2 = 2 from rfl]

theorem syn_and_ne_iff (f : U8) : (f &&& arrive.SYN) ≠ 0#u8 ↔ f.val.testBit 1 = true := by
  rw [← TcpLayerTopTimersRowEmitActive.synMask_testBit, syn_and_eq_mask]
  simp [bne_iff_ne]

/-- In timeout recovery a planned segment that uses sequence space starts at SND.NXT, or repairs the path: with the
first octet owed again SND.NXT is SND.UNA, where `plan_first` starts. -/
theorem timeout_plan_start (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (timeout : row.incarnation.congestion.recovery = .Timeout)
    (occupies : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    s'.built.plan.seq = row.incarnation.send.next ∨ PlanPathRetry row s'.built.plan := by
  have reads := C.hRowsP.reads (inc := inc) C.hslot (by rw [C.hcs_nm]; simp)
  obtain ⟨none | ⟨first, atUna, acked⟩, rxt⟩ := reads.timer_resend_cursor C.hfour timeout
  · exact (C.ready.plan_start none occupies).imp_left (·.1)
  · have slot := C.hRowsP.1.slot_wf at_ row C.hslot
    have live := slot.connected C.hfour
    have board := slot.sack_board
    obtain ⟨source, same, -, planned⟩ := C.ready.plan_source occupies
    have owed : source.incarnation.resend = .First := (congrArg (·.incarnation.resend) same).trans first
    have rxt := rxt acked
    have issUna := live.iss_le_una
    have unaNext := live.una_le_next
    have nextMax := live.next_le_max
    rw [← same] at board issUna unaNext nextMax atUna rxt ⊢
    refine .inl ?_
    rcases TcpLayerTopTimersBurstSent.plan_owed_origin _ _ _ _ source _ (fun _ => issUna)
        (fun _ => issUna.trans unaNext) (fun _ _ => unaNext) (fun _ => nextMax) (fun _ => unaNext.trans nextMax)
        planned occupies with atNext | ⟨-, planned⟩ | ⟨lost, -⟩ | ⟨none, -⟩
    · exact atNext
    · exact (TcpLayerSackRecovery.plan_first_at_una planned board (unaNext.trans nextMax)
        (rxt.trans (Nat.le_of_eq (congrArg UScalar.val atUna)))).trans atUna.symm
    · exact nomatch owed.symm.trans lost
    · exact nomatch owed.symm.trans none

/-- In timeout recovery a planned segment that uses sequence space below SND.MAX starts at most one octet past SND.UNA
or at the end of what the timer sent again: past a gap nothing goes until that segment is acknowledged. -/
theorem timeout_plan_near (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (timeout : row.incarnation.congestion.recovery = .Timeout)
    (occupies : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (below : s'.built.plan.seq.val < row.incarnation.send.max.val) :
    s'.built.plan.seq.val ≤
      max (row.incarnation.send.una.val + 1) row.incarnation.send_cold.timer_resent.end.val := by
  rcases timeout_plan_start C timeout occupies with atNext | repair
  swap
  · have := repair.afterTimeout timeout
    omega
  rw [atNext] at below ⊢
  refine Nat.not_lt.mp fun past => ?_
  have waits := TcpEffect.awaitsResent_iff.mpr ⟨timeout, below, past⟩
  have reads := C.hRowsP.reads (inc := inc) C.hslot (by rw [C.hcs_nm]; simp)
  have issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).iss_le_una
  have resend : row.incarnation.resend = .No := (reads.timer_resend_cursor C.hfour timeout).1.resolve_right fun first => by
    have atUna := congrArg UScalar.val first.2.1
    dsimp only [conn.Conn.send] at atUna
    omega
  have cold : (row.incarnation.cold_mask &&& TcpEffect.planNewColdMask) ≠ 0#u8 :=
    bne_iff_ne.mp (TcpLayerTopTimersBurstSent.textColdTail_of_tx _
      ((C.hRowsP.1.cold_mask_sound at_ row C.hslot).1 (by simp [coldTx, timeout]))).1
  have emptied : row.incarnation.send.fin = .Queued → row.send_buffer.len = 0#usize →
      row.incarnation.send.max.val ≤ row.incarnation.send.una.val + 1 := fun queued empty => by
    have most := C.hRowsP.1.send_max_le_buf at_ row C.hslot C.hfour
    unfold textStart at most
    simp only [conn.Conn.send, queued, empty, show (0#usize).val = 0 from rfl] at most
    omega
  obtain ⟨source, same, -, planned⟩ := C.ready.plan_source occupies
  rw [← same] at waits cold issUna emptied resend atNext
  exact TcpLayerTopTimersPlan.plan_awaiting_resends (row := source) waits cold issUna emptied planned atNext occupies resend

end TcpLayerTopRowEmitRecords
