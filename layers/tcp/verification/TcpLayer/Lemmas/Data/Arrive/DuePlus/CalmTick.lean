import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.DuePlus.Helpers
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle

/-! # TcpLayerTopDataArriveDuePlus: open-data RowRecords across a calm due tick -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueKeep
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

/-! ## Section 1: Open-data `RowRecords` across every due-tick branch -/

section OpenDueTickPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowRecords` across the calm-tick branch of `Conn::tick` on an open data row. -/
theorem rowRecords_open_calm_tick
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords (runsLaw laws) row inc)
    (openRow : IsOpenDataState row.state)
    (hle_now : row.now.val ≤ now.val)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } }) :
    RowRecords (runsLaw laws) row1 inc := by
  have hnotSs : row1.state ≠ .SynSent := by
    subst hrow1
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact isOpenDataState_ne_synSent openRow
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact isOpenDataState_ne_synSent openRow
  have hnotSr : row1.state ≠ .SynReceived := by
    subst hrow1
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact isOpenDataState_ne_synReceived openRow
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact isOpenDataState_ne_synReceived openRow
  have maskEq0 : row1.cold_mask = row.cold_mask := by
    subst hrow1
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have bufEq0 : row1.send_buffer = row.send_buffer := by
    subst hrow1
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have setEq0 : row1.settings = row.settings := by
    subst hrow1
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have resEq0 : row1.incarnation.resend = row.incarnation.resend := by
    subst hrow1
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have earlyEq0 : row1.early = row.early := by
    subst hrow1
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have rowRec_of : ∀ (stEq : row1.state = row.state) (sendEq : row1.send = row.send)
      (recEq : row1.congestion.recover = row.congestion.recover)
      (limEq : row1.send_cold.limited_sent = row.send_cold.limited_sent)
      (retEq : row1.retrans = row.retrans)
      (karnEq : row1.karn = row.karn) (rttEq : row1.rtt = row.rtt)
      (lastEq : row1.incarnation.last_send = row.incarnation.last_send)
      (kaEq : row1.keep_alive_ms = row.keep_alive_ms)
      (prEq : row1.probes_unanswered = row.probes_unanswered)
      (paEq : row1.probe_answered = row.probe_answered)
      (agEq : row1.agreed = row.agreed) (ecnEq : row1.ecn = row.ecn)
      (chEq : row1.challenge = row.challenge) (pmEq : row1.send_cold.path_mss = row.send_cold.path_mss)
      (lfsEq : row1.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment)
      (cmEq : row1.congestion.mss = row.congestion.mss) (enEq : row1.ends.network = row.ends.network)
      (skEq : row1.sacked = row.sacked) (rcEq : row1.congestion.recovery = row.congestion.recovery)
      (rfinEq : row1.recv.fin = row.recv.fin)
      (hda : TcpEffect.DelayedAck row rowI)
      (hnow1 : row.now.val ≤ row1.now.val)
      (rtEq : row1.timers.retransmit = row.timers.retransmit)
      (cgEq : row1.congestion = row.congestion) (scEq : row1.send_cold = row.send_cold)
      (resEq : row1.incarnation.resend = row.incarnation.resend),
      RowRecords (runsLaw laws) row1 inc := by
    intro stEq sendEq recEq limEq retEq karnEq rttEq lastEq kaEq prEq paEq agEq ecnEq chEq
      pmEq lfsEq cmEq enEq skEq rcEq rfinEq hda hnow1 rtEq cgEq scEq resEq
    have trEq : row1.send_cold.timer_resent_end = row.send_cold.timer_resent_end :=
      congrArg (·.timer_resent_end) scEq
    have hissEq : row1.send.iss = row.send.iss := congrArg (·.iss) sendEq
    have hunaEq : row1.send.una = row.send.una := congrArg (·.una) sendEq
    have hmaxEq : row1.send.max = row.send.max := congrArg (·.max) sendEq
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine old.1.append_quiet
        (iwRow := fun h => by
          iw_same h [stEq, sendEq, cgEq, scEq, maskEq0, bufEq0] (TcpLayerTopRowIwCount.IwLogKept.rfl _))
        (ltRow := fun h => by
          lt_same h [stEq, scEq] (TcpLayerTopRowIwCount.LtLogKept.rfl _))
        (es := []) (fin := congrArg (·.fin) sendEq)
        (roundCold := by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [scEq]; simp)
        (repair := congrArg (·.repair) cgEq)
        (advisedKept := fun _ a s => ⟨by rw [retEq] at a; exact a, by rw [setEq0] at s; exact s⟩)
        (window := by rw [sendEq]) (probeSince := by rw [retEq])
        (rxt := congrArg (·.rxt) scEq) (fun four => stEq ▸ four) hissEq hunaEq hmaxEq
        (congrArg (·.next) sendEq) recEq
        limEq (congrArg (·.retry_since) retEq) (congrArg (·.retransmissions) retEq)
        (congrArg (·.first_handoff) retEq) rfl (by simp) (fun _ h => by cases h)
        (fun h => absurd h hnotSs) rcEq
        (fun k => TcpLayerTopRowRecovery.karnUnsampled_frame k (fun four => stEq ▸ four)
          (congrArg (·.stamps) agEq) (fun _ => karnEq) (Nat.le_of_eq (by rw [hunaEq]))
          (Nat.le_of_eq (by rw [hmaxEq])) rfl (List.append_nil _).symm (fun _ h => nomatch h))
        (fun e => rtoEst_of_same e (fun four => stEq ▸ four) rttEq rfl)
        (fun l => lastSendLe_of_same l (fun four => stEq ▸ four) lastEq rfl)
        (fun o => o.append_quiet (es := []) stEq sendEq rtEq
          (congrArg (·.timer_hold) ecnEq) (congrArg (·.first_handoff) retEq)
          (congrArg (·.probe_since) retEq) rfl (by simp) (fun _ h => by cases h))
        (fun u => u.of_same (fun four => stEq ▸ four) hunaEq hmaxEq
          (congrArg (·.first_handoff) retEq) (congrArg (·.retry_since) retEq) rtEq)
        (fun fc => flightCover_of_same fc (fun four => stEq ▸ four) sendEq lfsEq rfl
          ⟨[], (List.append_nil _).symm⟩)
        trEq
        (fun o => TcpLayerTopRowRecovery.FastGate.append_quiet (es := []) o
          (fun four => stEq ▸ four) (by rw [stEq]) (by rw [sendEq]) (by rw [sendEq]) rcEq
          (by rw [cgEq]) (by rw [cgEq]) (by rw [agEq]) resEq0 (by rw [scEq]) (by rw [scEq])
          (by rw [scEq]) (by rw [scEq]) rfl (by simp) (fun _ h => by cases h)
          (fun h => by rw [maskEq0]; exact h))
    · -- `RowReads row1 inc`
      -- the tick moves the delayed-ACK timer and `ack_owed`; the parts below with no equation
      -- here are listed as changed
      refine TcpLayerTopRowReads.RowReads.frame old.2.1
        ([.timersAck, .ackOwed, .recvUnack, .recvNext, .recvEdge, .recvIrs, .recvColdUrgent,
          .recvColdFin, .opened, .reopenFromTw, .offerTs, .lastAckSent, .sendBuffer] ++
          TcpLayerTopRowReads.unreadParts)
        (by parts_by [stEq, kaEq, prEq, agEq, sendEq, hnow1, scEq, retEq, cgEq, paEq, rfinEq, rtEq, rttEq,
          earlyEq0])
        [.isn, .persist] (by xparts_by [retEq, chEq, scEq, ecnEq, resEq0])
        TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
        TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
      reads_rest
      case syn_sent =>
        exact fun h => absurd h hnotSs
      case syn_timers_quiet =>
        exact synTimersQuiet_of_state ⟨hnotSs, hnotSr⟩
      case unsent_wnd =>
        exact (unsent_of_not (Or.inl hnotSr)).1
      case awaited_syns =>
        exact awaitedSyns_of_not_synRecv hnotSr
      case reopened_settled =>
        exact reopenedSettled_of_not_synRecv hnotSr
      case fin_ack_owed =>
        by_cases hdue : rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
        · rw [ite_eq_left hdue] at hack_s
          exact TcpLayerTopRowReads.finAckOwed_of_owed (by rw [hrow1, hack_s.1])
        · rw [ite_eq_right hdue] at hack_s
          match hda with
          | .kept (ack_owed := ha) (timer := ht) =>
            exact TcpLayerTopRowReads.finAckOwed_of_same old.2.1.fin_ack_owed stEq rfinEq
              (by rw [hrow1, hack_s.2]; exact ht)
              (fun ho => by rw [hrow1, hack_s.1]; exact ha.trans ho)
          | .owedNow (ack_owed := ha) .. =>
            exact TcpLayerTopRowReads.finAckOwed_of_owed (by rw [hrow1, hack_s.1]; exact ha)
      case awaited_fresh =>
        exact awaitedFresh_of_not_synRecv hnotSr
      case closing_no_text =>
        exact closingNoText_of_openData (stEq ▸ openRow)
      case synack_ack =>
        exact synAckAck_of_step old.2.1.synack_ack stEq id hmaxEq hissEq
          (fun ho => by
            split at hack_s
            · rw [hrow1, hack_s.1]
            · rw [hrow1, hack_s.1]; exact hda.owed_mono ho) hunaEq
      case seat_reads =>
        exact seatReads_of_state ⟨hnotSs, hnotSr⟩
      case isn_due_passive =>
        exact isnDuePassive_of_state hnotSr
      case syn_recv_fresh =>
        exact synRecvFresh_of_not_synRecv hnotSr
    · exact old.2.2.1.of_same (RowPathCong.same_state stEq) enEq pmEq cmEq
        (congrArg (·.stamps) agEq) (fun _ => rfl)
    · exact old.2.2.2.of_same_hist (fun four => stEq ▸ four) (by rw [skEq]) (fun _ => rfl)
        hunaEq (Nat.le_of_eq (by rw [hmaxEq])) (by rw [skEq])
        (old.2.2.2.first_owed.frame (es := []) (fun four => stEq ▸ four)
          (fun hf => by
            change row1.incarnation.resend = .First at hf
            change row.incarnation.resend = .First
            rw [← resEq]; exact hf)
          rcEq (by rw [sendEq]) (fun hm => by rw [sendEq] at hm; exact hm)
          (fun _ => by rw [sendEq]) (by rw [scEq]) skEq cmEq rfl (List.append_nil _).symm
          (fun _ hm => nomatch hm) (by rw [List.append_nil]))
  have hdaI : TcpEffect.DelayedAck row rowI :=
    match (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).delayed_ack with
    | .kept (ack_owed := a) (timer := t) => .kept a t
    | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
        (ack_owed := a) (timer := t) => .owedNow e f d a t
  subst hrow1
  rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
  · exact rowRec_of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl hdaI hle_now rfl rfl rfl rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
      exact rowRec_of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl hdaI hle_now rfl rfl rfl rfl

end OpenDueTickPlus

end TcpLayerTopDataArriveDuePlus
