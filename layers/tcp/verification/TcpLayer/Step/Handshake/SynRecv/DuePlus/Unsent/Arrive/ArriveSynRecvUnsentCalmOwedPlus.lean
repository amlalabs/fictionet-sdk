import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.SynRecvGoStepSynDischarge
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Inputs
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Selected
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Arrive.SynRecvDueOutcomeOfDeferredR2
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Due
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Quiet
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Steps
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # TcpLayerTopHandshakeSynRecvDuePlus: the unsent arrivals: deferred waiting, deferred R2, held future, paced, calm owed -/

variable {M Bf Rn Rw Ow : Type}

private theorem synRecv_unsent_release_of_due
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s0 cs l)
    (nb : NotBeforeInv deviceMtu mem laws s0 cs l) (due : DueInv deviceMtu mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row) (state : row.state = .SynReceived)
    (maxIss : row.send.max = row.send.iss)
    (wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (retry : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (hold : row.ecn.timer_hold = true) : TickEcnRelease row eff := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have slotInv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows nb due selected
  have noFlight : row.send.una = row.send.max :=
    ((slotInv.syn_una_iss_sync four).1 (.inr state)).trans maxIss.symm
  obtain ⟨_, _, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  have idleFar := (synRecv_unsent_idle_far nb selected matched state noFlight).1
  refine
    { time_wait_not_due := ?_, wake_due := ⟨wake.1, wake.2⟩, user_timeout_not_due := ?_,
      keep_alive_abort_not_due := TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_slot_not_eligible nb selected
        (by simp [TcpEffect.KeepAliveEligible, show row.incarnation.state = .SynReceived from state]),
      retransmit_due := ?_, no_outstanding := ?_, timer_held := hold,
      orphan_not_due := by simp [TcpEffect.isFinWait2Due, TcpEffect.finWait2State, state] }
  · intro tw
    rw [state] at tw
    exact conn.State.noConfusion tw.1
  · rw [idleFar]
    exact fun timeout => (Nat.lt_irrefl _) timeout.2
  · exact retry
  · rw [noFlight]
    exact Nat.lt_irrefl _

/-- A due deferred retry below R2 keeps the selected unsent row and then
takes or offers the arrival using its actual reset queue. -/
theorem arrive_synRecv_unsent_deferred_waiting_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row (effNow s now)))) ∧
        ¬ (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val)) := by
  have clock : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  refine arrive_synRecv_unsent_quiet_tick_plus H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick
    ⟨retry, notPacingOnly, belowR2⟩
  have reached : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val := by rwa [clock]
  have expiry := synRecv_deferred_expiry_of_reached reached notPacingOnly
  have four : HasFourTuple row.state := by rw [state]; trivial
  have empty : row.send.una = row.send.max :=
    ((rows.1.syn_una_iss_sync slot row selected four).1 (.inr state)).trans maxIss.symm
  have noTimeout : ¬ (row.user_timeout_at.val ≤ (effNow s now).val ∧
      row.user_timeout_at.val < seq.FAR.val) := by
    rw [synRecv_unsent_user_timeout_far rows.1 nb selected state empty]
    exact fun timeout => (Nat.lt_irrefl _) timeout.2
  have guard := synRecv_unsent_deferred_retry_guard rows.1 nb selected state maxIss wake expiry noTimeout
  have notR2 : ¬ RtoR2Hit row (effNow s now) := fun hit =>
    belowR2 (by rw [← clock]; exact (synRecv_r2_hit_iff rows.1 selected state).mp hit)
  obtain ⟨out, events, _, afterInv, _, afterRows, afterNb, _, atTick, onTimeTick⟩ :=
    synRecv_unsent_deferred_retry_tick_plus deferred rel reads rows nb due clock0
      selected state maxIss wake tick expiry noTimeout
  have stays := synRecv_unsent_after_deferred_retry rel rows.1 nb due selected state maxIss
    (by rw [clock0]; exact guard) (by rw [clock0]; exact notR2)
    (by rw [clock0]; exact tick) (by rw [clock0]; exact out) afterRows.1 afterNb
  rw [clock0] at stays
  exact ⟨out, events, afterInv, atTick, onTimeTick, stays⟩

/-- A due unsent SYN-RECEIVED retry at R2 uses the actual installed row for the
arrival's second lookup. A deferred origin in the old selected log justifies
control-only handling when the existing reset queue leaves the arrival offered. -/
theorem arrive_synRecv_unsent_deferred_r2_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row clock => TickHeldDeferred row clock ∧ DeferredDeadlineDue row clock)) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row (effNow s now)))) ∧
        3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val) := by
  have effVal : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have prepareAfter {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
      (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h) (positive : 0 < after.owed_len.val) :
      (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now)) :=
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      (effNow s now) kept.toRel positive (prepareTotal (effNow s now) kept)
  have driver := arrive_synRecv_due_selected_plus H prepare prepareAfter
    (fun row => row.send.max.val ≤ row.send.iss.val ∧
      (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
        row.timers.retransmit.val < seq.FAR) ∧
      ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
        (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row (effNow s now)))) ∧
      3 ≤ row.retrans.retransmissions.val ∧
        row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val)
  refine fun proto dg src dst net bytes decoded sy slot row addresses network datagram decode
    unicast syns ignore find selected state ⟨unsent, wake, reached, notPacingOnly, threshold⟩ =>
    driver ?_ proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state ⟨⟨unsent, reached, notPacingOnly, threshold⟩, wake⟩
  intro s0 cs l0 slot row _ _ _ rel reads rows nb due clock selected state wake
    ⟨unsent, reached, notPacingOnly, threshold⟩
  have reached' : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val := by rwa [effVal]
  have expiry := synRecv_deferred_expiry_of_reached reached' notPacingOnly
  have four : HasFourTuple row.state := by rw [state]; trivial
  have maxIss : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have wf := (rows.1.slot_wf slot row selected).connected four
    have iss := wf.iss_le_una
    have next := wf.una_le_next
    have max := wf.next_le_max
    omega
  have empty : row.send.una = row.send.max :=
    ((rows.1.syn_una_iss_sync slot row selected four).1 (.inr state)).trans maxIss.symm
  have noTimeout : ¬ (row.user_timeout_at.val ≤ (effNow s now).val ∧
      row.user_timeout_at.val < seq.FAR.val) := by
    rw [synRecv_unsent_user_timeout_far rows.1 nb selected state empty]
    exact fun timeout => (Nat.lt_irrefl _) timeout.2
  have guard := synRecv_unsent_deferred_retry_guard rows.1 nb selected state maxIss wake expiry noTimeout
  have hit := (synRecv_r2_hit_iff (eff := effNow s now) rows.1 selected state).mpr
    (by rwa [effVal])
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows.1 nb due
    selected
  obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 (effNow s now) inv selected
      (.inl ⟨wake.1, wake.2⟩)
  have nativeTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after) := by
    rwa [clock]
  have result : TickRowOut mem laws config key cookieKey deviceMtu s0 l0 h slot row s0.clock closed after ∧
      TcpLayerTopRowsInvPlusPrepare.TickRowRecordsPlus laws config key cookieKey deviceMtu after cs l0 h
        (slotRecordId slot row) s0.clock ∧
      TcpLayerTopTimersTickDeferredReceipt.DeferredR2Installed mem after slot row s0.clock closed ∧
      row.retrans.first_handoff = .Deferred := by
    rw [← clock] at guard hit
    have receipt := guard.elim
      (fun branch => unheld s0 after cs l0 h slot row closed rel reads rows nb due
        selected branch nativeTick)
      (fun branch => heldExpiry s0 after cs l0 h slot row closed rel reads rows nb due
        selected branch nativeTick)
    exact ⟨receipt.1, receipt.2.1, receipt.2.2.1 hit, receipt.2.2.2⟩
  obtain ⟨out, keep, installed, marker⟩ := result
  obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := out
  rw [clock] at installed
  obtain ⟨current, occupied, outcome, proc⟩ := synRecv_due_outcome_of_deferred_r2 installed
  obtain ⟨events, kept, atTick, _, cs', afterReads, afterPlus, afterNB, afterDue, _, timed⟩ := keep
  have afterInv : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l0 ++ events) h :=
    ⟨kept.kept, kept.clock_inv, kept.host_queue,
      ⟨cs', afterReads, afterPlus, afterNB, afterDue⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
  rw [clock] at atTick timed
  exact ⟨closed, after, current, events, cs', tick, frame, occupied, afterInv, afterReads,
    afterPlus, afterNB, afterDue, atTick, timed, outcome, .inr ⟨empty, marker⟩, proc⟩

/-- An unsent SYN-RECEIVED arrival after the pacing hold releases before the retained retry. -/
theorem arrive_synRecv_unsent_held_future_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        ¬ DeferredDeadlineDue row (effNow s now)) := by
  refine arrive_synRecv_unsent_quiet_tick_plus H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick
    ⟨retry, hold, handoff, future⟩
  have clock : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have release := synRecv_unsent_release_of_due rel rows.1 nb due selected state maxIss wake
    (by rwa [clock]) hold
  obtain ⟨out, events, _, afterInv, _, afterRows, afterNb, _, atTick, onTimeTick, _, _⟩ :=
    synRecv_unsent_due_tick_plus rel reads rows nb due clock0 selected state maxIss wake tick
      (fun deferred _ => by
        rcases deferred with ⟨unheld, _⟩ | ⟨_, _, expired, _⟩
        · rw [hold] at unheld
          cases unheld
        · exact (future expired).elim)
  have stays := synRecv_unsent_after_ecn_release rel rows.1 nb due selected state maxIss
    (by rw [clock0]; exact release)
    (.inr ⟨handoff, by rw [clock0]; exact future⟩)
    (by rw [clock0]; exact tick) (by rw [clock0]; exact out) afterRows.1 afterNb
  rw [clock0] at stays
  exact ⟨out, events, afterInv, atTick, onTimeTick, stays⟩

/-- An unsent SYN-RECEIVED arrival after the pacing hold releases with no retained handoff. -/
theorem arrive_synRecv_unsent_paced_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .None) := by
  have clock : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  refine arrive_synRecv_unsent_quiet_tick_plus H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick
    ⟨retry, hold, handoff⟩
  have release := synRecv_unsent_release_of_due rel rows.1 nb due selected state maxIss wake
    (by rwa [clock]) hold
  obtain ⟨out, events, _, afterInv, _, afterRows, afterNb, _, atTick, onTimeTick, _, _⟩ :=
    synRecv_unsent_due_tick_plus rel reads rows nb due clock0 selected state maxIss wake tick
      (fun deferred _ => by
        rcases deferred with ⟨unheld, _⟩ | ⟨_, retained, _, _⟩
        · rw [hold] at unheld
          cases unheld
        · rw [handoff] at retained
          cases retained)
  have stays := synRecv_unsent_after_ecn_release rel rows.1 nb due selected state maxIss
    (by rw [clock0]; exact release) (.inl handoff)
    (by rw [clock0]; exact tick) (by rw [clock0]; exact out) afterRows.1 afterNb
  rw [clock0] at stays
  exact ⟨out, events, afterInv, atTick, onTimeTick, stays⟩

/-- A due calm tick on the selected unsent SYN-RECEIVED row followed by the arrival.
The existing reset queue provides prepare progress if the arrival is refused. -/
theorem arrive_synRecv_unsent_calm_owed_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (owed : 0 < s.owed_len.val)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val)) :=
  arrive_synRecv_unsent_calm_plus H (fun _ => prepare owed) prepareTotal

#print axioms arrive_synRecv_unsent_deferred_waiting_plus

#print axioms arrive_synRecv_unsent_deferred_r2_plus

end TcpLayerTopHandshakeSynRecvDuePlus
