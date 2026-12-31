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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.GoNoPendingSynRecv
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.SynRecvGoStepOf
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.ProcGo.AcceptAckSynAckedGo
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.CrossingTaken
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.Backoff
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.Idle
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.R2
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.R2.Listen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Reads
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Recovery
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Rows
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Awaited
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Quiet.SynRecvArmProcessTakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Quiet.SynRecvSentQuietRoute
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Unsent.DefQuiet.SynRecvUnsentDeferredWaitingCarriedOf
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Unsent.R2
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Inv.FreeToAnswer

/-! # The carried SYN-RECEIVED arrival

`synRecv_matched_plus`: the matched `SYN-RECEIVED` transport arrival over the carried
relation (`ArriveOblPlus`), composed from one lemma per route, plus the records
of the processed row (`GoRowRecords`, `TcpLayerTopRowsInvPlusArriveSynRecvGoRows`).

Route split:
* wake due and the user timeout with it: idle close, the SYN,ACK sent or not.
* SYN,ACK unsent (`SND.MAX <= ISS`), wake due: `paced`, `held_future`, `r2`,
  `deferred_waiting`, `calm`; wake not due: `unsent_quiet`.
* SYN,ACK sent, wake due: the other branches of `Tcp.tick_row_for_take`
  (`synRecv_due_tick_plus`): R2 passive return to LISTEN, R2 active abort,
  RTO backoff, calm.
* SYN,ACK sent, wake not due: `quiet` (crossing not
  awaited), `crossing` (awaited).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralGo
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet (GoRowRecords)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute` over the carried relation: every
matched `SYN-RECEIVED` transport arrival whose row meets `cond` meets `ArriveOblPlus`. -/
def SynRecvRouteOver (mem : memory.Memory M Bf Rn Rw Ow)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64)
    (cond : conn.Conn Bf Rn → Prop)
    (Related : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived → cond row →
    TcpEffect.V6Device net deviceMtu →
    FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) →
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu Related s l h now
      (.Upward (.Transport proto dg))

abbrev SynRecvRoutePlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (cond : conn.Conn Bf Rn → Prop) : Prop :=
  SynRecvRouteOver mem config key cookieKey deviceMtu s l h now cond
    (TcpTopInvPlus mem laws config key cookieKey deviceMtu)

abbrev SynRecvRouteRetires (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (cond : conn.Conn Bf Rn → Prop) : Prop :=
  SynRecvRouteOver mem config key cookieKey deviceMtu s l h now cond
    (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
      TcpLayerTopJoin.RetiresWaits mem s final (log.drop l.length))

/-- The prepare totality every route reads (`prepareTotalPlus` of the top theorem). -/
abbrev PrepareTotalPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
    ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')

/-! ## The processed row's records -/

/-- Route 1: the records of the processed SYN-RECEIVED row (`TcpLayerTopRowsInvPlusArriveSynRecvGoRows`). -/
theorem synRecvGoRowRecords : (GoRowRecords cookieKey deviceMtu) :=
  TcpLayerTopRowsInvPlusArriveSynRecvGoRows.goRowRecords_of
    TcpLayerTopRowsInvPlusArriveSynRecvGoRecovery.goRowRecovery
    TcpLayerTopRowsInvPlusArriveSynRecvGoReads.goRowReads

/-! ## The user timeout -/

/-- The tick's idle / user-timeout close test at `eff` (`synRecv_due_tick_plus`, branch 1). -/
def IdleCloseDue (row : conn.Conn Bf Rn) (eff : U64) : Prop :=
  (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
    TcpLayerTopTimersTickRow.idleUtAtFar row eff

/-- The tick's retransmission-timer test at `eff`. -/
def RetransmitDue (row : conn.Conn Bf Rn) (eff : U64) : Prop :=
  row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val

/-- A sent `SYN-RECEIVED` row whose wake is due. -/
def SentDue (s : Tcp M Bf Rn Rw Ow) (now : U64) (row : conn.Conn Bf Rn) : Prop :=
  row.send.iss.val < row.send.max.val ∧
    (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)

/-- Route 8 (due): idle / user-timeout close, the SYN,ACK sent or put off. -/
theorem synRecv_due_idle_close_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        IdleCloseDue row (effNow s now)) :=
  TcpLayerTopRowsInvPlusArriveSynRecvDueIdle.synRecv_due_idle_close_plus H prepareTotal

/-! ## SYN,ACK unsent (`SND.MAX <= ISS`) -/

/-- A selected SYN-RECEIVED row holds no ECN pacing timer (`RowReads.syn_recv_unheld`). -/
theorem synRecv_selected_unheld {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {slot : Usize}
    {row : conn.Conn Bf Rn} (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) : row.ecn.timer_hold = false := by
  obtain ⟨_, _, rowsP, _, _⟩ := H.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have bounds := (rowsP.1.slot_wf slot row selected).connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, inc, last, _⟩ := bounds four
  exact (rowsP.reads selected last).syn_recv_unheld state

/-- The wake of a selected SYN-RECEIVED row is its retransmission or user-timeout deadline:
no delayed ACK, persist or 2 MSL timer runs (`RowReads.syn_timers_quiet`,
`NotBeforeInv.time_wait_only`) and the keep-alive deadline is FAR outside ESTABLISHED,
CLOSE-WAIT and FIN-WAIT-2 (`NotBeforeInv.idle_deadlines_exact`). -/
theorem synRecv_selected_wake {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {slot : Usize}
    {row : conn.Conn Bf Rn} (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) :
    row.timers.wake.val = min row.timers.retransmit.val (min seq.FAR.val row.user_timeout_at.val) := by
  obtain ⟨_, _, rowsP, hNB, _⟩ := H.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have bounds := (rowsP.1.slot_wf slot row selected).connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, inc, last, _⟩ := bounds four
  obtain ⟨ack, per, _⟩ := (rowsP.reads selected last).syn_timers_quiet (Or.inr state)
  have tw := (hNB.time_wait_only slot row selected (by simp [ClosingTimerInactive, state])).1
  have wk := hNB.timers_wake_eq slot row selected
  have d := hNB.idle_deadlines_exact slot row selected
  have kaFar : row.keep_alive_at.val = seq.FAR.val := by
    cases hI : row.idle
    · rw [(d.2.2.1 hI).1]
    · rw [(d.2.2.2.1 hI).1]; unfold keepAliveDeadline; simp [state]
  rw [ack, per, tw, d.1, kaFar] at wk
  omega

/-- A wake that is due is the retransmission timer's or the user timeout's. -/
theorem synRecv_due_not_calm {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {slot : Usize} {row : conn.Conn Bf Rn} (selected : SlotSome mem s slot row) (state : row.state = .SynReceived)
    (due : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
    (idle : ¬ IdleCloseDue row (effNow s now))
    (calm : ¬ (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
      row.timers.retransmit.val < seq.FAR.val)) : False := by
  have wake := synRecv_selected_wake H selected state
  have finite : row.timers.wake.val < seq.FAR.val := due.2
  rw [IdleCloseDue, TcpLayerStepClock.effNow_val] at idle
  exact idle (.inl ⟨by omega, by omega⟩)

/-- Route 2 (unsent, paced): never reached, a SYN-RECEIVED row holds no pacing timer. -/
theorem synRecv_unsent_paced_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (_prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .None) := by
  intro _ _ _ _ _ _ _ _ slot row _ _ _ _ _ _ _ _ selected state cond _ _
  have clear := synRecv_selected_unheld H selected state
  rw [cond.2.2.2.1] at clear
  cases clear

/-- Route 3 (unsent, held future): never reached, a SYN-RECEIVED row holds no pacing timer. -/
theorem synRecv_unsent_held_future_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (_prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)) := by
  intro _ _ _ _ _ _ _ _ slot row _ _ _ _ _ _ _ _ selected state cond _ _
  have clear := synRecv_selected_unheld H selected state
  rw [cond.2.2.2.1] at clear
  cases clear

/-- Route 4 (unsent, R2): the retry limit is reached
(`TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2.synRecv_unsent_r2_plus`). -/
theorem synRecv_unsent_r2_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row clock => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row clock ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row clock)) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ IdleCloseDue row (effNow s now) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧
            ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))) ∧
        (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + conn.r2SynMs.val ≤ max (callTime now) s.clock.val)) :=
  TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2.synRecv_unsent_r2_plus H prepareTotal unheld heldExpiry

/-- Route 5 (unsent, deferred waiting): a retry below the limit
(`synRecv_unsent_deferred_waiting_carried_of`). -/
theorem synRecv_unsent_deferred_waiting_carried {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ IdleCloseDue row (effNow s now) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧
            ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))) ∧
        ¬ (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + conn.r2SynMs.val ≤ max (callTime now) s.clock.val)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state cond v6 _
  have prepare : 0 < s.owed_len.val → OwesReply mem s now := fun positive =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now H.toRel positive
      (prepareTotal now H)
  apply TcpLayerTopJoin.ArriveWithWaits.of_cleared
  exact TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet.synRecv_unsent_deferred_waiting_carried_of
    H prepare prepareTotal deferred proto dg src dst net bytes decoded sy slot row addresses network
    datagram decode unicast syns ignore find selected state cond v6

/-- Route 6 (unsent, calm): the retransmission timer is not due. -/
theorem synRecv_unsent_calm_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (_prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ IdleCloseDue row (effNow s now) ∧
        ¬ (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val)) := by
  intro _ _ _ _ _ _ _ _ slot row _ _ _ _ _ _ _ _ selected state cond _ _
  exact (synRecv_due_not_calm H selected state cond.2.1 cond.2.2.1 cond.2.2.2).elim

/-- Route 7 (unsent, wake not due): no tick (`synRecv_unsent_quiet_selected_plus`). -/
theorem synRecv_unsent_quiet_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state quiet _ _
  have prepare : 0 < s.owed_len.val → OwesReply mem s now := fun positive =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now H.toRel positive
      (prepareTotal now H)
  refine TcpLayerTopJoin.ArriveWithWaits.of_cleared ?_
  exact (TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet.synRecv_unsent_quiet_selected_plus H prepare
    proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast syns ignore
    find selected state quiet).elim (fun taken => taken.toQuietArrive)
    (fun offered => offered.2.2.2)

/-! ## SYN,ACK sent, wake due: the branches of `Tcp.tick_row_for_take` -/

/-- Route 10 (sent, due, branch 3): R2 passive return to LISTEN. -/
theorem synRecv_due_r2_listen_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ ¬ IdleCloseDue row (effNow s now) ∧
        RetransmitDue row (effNow s now) ∧
        TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now) ∧
        TcpLayerReturnsToListen.returnsToListen row = true) :=
  TcpLayerTopRowsInvPlusArriveSynRecvDueR2Listen.synRecv_due_r2_listen_receipt H prepareTotal

/-- Route 11 (sent, due, branch 4): R2 abort of a row that does not go back to LISTEN. -/
theorem synRecv_due_r2_abort_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ ¬ IdleCloseDue row (effNow s now) ∧
        RetransmitDue row (effNow s now) ∧
        TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now) ∧
        ¬ TcpLayerReturnsToListen.returnsToListen row = true) :=
  TcpLayerTopRowsInvPlusArriveSynRecvDueR2.synRecv_due_r2_abort_plus H prepareTotal

/-- The classifier's outcome on a sent row the run did not mark, over the carried relation:
the arms of `TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.synRecv_of_outcome_plus`, the processed
ACK through `GoRowRecords`. -/
theorem outcomeTakenPlus (goRecords : (GoRowRecords cookieKey deviceMtu)) :
    (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.OutcomeTakenPlus cookieKey deviceMtu) := by
  unfold TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.OutcomeTakenPlus
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F H hR hRowsPlus hNB hDue hslot hsr hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq hunicast
    hseg_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hsegrel hopen hce' hceOn
    hgen hO hsent hnotCross hdisc
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have sendMax : row.send.max.val ≤ row.send.iss.val + 1 :=
    (hRowsPlus.reads hslot hlastR).synrecv_max hsr
  exact TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.synRecv_of_outcome_plus F H hR hRowsPlus hNB
    hDue hslot hsr sendMax hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq hunicast hseg_hdr
    hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hsegrel hopen hce' hceOn hgen hO
    TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep
    goRecords hsent hnotCross hdisc

/-- The marked crossing SYN,ACK over the carried relation
(`TcpLayerTopRowsInvPlusArriveSynRecvCrossingTaken.crossingTakenPlus`). -/
theorem crossingTakenPlus : (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.CrossingTakenPlus cookieKey deviceMtu) :=
  TcpLayerTopRowsInvPlusArriveSynRecvCrossingTaken.crossingTakenPlus

/-- Route 12 (sent, due, branch 5): RTO backoff; the row stays SYN-RECEIVED and the
arrival is dispatched as on a row not due (`synRecv_due_backoff_route`). -/
theorem synRecv_due_backoff_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (goRecords : (GoRowRecords cookieKey deviceMtu)) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ ¬ IdleCloseDue row (effNow s now) ∧
        RetransmitDue row (effNow s now) ∧
        ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast hsy hign
    hfind hslot hsr cond _ _
  obtain ⟨⟨hsent, hwake_le, hwake_lt⟩, hidle, hret, hr2⟩ := cond
  apply TcpLayerTopJoin.ArriveWithWaits.of_cleared
  exact TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.synRecv_due_backoff_route H prepareTotal
    (outcomeTakenPlus goRecords) crossingTakenPlus proto dg src dst net bytes decoded sy slot row
    haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr hsent hwake_le hwake_lt hidle hret hr2

/-- Route 13 (sent, due, branch 6): calm tick; the row stays SYN-RECEIVED and the arrival
is processed. -/
theorem synRecv_due_calm_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (_prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (_goRecords : (GoRowRecords cookieKey deviceMtu)) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ ¬ IdleCloseDue row (effNow s now) ∧
        ¬ RetransmitDue row (effNow s now)) := by
  intro _ _ _ _ _ _ _ _ slot row _ _ _ _ _ _ _ _ selected state cond _ _
  exact (synRecv_due_not_calm H selected state cond.1.2 cond.2.1
    (by simpa only [RetransmitDue, TcpLayerStepClock.effNow_val] using cond.2.2)).elim

/-! ## SYN,ACK sent, wake not due -/

/-- Route 14 (sent, quiet): no crossing SYN,ACK awaited; the classifier's outcome
(`synRecv_of_outcome_plus`), the processed ACK through `GoRowRecords`. -/
theorem synRecv_sent_quiet_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (goRecords : (GoRowRecords cookieKey deviceMtu)) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        row.incarnation.send_cold.crossing ≠ .Awaited) :=
  fun proto dg src dst net bytes decoded sy slot row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 cond _ _ =>
    TcpLayerTopJoin.ArriveWithWaits.of_cleared
      (TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.synRecv_sent_quiet_route H prepareTotal
      goRecords proto dg src dst net bytes decoded sy slot row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 cond)

/-- Route 15 (sent, crossing): a crossing SYN,ACK awaited (`crossing_syn_ack`: marked,
`crossingTakenPlus`; not marked, `outcomeTakenPlus`). -/
theorem synRecv_sent_crossing_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (goRecords : (GoRowRecords cookieKey deviceMtu)) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        row.incarnation.send_cold.crossing = .Awaited) :=
  fun proto dg src dst net bytes decoded sy slot row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 cond _ _ =>
    TcpLayerTopJoin.ArriveWithWaits.of_cleared
      (TcpLayerTopRowsInvPlusArriveSynRecvSentAwaited.synRecv_sent_awaited_route H prepareTotal
      (outcomeTakenPlus goRecords) crossingTakenPlus proto dg src dst net bytes decoded sy slot row
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 cond)

/-! ## The composition -/

/-- **The matched `SYN-RECEIVED` arrival over the carried relation**, each route its carried lemma. -/
theorem synRecv_matched_retires
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row clock => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row clock ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row clock))
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    SynRecvRouteRetires mem laws config key cookieKey deviceMtu s l h now (fun _ => True) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state _ v6ev free
  have goRecords : (GoRowRecords cookieKey deviceMtu) := (synRecvGoRowRecords (cookieKey := cookieKey) (deviceMtu := deviceMtu))
  by_cases wake : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR
  case neg =>
    by_cases sent : row.send.iss.val < row.send.max.val
    case neg =>
      have unsent : row.send.max.val ≤ row.send.iss.val := Nat.le_of_not_gt sent
      exact synRecv_unsent_quiet_carried H prepareTotal proto dg src dst net bytes decoded sy slot
        row addresses network datagram decode unicast syns ignore find selected state
        ⟨unsent, wake⟩ v6ev free
    by_cases crossing : row.incarnation.send_cold.crossing = .Awaited
    · exact synRecv_sent_crossing_carried H prepareTotal goRecords proto dg src dst
        net bytes decoded sy slot row addresses network datagram decode unicast syns ignore find
        selected state ⟨sent, wake, crossing⟩ v6ev free
    · exact synRecv_sent_quiet_carried H prepareTotal goRecords proto dg src dst
        net bytes decoded sy slot row addresses network datagram decode unicast syns ignore find
        selected state ⟨sent, wake, crossing⟩ v6ev free
  by_cases idle : IdleCloseDue row (effNow s now)
  · exact synRecv_due_idle_close_carried H prepareTotal proto dg src dst net bytes decoded sy slot
        row addresses network datagram decode unicast syns ignore find selected state ⟨wake, idle⟩ v6ev free
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg =>
    have unsent : row.send.max.val ≤ row.send.iss.val := Nat.le_of_not_gt sent
    by_cases retry : row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    case neg =>
      exact synRecv_unsent_calm_carried H prepareTotal proto dg src dst net bytes decoded sy slot
        row addresses network datagram decode unicast syns ignore find selected state
        ⟨unsent, wake, idle, retry⟩ v6ev free
    by_cases held : row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
        (row.retrans.first_handoff = .Deferred ∧
          ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))
    · obtain ⟨hold, noHandoff | future⟩ := held
      · exact synRecv_unsent_paced_carried H prepareTotal proto dg src dst net bytes decoded sy
          slot row addresses network datagram decode unicast syns ignore find selected state
          ⟨unsent, wake, retry, hold, noHandoff⟩ v6ev free
      · exact synRecv_unsent_held_future_carried H prepareTotal proto dg src dst net bytes decoded
          sy slot row addresses network datagram decode unicast syns ignore find selected state
          ⟨unsent, wake, retry, hold, future⟩ v6ev free
    by_cases retryLimit : 3 ≤ row.retrans.retransmissions.val ∧
        row.retrans.retry_since.val + conn.r2SynMs.val ≤ max (callTime now) s.clock.val
    · exact synRecv_unsent_r2_carried H prepareTotal unheld heldExpiry proto dg src dst net bytes
          decoded sy slot row addresses network datagram decode unicast syns ignore find selected
          state ⟨unsent, wake, idle, retry, held, retryLimit⟩ v6ev free
    · exact synRecv_unsent_deferred_waiting_carried H prepareTotal deferred proto dg src dst net
        bytes decoded sy slot row addresses network datagram decode unicast syns ignore find
        selected state ⟨unsent, wake, idle, retry, held, retryLimit⟩ v6ev free
  have due : SentDue s now row := ⟨sent, wake⟩
  by_cases ret : RetransmitDue row (effNow s now)
  case neg =>
    exact synRecv_due_calm_carried H prepareTotal goRecords proto dg src dst net
      bytes decoded sy slot row addresses network datagram decode unicast syns ignore find selected
      state ⟨due, idle, ret⟩ v6ev free
  by_cases r2 : TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now)
  case neg =>
    exact synRecv_due_backoff_carried H prepareTotal goRecords proto dg src dst
      net bytes decoded sy slot row addresses network datagram decode unicast syns ignore find
      selected state ⟨due, idle, ret, r2⟩ v6ev free
  by_cases passive : TcpLayerReturnsToListen.returnsToListen row = true
  · exact synRecv_due_r2_listen_carried H prepareTotal proto dg src dst net bytes decoded sy slot
      row addresses network datagram decode unicast syns ignore find selected state
      ⟨due, idle, ret, r2, passive⟩ v6ev free
  · exact synRecv_due_r2_abort_carried H prepareTotal proto dg src dst net bytes decoded sy slot
      row addresses network datagram decode unicast syns ignore find selected state
      ⟨due, idle, ret, r2, passive⟩ v6ev free

/-- The usual matched arrival projects the same carried row and log. -/
theorem synRecv_matched_plus
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row clock => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row clock ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row clock))
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now (fun _ => True) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state cond v6ev free
  exact TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ step => step.1)
    (synRecv_matched_retires prepareTotal unheld heldExpiry deferred now H proto dg src dst net bytes decoded
      sy slot row addresses network datagram decode unicast syns ignore find selected state cond v6ev free)

end TcpLayerTopRowsInvPlusArriveSynRecvJoin
