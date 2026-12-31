import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Lemmas.Data.EcnRefused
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Flow.WithFlowsPlus
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.PhaseSelect.Plus

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcHostRx TcpLayerTopDataRfcReact
open TcpLayerTopDataArrivePrep TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataArriveQuiet (effNow_route_eq fin_bit_u8_false_of_nat flags_fin_false_of_u8)
open TcpLayerTopDataArriveQuietInputs (DataQuietGoPlusStep recordsInv_of_now_bump
  tcpTopInvPlus_of_obsEq)
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (arrive_ready_of_take decode_received_ok_hdr_facts
  NetMatches dg_addresses_ok find_for_conn_ends toAddr)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_ack_always_go
  take_general_open_ticked fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArriveDuePlus (IsCloseOrOpenState)
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveOpenData

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section ClassifierPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # Carried open-data arrival leaf over `TcpTopInvPlus` (`TcpLayerTopRowsInvPlusArriveOpenData`)

Discharges the `openData` matched-arrival leaf of
`TcpLayerTopRowsInvPlusArrive.recordsPreserved_arrive_of_leaves` into
`ArriveOblPlus` (carrying `TcpTopInvPlus` / `RowsInvPlus` across both quiet and due arrivals,
for both `FIN = false` and `FIN = true`, and both `CE = false` and `CE = true`):

1. **Section 1 — Open-data `RowRecords` & `RecordsStep` primitives (`Go`, `nonProc`, `reset`):**
   * `OutcomePlus` & `classify_general_plus`: open-row classifier carrying exact ECN and
     RFC 5961 challenge-window witnesses on every non-`.process` branch.
   * `arrive_process_step_records_of_out`: wraps `TcpLayerTopRowsInvPlusProc.arrive_process_step_records`,
     discharging `ReopenKept` unconditionally from `ProcRowOk.from_tw_clear`.
   * `rowRecovery_nonProcess_open`, `rowReads_nonProcess_open`, `rowRecords_nonProcess_open`,
     `arrive_nonProcess_step_records`: unconditional `RowRecords` and `RecordsStep` preservation
     on every non-`.process` branch.
   * `arrive_reset_step_records`: unconditional `RecordsStep` preservation on an accepted
     in-order `<RST>` closing an open-data row (`RecordsInv` via `arrive_reset_recordsStep`).

2. **Section 2 — Unified classified open-data step (`openData_classified_step_records`):**
   * Handles both `hasFin = false` and `hasFin = true`, both quiet and post-kept-tick rows,
     discharging `.reset` and `.nonProc` unconditionally and routing `.ackStage/.Go` through
     `DataQuietGoPlusStep` / `PeerFinGoPlusStep` + `arrive_process_step_records_of_out`.

3. **Section 3 — Closing-tick second-lookup `ArriveOblPlus` (`arrive_open_tick_closed_plus`):**
   * Discharges all eight second-lookup arms after a closing `tick_row_for_take` on an
     open-data row directly into `ArriveOblPlus`: listener ignored, listener full-queue
     untaken, listener ACK reset, listener zero-MSS SYN reset, listener usable-MSS SYN accept
     (`ListenSynAcceptPlus` via `finish_open_due_listener_accept_plus`), closed-port full-queue untaken,
     closed-port `<RST>` drop, and closed-port non-`<RST>` reset.

4. **Section 4 — Quiet and due open-data arrival over `TcpTopInvPlus`:**
   * `openData_quiet_arrive_plus`: quiet open-data arrivals via
     `TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records`.
   * `openData_due_arrive_plus`: due open-data arrivals unifying `ce = true` and `ce = false`
     (`take_route` + `fold`), `peerFin_due_tick_plus`, `arrive_open_tick_closed_plus`, and
     `openData_classified_step_records`.

5. **Section 5 — Minimal residual bundle & drop-in `arrive_openData_plus`:**
   * `OpenDataArriveResidual`: the open part, `goRecords` (`OpenGoRowRecords`); the
     deferred-R2 control on a full reset ring is read from the row records.
   * `arrive_openData_plus`: drop-in discharge of `ArriveMatchedLeaves.openData`, given that
     residual, the carried prepare step, the tick core, the deferred tick receipt and the
     quiet / peer-FIN Go steps.
-/

/-! ## Section 1: Open-data `RowRecords` & `RecordsStep` primitives (`Go`, `nonProc`, `reset`) -/

theorem ite_ne_process' (b : Bool) :
    (if b = true then RxAction.replyAck else RxAction.dropSilent) ≠ .process := by
  cases b <;> decide

/-- Open-row classifier outcome carrying exact `ecn.ece_owed` and RFC 5961 challenge-window
witnesses on every `nonProc` branch for unconditional `RowReads` preservation. -/
inductive OutcomePlus (deviceMtu : Aeneas.Std.U32) (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState)
    (t : Nat) (bts : Bytes) (arv : Arrival) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (reply : arrive.Reply) : Prop where
  | nonProc (act : RxAction) (throttled : Bool)
      (hnone : reply = .None)
      (hact : act = .dropSilent ∨ act = .replyAck)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p
        (openRxWithThrottle c t bts arv act false rs.queued none throttled))
      (hrow : NonProcRow c c')
      (hece : c'.ecn.ece_owed = c.ecn.ece_owed)
      (hchal : c'.challenge = c.challenge ∨
        ∃ after_ch, conn.Conn.owe_challenge_ack iR iM eR eM c = ok after_ch ∧
          c'.challenge = after_ch.challenge ∧
          (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
            ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
              challengeAnswered (tcpLocalConfigOf rb' deviceMtu k') a p
                (openRxWithThrottle c t bts arv act false rs.queued none throttled) = true))
      (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
      (hthrottle : throttled = true → act = .dropSilent ∧
        ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
          challenged.incarnation.ack_owed = false)
      (hinv_at : ∀ (rb' : Usize) (key' : Std.Array U8 32#usize),
        c'.incarnation.recv_cold.invalid_ack_at =
          if invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu key') a p
              (openRxWithThrottle c t bts arv act false rs.queued none throttled) &&
              !TcpEffect.invalidAckWithinPace c then
            c.now
          else c.incarnation.recv_cold.invalid_ack_at)
  | reset (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv .reset false rs.queued none))
      (hseq : arv.segment.header.seq = rxRcvNxt c)
      (hrst : arv.segment.header.flags.rst = true)
  | ackStage
      (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
      (hflags : arv.segment.header.flags.rst = false ∧
        arv.segment.header.flags.syn = false ∧ arv.segment.header.flags.ack = true)
      (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p
        (openRx c t bts arv .process ceHon q samp))
      (hstep : ∃ ack step c2,
        arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, c2) ∧
        seq.lift_seq c.send.una sg.ack = ok ack ∧
        TcpEffect.ackLow c ≤ ack.val ∧ ack.val ≤ c.send.max.val ∧
        (step ≠ .Go → reply = stepReply step ∧ c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
        (step = .Go → reply = .None))
      (hchecks : ChecksPass iR iM eR eM c sg)

theorem challenge_answered_of_available
    (a : Agreed) (p : List Event) (c after_ch : conn.Conn B E) (rs : ReceiveState)
    (t : Nat) (bts : Bytes) (arv : Arrival)
    (hph : phase a p = .synchronized)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hflag : arv.segment.header.flags.rst = true ∨
      (arv.segment.header.flags.syn = true ∧ arv.segment.header.flags.rst = false))
    (howe : conn.Conn.owe_challenge_ack iR iM eR eM c = ok after_ch)
    (havail : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true) :
    ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
      let bit := after_ch.incarnation.ack_owed
      let act := if bit then RxAction.replyAck else .dropSilent
      challengeAnswered (tcpLocalConfigOf rb' deviceMtu k') a p
        (openRxWithThrottle c t bts arv act false rs.queued none (!bit)) = true := by
  intro rb' k'
  obtain ⟨res, howe', sent', _, hframe', -, -, -, hadm, -, -⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
  rw [howe] at howe'
  obtain rfl := ok_inj howe'
  have hbit : after_ch.incarnation.ack_owed = true := by
    rw [hframe', hadm, havail]; rfl
  have hv1b : (rxVerd c arv.segment != .rejectSendAck) = true := bne_iff_ne.mpr hv1
  have hv2b : (rxVerd c arv.segment != .dropMissingTs) = true := bne_iff_ne.mpr hv2
  have hrst5961 : (tcpLocalConfigOf rb' deviceMtu k').rfc5961Rst = true := rfl
  have hsyn5961 : (tcpLocalConfigOf rb' deviceMtu k').rfc5961Syn = true := rfl
  unfold challengeAnswered
  simp only [hph, hbit, ↓reduceIte, openRxWithThrottle, openRx, hv1b, hv2b,
    hrst5961, hsyn5961, beq_self_eq_true, Bool.or_true, Bool.true_and, Bool.and_true]
  rcases hflag with hr | ⟨hs, hnr⟩
  · simp [Rx.seg, hr]
  · have stays : relistens a p = false := by simp [relistens, hph]
    simp [Rx.seg, hs, hnr, stays]

end ClassifierPlus

section CoreSteps

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `stalledSince` is unchanged across any non-`.process` arrival `.received x m`. -/
theorem stalledSince_snoc_np {M' : Type} {x : Rx} (hne : x.d.action ≠ .process)
    (a : Agreed) (tr : List (Entry M')) (m : RecvMore) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.received x m]) y = stalledSince a tr y := by
  unfold stalledSince
  simp only [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx,
    TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne, hout,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne,
    Bool.and_false, Bool.false_and, Bool.or_false]

/-- `RowRecovery` preserved across any open-data `owing` non-`.process` arrival. -/
theorem rowRecovery_nonProcess_open {row : conn.Conn Bf Rn}
    {ak ow ece : Bool} {ch : conn.ChallengeLimit} {cm : U8}
    {invAt : U64}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecovery row inc)
    (hne : x.d.action ≠ .process)
    (keep : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .replyRst)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hlim : (cm.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hiw : (cm.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val))
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecovery (owing row ak ow ch ece cm invAt) inc' := by
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hsnd : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed (proj (entries inc.log))
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false := by
    unfold acksNew; rw [hsnd, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false := by
    unfold isDuplicateAck; simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have heo_eq : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      earliestOutstanding inc.agreed (proj (entries inc.log)) := by
    unfold earliestOutstanding; rw [hsnd]
  have hdef_eq : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [TcpLayerTopRowRecovery.proj_snoc_received, heo_eq]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have hpos_eq : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    simp only [earliestRtoPosition, TcpLayerTopRowRecovery.proj_snoc_received, heo_eq, hdef_eq]
  have hord_eq : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      ordinaryRtoStallSince inc.agreed (entries inc.log ++ [.received x m]) y =
        ordinaryRtoStallSince inc.agreed (entries inc.log) y := by
    intro y hpos
    unfold ordinaryRtoStallSince
    dsimp only
    rw [hdef_eq]
    cases hd : ((deferredRtoOrigin inc.agreed (entries inc.log)).filter (fun o => o.seq == y)).map (·.time) with
    | some _ => rfl
    | none =>
      cases hout : earliestOutstanding inc.agreed (proj (entries inc.log)) with
      | some z =>
        have hzy : z = y := by
          simp only [earliestRtoPosition, hout, Option.some_or] at hpos
          exact Option.some.inj hpos
        subst hzy
        exact stalledSince_snoc_np hne inc.agreed (entries inc.log) m z
          (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)
      | none =>
        simp only [earliestRtoPosition, hout, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        simp [ho, Option.filter, hseq] at hd
  have hcnt_eq : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      retransmissionTimeouts inc.agreed (entries inc.log ++ [.received x m]) y =
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
    intro y hpos
    rw [retransmissionTimeouts_snoc_received, hpos_eq, hpos]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  refine TcpLayerTopRowRecovery.rowRecovery_frame old
    [.state, .sendIss, .sendNext, .sendWindow, .recover, .limitedSent, .retryClock, .handoff, .stamps, .karn, .rtt, .lastSend, .timerRetransmit, .timerHold, .probeSince, .largestFlight, .resentEnd, .repair, .sackAgreed, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit, .iwBit] (by rr_parts_by [])
    [.una_since_far, .rxt_high, .lost_owed] (TcpLayerTopRowRecovery.RFld.logKept_nosent hag _ hlog (by simp)) ?_
  rr_fields
  case r1 =>
    exact old.r1.append_calm id rfl rfl rfl id rfl rfl rfl rfl rfl id hag hlog
      (TcpLayerTopRowRecovery.Calm.single
        (by rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact hsnd)
        (fun x' m' h hp => by cases h; exact hne hp.2) hdef_eq
        (fun y hy => ⟨by rw [hpos_eq]; exact hy, hord_eq y hy⟩))
      (by simp) (by simp)
      (fun pa => by
        rw [hproto, hag, TcpLayerTopDataArriveRfcCore.probesAnswered_snoc_nonProcess _ _ _ hne] at pa
        exact pa)
      (fun s => by
        rw [hproto, TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]; exact s)
      (by rw [hproto]; simp [ourSyns, txs, List.filterMap_append, Event.tx?])
  case newreno_sync =>
    exact fun hf hsyn => by
        rw [hag, hlog, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact old.newreno_sync hf hsyn
  case limited_sync =>
    exact fun hf hest hep hdup => by
        change established inc'.agreed (proj (entries inc'.log)) = true at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
          TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup] at hdup
        simp only [Bool.false_eq_true, ↓reduceIte] at hdup
        rw [hag, hlog, limitedSent_snoc_received_old _ _ x m hno_ack]
        exact old.limited_sync hf hest hep hdup
  case retrans_origin_sync =>
    exact fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := old.retrans_origin_sync hf hflt
        change earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.una.val) ∧
          ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
            some row.retrans.retry_since.val ∧
          row.retrans.retransmissions.val =
            min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val)) U8.max
        rw [hag, hlog, hpos_eq, hord_eq _ hp, hcnt_eq _ hp]
        exact ⟨hp, hs, hc⟩
  case rto_sync =>
    exact fun hf hsyn rp hrp => by
        rw [hag, hlog, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, hno_ack] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrp
          exact old.rto_sync hf hsyn rp (hr0.trans hrp)
  case handoff_sync =>
    exact fun hf hidle => by
        obtain ⟨hd, hn⟩ := old.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag, hlog, hdef_eq]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        refine ⟨o, by rw [hag, hlog, hdef_eq]; exact ho, hseq, htime,
          by rw [hag, hlog, hpos_eq]; exact hpos,
          by change row.retrans.retransmissions.val =
               min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val)) U8.max
             rw [hag, hlog, hcnt_eq _ hpos]; exact hcnt⟩
  case syn_resent_timeout =>
    exact TcpLayerTopRowRecovery.synResentTimeout_of_same old id rfl
        (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  case karn_unsampled =>
    exact TcpLayerTopRowRecovery.karnUnsampled_snoc (flag := flag) old.karn_unsampled id rfl rfl rfl rfl hag hlog
        (fun _ _ h => by cases h)
  case rto_est_sync =>
    exact TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync id rfl
        (by
          rw [hag, hlog]
          exact TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc _ _ _ _
            (fun _ _ h => by cases h) (fun _ h => by cases h))
  case last_send_sync =>
    exact TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync id rfl
        (by
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          change ((txs inc'.proto).filter _).getLast?.map _ = ((txs inc.proto).filter _).getLast?.map _
          rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])
  case deferred_origin =>
    exact fun four =>
      (old.deferred_origin four).snoc_received rfl rfl rfl rfl rfl rfl hag hlog hdef_eq
  case timer_start =>
    exact (old.timer_start.log_append hag hlog (by simp [List.takeWhile, Entry.isReaction])
      (.arrival (TcpLayerTopDataArriveRfcCore.acksNew_false_of_ne_process _ _ _ hne) (by simp))).of_same
      id rfl rfl rfl rfl rfl rfl
  case hold_start =>
    exact (old.hold_start.arrival hag hlog (fun echo => hne echo.1) (by simp) (by simp)).of_same
      id rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl
  case una_since_far =>
    exact old.una_since_far
  case flight_cover =>
    exact TcpLayerTopRowRecovery.flightCover_of_same old.flight_cover id rfl rfl hag
        ⟨_, hlog⟩
  case resent_sync =>
    exact old.resent_sync.received_same (es := []) id rfl rfl rfl rfl Iff.rfl hag
        (by rw [hlog, List.append_nil]) (fun _ => by rw [List.append_nil]) (by rw [List.append_nil])
        (fun _ => by rw [hsnd]) hno_ack
  case dup_idle =>
    exact fun hf hu => by
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact old.dup_idle hf hu
  case fast_gate =>
    exact old.fast_gate.snoc_fst id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hag
        hlog (TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack)
        (fun _ _ h => by cases h) (fun he => by
          change established inc'.agreed (proj (entries inc'.log)) = true at he
          rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at he
          exact he) (fun hb => by
          change (cm.val &&& conn.COLD_LIMITED.val) ≠ 0
          rw [hlim]; exact hb)
  case spec_round =>
    exact TcpLayerTopRowRecovery.specRound_append_kept old.spec_round id rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hag hlog
      (fun he => by
        rw [hag, hproto, TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at he
        exact he)
      (fun hep => by
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        exact hep)
      (by simp)
  case recover_cover =>
    exact TcpLayerTopRowRecovery.RecoverCover.of_same old.recover_cover id rfl rfl rfl hag _ hlog (by simp)
  case go_back =>
    exact TcpLayerTopRowRecovery.GoBackCover.of_same old.go_back id rfl hag _ hlog (by simp)
  case go_back_pending =>
    exact TcpLayerTopRowRecovery.GoBackPending.of_same old.go_back_pending id rfl hag _
        hlog (by simp) (by
          change ourSyns (proj (entries inc'.log)) = ourSyns (proj (entries inc.log))
          rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
        (.of_received_nonProcess hag hlog keep)
  case iw_count =>
    iw_same old.iw_count [hiw] (TcpLayerTopRowIwFrames.iwLogKept_snoc_np hne hag hlog)
  case lt_credit =>
    exact old.lt_credit.of_same id rfl (TcpLayerTopRowIwFrames.ltLogKept_snoc_np hne hag hlog)

/-- `RowReads` preserved across any open-data `owing` non-`.process` arrival. -/
theorem rowReads_nonProcess_open {row : conn.Conn Bf Rn}
    {ak ow ece : Bool} {ch : conn.ChallengeLimit} {cm : U8}
    {invAt : U64}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowReads deviceMtu row inc)
    (hopen : IsCloseOrOpenState row.state)
    (hpeer : (peerSyn inc.proto).isSome = true)
    (other : repeatsOpeningSyn inc.proto x = false)
    (hne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (hxt : x.t = row.now.val)
    (hece : ece = row.ecn.ece_owed)
    (hack_mono : row.ack_owed = true → ak = true)
    (hchal : ch = row.challenge ∨
      ∃ after_ch, conn.Conn.owe_challenge_ack
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row = ok after_ch ∧
        ch = after_ch.challenge ∧
        (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable row = true →
          ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
            challengeAnswered (tcpLocalConfigOf rb' deviceMtu k') inc.agreed inc.proto x = true))
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowReads deviceMtu (owing row ak ow ch ece cm invAt) inc' := by
  have hne_st := hopen.ne_all
  have hft := hopen.four
  have ordinary : x.d.action = .replyAck → passiveSynRetry inc.agreed inc.proto x = false :=
    fun _ => (passiveSynRetry_eq ..).trans other
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  -- The row changes only in what it owes (`owing`); the log gains one arrival.
  refine RowReads.frame old [.ackOwed, .ecnState, .recvColdInvalidAck] (by parts_same) [.challenge, .eceOwed]
    (by xparts_same) [] RObs.kept_nil syncedStates
    (mem_syncedStates hne_st.1 hne_st.2.1 hne_st.2.2.1 hne_st.2.2.2.1 hne_st.2.2.2.2) ?_
  reads_rest
  case ecn_off_quiet => exact ecnOffQuiet_of_same old.ecn_off_quiet rfl rfl hece
  case ecn_may_mark =>
    exact ecnMayMark_of_mono old.ecn_may_mark rfl rfl id (fun hm => by
      rwa [hproto, TcpLayerEcnRefused.ecnMayMark_snoc_kept
        (TcpLayerTopHandshakeSynSentDropSpec.peerSyns_snoc_np hne hnc)
        (TcpLayerEcnRefused.refusesEcn_of_other other)])
  case challenge_sync =>
    rw [hag, hlog]
    rcases hchal with hsame | ⟨after_ch, howe, hceq, hrec⟩
    · exact challengeSync_of_append old.challenge_sync rfl (Nat.le_refl _) hsame
    · intro _
      have oldCh := old.challenge_sync hft
      refine ⟨?_, fun rb' k' => ?_⟩
      · obtain ⟨res, howe', _, ch', hfr, -, -, -, -, hpaced, hunpaced⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row
        rw [howe] at howe'; obtain rfl := ok_inj howe'
        change ch.window_ms.val ≤ row.now.val
        rw [hceq, hfr]
        change ch'.window_ms.val ≤ row.now.val
        cases hp : TcpEffect.invalidAckWithinPace row
        · rw [(hunpaced hp).1]
          exact TcpLayerTopCloseArriveSyncSpec.challengeWindowStart_le_now row oldCh.1
        · rw [hpaced hp]; exact oldCh.1
      · have h2 := (TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (lcfg := tcpLocalConfigOf rb' deviceMtu k') (a := inc.agreed) (tr := entries inc.log) (x := x) (m := m)
          howe hxt oldCh.1 (oldCh.2 rb' k') (fun hav => hrec hav rb' k')).2
        change ch.count.val ≤ _
        rw [hceq]
        exact h2
  case probe_sync =>
    exact probeSync_of_same old.probe_sync rfl rfl rfl
      (by rw [hag, hproto, TcpLayerTopRowReads.effProbeSent_snoc_received_quiet _ _ _ (by simp [hne])])
  case fin_ack_owed => exact finAckOwed_of_same old.fin_ack_owed rfl rfl rfl hack_mono
  case synack_head => exact synackHead_of_synced old.synack_head rfl hag x hproto hpeer ordinary
  case synack_ack =>
    exact synAckAck_of_synced old.synack_ack rfl hag x hproto hpeer ordinary rfl rfl hack_mono rfl rfl
      (fun sr => absurd sr hne_st.2.2.2.1)
  case first_syn_ack =>
    -- the arrival is past the peer's SYN: it owes no <SYN,ACK> the log did not, and sends none
    exact TcpLayerTopRowReads.firstSynAck_of_step old.first_syn_ack rfl rfl rfl rfl rfl
      (by rw [hproto, show ourSyns (inc.proto ++ [.received x]) = ourSyns inc.proto by
        simp [ourSyns, txs, List.filterMap_append, Event.tx?]])
  case fw1_syn_cong =>
    exact fw1SynCong_of_same old.fw1_syn_cong rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [hproto]; exact synLost_snoc_received _ _ (by rw [beq_false_of_ne hne, Bool.false_and]))

/-- `RowRecords` preserved across any open-data `owing` non-`.process` arrival. -/
theorem rowRecords_nonProcess_open {row : conn.Conn Bf Rn}
    {ak ow ece : Bool} {ch : conn.ChallengeLimit} {cm : U8}
    {invAt : U64}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecords deviceMtu (runsLaw laws) row inc)
    (hopen : IsCloseOrOpenState row.state)
    (hpeer : (peerSyn inc.proto).isSome = true)
    (other : repeatsOpeningSyn inc.proto x = false)
    (hne : x.d.action ≠ .process)
    (keep : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .replyRst)
    (hnc : crossingSynAck inc.proto x = false)
    (hxt : x.t = row.now.val)
    (hece : ece = row.ecn.ece_owed)
    (hack_mono : row.ack_owed = true → ak = true)
    (hchal : ch = row.challenge ∨
      ∃ after_ch, conn.Conn.owe_challenge_ack
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row = ok after_ch ∧
        ch = after_ch.challenge ∧
        (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable row = true →
          ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
            challengeAnswered (tcpLocalConfigOf rb' deviceMtu k') inc.agreed inc.proto x = true))
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hlim : (cm.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hiw : (cm.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val))
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecords deviceMtu (runsLaw laws) (owing row ak ow ch ece cm invAt) inc' :=
  ⟨rowRecovery_nonProcess_open (flag := flag) old.1 hne keep hag hlog hlim hiw,
   rowReads_nonProcess_open (mem := mem)
     old.2.1 hopen hpeer other hne hnc hxt hece hack_mono hchal hag hlog,
   old.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hlog
     (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
   old.2.2.2.of_same_hist id rfl (fun _ places => by
     rw [hag, hlog]
     exact TcpLayerTopRowSack.sackReport_dropped places inc.agreed _ hne _) rfl (Nat.le_refl _)
     (old.2.2.2.first_owed.frame_drop id id rfl rfl id (fun _ => Nat.le_refl _) rfl rfl rfl
       hag hlog hne)
     (fun hft => by
       rw [hag, hlog, TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process _ _ _ _ hne]
       exact old.2.2.2.sack_dups_le hft)
     (Nat.le_refl _)⟩

end CoreSteps

/-! ## A deadline at the clock's last value -/

/-- A deadline not reached at `now = seq.FAR` is `seq.FAR` (`seq::reached`). -/
theorem far_of_not_reached {x now : U64} (hn : now = seq.FAR)
    (h : ¬ (x.val ≤ now.val ∧ x.val < seq.FAR.val)) : x = seq.FAR := by
  have hle := TcpLayerTopTimersTickRow.u64_val_le_far x
  subst hn
  exact UScalar.eq_of_val_eq (by omega)

/-- The retransmission deadline of a row whose wake time (the least deadline) is not reached
at `now = seq.FAR` is `seq.FAR`. -/
theorem retransmit_far_of_wake {Bf Rn : Type} {row : conn.Conn Bf Rn} {now : U64}
    (hn : now = seq.FAR)
    (hwake : row.timers.wake.val = min row.timers.retransmit.val
      (min row.timers.ack.val (min row.timers.time_wait.val
        (min row.timers.persist.val row.timers.idle.val))))
    (h : ¬ (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)) :
    row.timers.retransmit = seq.FAR := by
  have w := far_of_not_reached hn h
  have hle := TcpLayerTopTimersTickRow.u64_val_le_far row.timers.retransmit
  have hmin := Nat.min_le_left row.timers.retransmit.val (min row.timers.ack.val
    (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val)))
  rw [w] at hwake
  exact UScalar.eq_of_val_eq (by omega)

section UnifiedOpenStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## Section 2: Unified classified open-data step (`openData_classified_step_records`) -/

/-- `RowRecords` preservation predicate for `.Go` steps on an open-data, CLOSING or LAST-ACK
row (`hasFin = false` or `true`): the row stays open, so its records are those of the row the
processed arrival leaves against the log it makes. -/
def OpenGoRowRecords (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
    {net : TcpProtoSpec.Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {bytes : Slice U8} {netR : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    {rest : List (CallsEv Msg)} {urg : Option Nat},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c → IsCloseOrOpenState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    LiveRecords deviceMtu (runsLaw laws) c inc →
    -- at the clock's last value the retransmission timer of a row with data in flight or a
    -- deferred first handoff is stopped: every finite deadline is reached at `seq.FAR` and the
    -- arrival's tick fired it, re-arming at `now.saturating_add(rto) = seq.FAR`
    (c.now = seq.FAR → (c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred) →
      c.timers.retransmit = seq.FAR) →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    -- the segment the ACK stage and the tail ran on is the processed arrival's, past the
    -- first check (`Outcome.ackStage`): no RST or SYN, ACK on, neither PAWS-rejected nor
    -- missing its TSopt, processed, its text inside the octets
    SegRel sg arv.segment →
    (arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true) →
    (rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs) →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    sg.at.val + sg.text.val ≤ bytes.length →
    -- the SACK blocks the run hands the ACK check are the decoded options' blocks, or none
    -- when SACK is off or the segment carries none (`runSack_arg`)
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
    ProcOut mem laws config key cookieKey deviceMtu s' cs l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
      (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg →
    RowRecords deviceMtu (runsLaw laws) c' inc' ∧ OrphanDeadlineStep c c' inc inc'

end UnifiedOpenStep

section ClosingTickSecondLookup

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## Section 3: Closing-tick second-lookup `ArriveOblPlus` (`arrive_open_tick_closed_plus`) -/


theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

theorem tcpObsEq_symm {a b : Tcp M Bf Rn Rw Ow} (h : TcpObsEq mem a b) :
    TcpObsEq mem b a := by
  refine ⟨?_, h.2.1.symm, fun j => (h.2.2 j).symm⟩
  have h1 := h.1
  conv_lhs => rw [← h1]

theorem tcpObsEq_trans {a b c : Tcp M Bf Rn Rw Ow}
    (h1 : TcpObsEq mem a b) (h2 : TcpObsEq mem b c) : TcpObsEq mem a c := by
  refine ⟨?_, h1.2.1.trans h2.2.1, fun j => (h1.2.2 j).trans (h2.2.2 j)⟩
  have e1 := h1.1; have e2 := h2.1
  conv_rhs => rw [← e2]
  conv_rhs => rw [← e1]

theorem keep_observed_rows {before seen actual : Tcp M Bf Rn Rw Ow} {f : TcpLayerTopInv.FlowTable}
    {opens : conn.Ends → Prop} (kept : TcpLayerTopJoin.RowsKept mem before seen opens)
    (obs : TcpObsEq mem { actual with flows := f } seen) : TcpLayerTopJoin.RowsKept mem before actual opens :=
  kept.trans (TcpLayerTopJoin.RowsRel.of_reads (fun _ => .refl) obs.2.1 fun j => .inl (obs.2.2 j))

theorem retiresWaits_of_observed_markers
    {before seen actual : Tcp M Bf Rn Rw Ow} {events : List (CallsEv Msg)} {f : TcpLayerTopInv.FlowTable}
    (stable : TcpLayerTopJoin.RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
      before seen)
    (obs : TcpObsEq mem { actual with flows := f } seen) :
    TcpLayerTopJoin.RetiresWaits mem before actual events := by
  have same : TcpLayerTopJoin.RowsRel mem (fun _ prior next => prior = next) seen actual :=
    .of_reads (fun _ _ => rfl) obs.2.1 fun j => .inl (obs.2.2 j)
  exact .of_stable (stable.comp same (fun _ _ _ _ marker eq => eq ▸ marker))

/-- Compose a prior `events` burst (at effective arrival clock `clock`) with a second-lookup
`TcpTopInvPlus` suffix (modulo `TcpObsEq`) into `ArriveOblPlus`. -/
theorem compose_arriveOblPlus_after_events_with
    {s sg sf : Tcp M Bf Rn Rw Ow} {l events suffix : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (b : Bl)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (arrived : Tcp.arrive_ready mem s now b = ok (.Done, sf))
    {f : TcpLayerTopInv.FlowTable} (obs : TcpObsEq mem { sf with flows := f } sg)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu sg (l ++ events ++ suffix) (h ++ .below b :: answer .Done))
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix clock.val clock.val) :
    ∀ {Evidence : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → Prop},
      Evidence sf (events ++ suffix) →
      TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
        (fun next log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu next log crossings ∧
          Evidence next (log.drop l.length)) s l h now b := by
  intro Evidence attached
  have relatedSf : TcpTopInvPlus mem laws config key cookieKey deviceMtu sf (l ++ (events ++ suffix))
      (h ++ .below b :: answer .Done) := by
    simpa only [List.append_assoc] using
      TcpLayerFlow.tcpTopInvPlus_with_flows (tcpTopInvPlus_of_obsEq obs related) sf.flows
  refine ⟨.Done, sf, arrived, trivial, .inl ⟨events ++ suffix, ⟨relatedSf, by simpa only [List.drop_left] using attached⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact priorAt event earlier time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  · intro impossible; cases impossible
  · intro _ impossible; cases impossible

theorem taken_after_events
    {s sg sf : Tcp M Bf Rn Rw Ow} {l events suffix : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (b : Bl)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (arrived : Tcp.arrive_ready mem s now b = ok (.Done, sf))
    {f : TcpLayerTopInv.FlowTable} (obs : TcpObsEq mem { sf with flows := f } sg)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu sg (l ++ events ++ suffix) (h ++ .below b :: answer .Done))
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
      (l ++ events) suffix clock.val clock.val) :
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  have relatedSf : TcpTopInvPlus mem laws config key cookieKey deviceMtu sf (l ++ (events ++ suffix))
      (h ++ .below b :: answer .Done) := by
    simpa only [List.append_assoc] using
      TcpLayerFlow.tcpTopInvPlus_with_flows (tcpTopInvPlus_of_obsEq obs related) sf.flows
  refine ⟨sf, events ++ suffix, arrived, relatedSf, ?_, ?_⟩
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact priorAt event earlier time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)

/-- The same as an arrival of either kind. -/
theorem compose_arriveOblPlus_after_events
    {s sg sf : Tcp M Bf Rn Rw Ow} {l events suffix : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (b : Bl)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (arrived : Tcp.arrive_ready mem s now b = ok (.Done, sf))
    {f : TcpLayerTopInv.FlowTable} (obs : TcpObsEq mem { sf with flows := f } sg)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu sg (l ++ events ++ suffix) (h ++ .below b :: answer .Done))
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
      (l ++ events) suffix clock.val clock.val) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b :=
  TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
    (taken_after_events now clock b clockBefore priorAt priorOnTime arrived obs related atTime onTime)

/-- Full-queue untaken second-lookup arm over `TcpTopInvPlus`. -/
theorem finish_open_due_untaken_plus
    {s after sf : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (control : MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
      (tcpReading.below (downs h) (.record b)))
    (arrived : Tcp.arrive_ready mem s now b = ok (.Done, sf))
    {f : TcpLayerTopInv.FlowTable} (obs : TcpObsEq mem { sf with flows := f } after)
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length)) s l h now b := by
  have positive : 0 < s.owed_len.val := by
    have cap := rel.clock_inv.owed_cap_pos
    rw [full, Slice.len_val]
    exact cap
  have offered : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) (h ++ [.offered b]) := by
    have hKept : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ events) (h ++ [.offered b]) := by
      refine ⟨kept.kept.allowed, ?_, ?_, ?_, ?_⟩
      · simpa [tookBelow_append, tookBelow] using kept.kept.below
      · simpa [tookAbove_append, tookAbove] using kept.kept.above
      · rw [ups_append]; change List.Forall₂ tcpReading.up (ups h ++ []) _; rw [List.append_nil]; exact kept.kept.up
      · rw [downs_append]; change List.Forall₂ tcpReading.down (downs h ++ []) _; rw [List.append_nil]; exact kept.kept.down
    exact ⟨hKept, kept.clock_inv, kept.host_queue, kept.witness, kept.only_logged, kept.opened⟩
  exact ⟨.Done, sf, arrived, trivial,
    Or.inr ⟨rfl, prepare positive, control, events,
      ⟨TcpLayerFlow.tcpTopInvPlus_with_flows (tcpTopInvPlus_of_obsEq obs offered) sf.flows,
        ⟨keep_observed_rows (TcpLayerTopJoin.RowsKept.refl after) obs,
          retiresWaits_of_observed_markers (.of_rows (fun _ _ => rfl) rfl) obs⟩⟩, atTime, onTime⟩⟩

end ClosingTickSecondLookup

section ResidualsAndEntry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## Section 5: Minimal residual bundle & drop-in `arrive_openData_plus` -/

/-- The open part of the `openData` matched-arrival leaf (carrying `TcpTopInvPlus` /
`RowsInvPlus` across both quiet and due arrivals, both `FIN = false` and `FIN = true`, and
both `CE = false` and `CE = true`): the processed open row's `RowRecords`
(`OpenGoRowRecords`). The deferred-R2 control on a full reset ring is read from the row
records (`fourTuple_deferred_controlOnly_of_plus`); the prepare step, the tick core, the
deferred tick receipt and the quiet / peer-FIN Go steps are parameters of
`arrive_openData_plus`, supplied by the top theorem's own inputs. -/
structure OpenDataArriveResidual (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  goRecords : (OpenGoRowRecords cookieKey deviceMtu)

end ResidualsAndEntry

#print axioms rowRecovery_nonProcess_open
#print axioms rowReads_nonProcess_open
#print axioms rowRecords_nonProcess_open
#print axioms compose_arriveOblPlus_after_events
end TcpLayerTopRowsInvPlusArriveOpenData
