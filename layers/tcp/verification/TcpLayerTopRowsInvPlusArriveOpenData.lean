import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopRowsInvPlusProc
import TcpLayerTopRowsInvPlusClose
import TcpLayerTopDataPhaseSelectPlus
import TcpLayerTopCloseArriveDuePlus
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopFrameHostDue
import TcpLayerTopDataArriveRst
import TcpLayerTopDataGeneralGo
import TcpLayerTopDataGeneralClassifyRun
import TcpLayerTopCloseArriveTwListener
import TcpLayerTopCloseArriveTwAccept
import TcpLayerTopCloseArriveOpenDueClose
import TcpLayerTopCloseArriveDue
import TcpLayerTopDataTakeFast
import TcpLayerTopChallengeWire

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
     in-order `<RST>` closing an open-data row (`RecordsInv` via `recordsInv_arrive_reset`).

2. **Section 2 — Unified classified open-data step (`openData_classified_step_records`):**
   * Handles both `hasFin = false` and `hasFin = true`, both quiet and post-kept-tick rows,
     discharging `.reset` and `.nonProc` unconditionally and routing `.ackStage/.Go` through
     `DataQuietGoPlusStep` / `PeerFinGoPlusStep` + `arrive_process_step_records_of_out`.

3. **Section 3 — Closing-tick second-lookup `ArriveOblPlus` (`arrive_open_tick_closed_plus`):**
   * Discharges all eight second-lookup arms after a closing `tick_row_for_take` on an
     open-data row directly into `ArriveOblPlus`: listener ignored, listener full-queue
     untaken, listener ACK reset, listener zero-MSS SYN reset, listener usable-MSS SYN accept
     (`listen_syn_accept_plus` via `recordsInv_accept_syn`), closed-port full-queue untaken,
     closed-port `<RST>` drop, and closed-port non-`<RST>` reset.

4. **Section 4 — Quiet and due open-data arrival over `TcpTopInvPlus`:**
   * `openData_quiet_arrive_plus`: quiet open-data arrivals via
     `TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records`.
   * `openData_due_arrive_plus`: due open-data arrivals unifying `ce = true` and `ce = false`
     (`take_route` + `fold`), `peerFin_due_tick_plus`, `arrive_open_tick_closed_plus`, and
     `openData_classified_step_records`.

5. **Section 5 — Minimal residual bundle & drop-in `arrive_openData_plus`:**
   * `OpenDataArriveResidual`: packages only the genuine inner residuals (`PrepareTotal`,
     due-tick sound/deferred residuals, `DataQuietGoLeafResidual` + `RowRecords`, and
     `PeerFinGoInputsResidual` + `RowRecords`).
   * `arrive_openData_plus`: exact drop-in discharge matching `ArriveMatchedLeaves.openData`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopTimersChosen (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRtoOk (TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopTimersTickResidual (TickRecordSoundResidual)
open TcpLayerTopTimersTickHeldFuture (NoUnansweredOneSmssEce)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusArrive
open TcpLayerTopRowsInvPlusProc TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopDataKept TcpLayerTopDataTake TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcHostRx TcpLayerTopDataRfcReact
open TcpLayerTopDataArrivePrep TcpLayerTopDataArriveRfcCore TcpLayerTopDataArriveRst
open TcpLayerTopDataArriveQuiet (effNow_route_eq fin_bit_u8_false_of_nat flags_fin_false_of_u8
  arrive_open_with_open_data_reduce_and_total)
open TcpLayerTopDataArriveQuietInputs (DataQuietGoPlusStep sackUsed_ce_back recordsInv_of_now_bump
  tcpTopInvPlus_of_obsEq tcpTopInvPlus_clock_step)
open TcpLayerTopDataArriveQuietResidual (DataQuietGoLeafResidual dataQuietGoPlusStep_of_leaf)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue ClosingTickCloses idle_close_control_guard)
open TcpLayerTopCloseArriveOpenDueClose (open_due_controlOnly open_after_closing_tick_lookup open_tick_closes)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_ack_always_go
  take_general_open_ticked take_general_open_ticked_closed fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (take_general_open_after_kept_tick_row
  take_general_open_after_kept_tick_closed)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinGoInputsResidual PeerFinGoPlusStep
  peerFinGoPlusStep_of_inputsResidual)
open TcpLayerTopCloseArriveDuePlus (TickDeferredPlusReceipt peerFin_due_tick_plus)
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeConnOps TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog TcpLayerTopHandshakeArriveDispatch TcpLayerTopHandshakeListenSynTrace
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue
open TcpLayerTopCloseArriveTwListener (listener_dispatch ends_pair listener_row_reads OfferTimestampsRead)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusArriveOpenData

/-! ## Section 1: Open-data `RowRecords` & `RecordsStep` primitives (`Go`, `nonProc`, `reset`) -/

section ClassifierPlus

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem ite_ne_process' (b : Bool) :
    (if b = true then RxAction.replyAck else RxAction.dropSilent) ≠ .process := by
  cases b <;> decide

private theorem limit_eq' : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide

/-- Open-row classifier outcome carrying exact `ecn.ece_owed` and RFC 5961 challenge-window
witnesses on every `nonProc` branch for unconditional `RowReads` preservation. -/
inductive OutcomePlus (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState)
    (t : Nat) (bts : Bytes) (arv : Arrival) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (reply : arrive.Reply) : Prop where
  | nonProc (act : RxAction) (throttled : Bool)
      (hnone : reply = .None)
      (hact : act = .dropSilent ∨ act = .replyAck)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p
        (openRxWithThrottle c t bts arv act false rs.queued none throttled))
      (hrow : NonProcRow c c')
      (hece : c'.ecn.ece_owed = c.ecn.ece_owed)
      (hchal : c'.challenge = c.challenge ∨
        ∃ after_ch, conn.Conn.owe_challenge_ack iR iM eR eM c = ok after_ch ∧
          c'.challenge = after_ch.challenge ∧
          (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
            ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
              challengeAnswered (tcpLocalConfigOf rb' k') a p
                (openRxWithThrottle c t bts arv act false rs.queued none throttled) = true))
      (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
      (hthrottle : throttled = true → act = .dropSilent ∧
        ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
          challenged.incarnation.ack_owed = false)
  | reset (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv .reset false rs.queued none))
      (hseq : arv.segment.header.seq = rxRcvNxt c)
      (hrst : arv.segment.header.flags.rst = true)
  | ackStage
      (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
      (hflags : arv.segment.header.flags.rst = false ∧
        arv.segment.header.flags.syn = false ∧ arv.segment.header.flags.ack = true)
      (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf rb key) a p
        (openRx c t bts arv .process ceHon q samp))
      (hstep : ∃ ack step c2,
        arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, c2) ∧
        seq.lift_seq c.send.una sg.ack = ok ack ∧
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val ∧
        (step ≠ .Go → reply = .None ∧ c' = c2) ∧
        (step = .Go → ∃ c3, arrive.Conn.heard iR iM eR eM c2 = ok c3))
      (hchecks : missingStamp c sg = false ∧ ChecksPass iR iM eR eM c sg)

private theorem challenge_answered_of_available
    (a : Agreed) (p : List Event) (c after_ch : conn.Conn B E) (rs : ReceiveState)
    (t : Nat) (bts : Bytes) (arv : Arrival)
    (hph : phase a p = .synchronized)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hflag : arv.segment.header.flags.rst = true ∨
      (arv.segment.header.flags.syn = true ∧ arv.segment.header.flags.rst = false))
    (howe : conn.Conn.owe_challenge_ack iR iM eR eM c = ok after_ch)
    (sent : Bool) (ch : conn.ChallengeLimit)
    (hframe : after_ch = { c with incarnation.ack_owed := if sent then true else c.ack_owed,
                                  incarnation.challenge := ch })
    (havail : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true) :
    ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
      let bit := after_ch.incarnation.ack_owed
      let act := if bit then RxAction.replyAck else .dropSilent
      challengeAnswered (tcpLocalConfigOf rb' k') a p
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
  have hrst5961 : (tcpLocalConfigOf rb' k').rfc5961Rst = true := rfl
  have hsyn5961 : (tcpLocalConfigOf rb' k').rfc5961Syn = true := rfl
  unfold challengeAnswered
  simp only [hph, hbit, ↓reduceIte, openRxWithThrottle, openRx, hv1b, hv2b,
    hrst5961, hsyn5961, beq_self_eq_true, Bool.or_true, Bool.true_and, Bool.and_true]
  rcases hflag with hr | ⟨hs, hnr⟩
  · simp [hr]
  · simp [hs, hnr]

private theorem classify_checked_ack_plus (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr' : (Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false) (hm' : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg) (hpost : PostSyn iR iM eR eM c sg c)
    (hack : (Flags.ofNat sg.flags.val).ack = true)
    (hrs : arv.segment.header.flags.rst = false) (hss : arv.segment.header.flags.syn = false)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
      (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
        (arv.segment.header.seq = rxRcvNxt c ∨
          (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1)))) :
    OutcomePlus iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have has : arv.segment.header.flags.ack = true := by rw [hseg.flags]; exact hack
  obtain ⟨step, c2, hstep, hng, hg⟩ :=
    aogw_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hm' hpass hpost hack
  have hcycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by rw [← hcycle]; exact Nat.le_trans env.iss_lo env.iss_le_una
  have hUnaLim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hU2 : c.send.una.val < 2 ^ 62 := by rw [← limit_eq']; exact hUnaLim
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;>
      exact Nat.lt_of_le_of_lt env.flight_le (by decide)
  have hspan : c.send.max.val ≤ c.send.una.val + 1073741826 := calc
    _ = c.send.max.val - c.send.una.val + c.send.una.val := (Nat.sub_add_cancel env.una_le_max).symm
    _ ≤ 1073741826 + c.send.una.val := Nat.add_le_add_right env.flight_le _
    _ = _ := Nat.add_comm _ _
  obtain ⟨ack, step', c2', hstep', hack_l, hout, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (Nat.lt_of_le_of_lt env.iss_le_una hUnaLim)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      hUnaLim env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hstep] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep')
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''; obtain rfl := ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState a p).una (sndState a p).nxt
      (sndState a p).maxWnd arv.segment.header.ack =
      (if c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val
       then .process else .replyAck) := by
    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack, hackv]
    exact ackAction_open _ _ _ _ hU env.una_le_max hspan env.max_window_le hw
  by_cases hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val
  · refine OutcomePlus.ackStage ⟨hv1, hv2⟩ ⟨hrs, hss, has⟩ (fun ceHon q samp => ?_)
      ⟨ack, step, c2, hstep, hack_l, hrange.1, hrange.2, hng, fun hs => (hg hs).1⟩ ⟨hm', hpass⟩
    refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
    refine synced_ack rb key a p _ _ env.phase hrs hss has ?_
    show RxAction.process = ackAction true false (sndState a p).una (sndState a p).nxt
      (sndState a p).maxWnd arv.segment.header.ack
    rw [haa, ite_eq_left_of_eq_true _ _ (eq_true hrange)]
  · have houtside : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      by_cases hlo : c.send.una.val - c.send.max_window.val ≤ ack.val
      · exact Or.inr (Nat.lt_of_not_ge (fun hhi => hrange ⟨hlo, hhi⟩))
      · exact Or.inl (Nat.lt_of_not_ge hlo)
    obtain ⟨hst_d, hc2⟩ := hout houtside
    subst hst_d hc2
    obtain ⟨hrep, hcc⟩ := hng (by intro hh; cases hh)
    rw [hcc]
    refine OutcomePlus.nonProc .replyAck false hrep (Or.inr rfl) ?_
      (NonProcRow.owing env.cold env.challenge_le true (true || c.owes) (fun _ => rfl) (fun _ => by simp))
      rfl (Or.inl rfl) (fun _ => ⟨by simp, rfl⟩) (by simp)
    refine recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc
      .replyAck false false (by decide) (fun hh => by cases hh) ?_
    refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
    refine synced_ack rb key a p _ _ env.phase hrs hss has ?_
    show RxAction.replyAck = ackAction true false (sndState a p).una (sndState a p).nxt
      (sndState a p).maxWnd arv.segment.header.ack
    rw [haa, ite_eq_right_of_eq_false _ _ (eq_false hrange)]

/-- Classifier for `arrive_open_general_with` on an open row, carrying exact `ecn.ece_owed`
and RFC 5961 challenge-window witnesses on every `nonProc` branch. -/
theorem classify_general_plus (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    OutcomePlus iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq'] at this; exact this
  have hns : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun act ceHon q samp => env.eff_wnd _ rfl rfl
  have hunproc := fun act ceHon throttled (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc act ceHon throttled hne hce1 hact
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    obtain ⟨hrep, hreset⟩ := aogw_rst iR iM eR eM c sg bytes sack sack_len ce reply c' h hr
    have hmiss : rxMissing c arv.segment = false := by simp [rxMissing, hrs]
    have hrej : rxPawsRej c arv.segment = false := by simp [rxPawsRej, hrs]
    have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
      unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
      unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    obtain ⟨_, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq env.next_lo hB2
      env.wnd_le hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · refine OutcomePlus.reset hrep ?_ hq hrs
      refine hunproc .reset false false (by decide) (fun hh => by cases hh) ?_
      exact actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
        (synced_rst_at rb key a p _ _ env.phase hrs hq rfl)
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · obtain ⟨c1, howe, hc'⟩ := a2 hq' (by rw [hsub]; exact hw)
        obtain ⟨c1', howe', sent, ch, hc1, _, _, hle⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
        rw [howe] at howe'; obtain rfl := ok_inj howe'
        subst hc1
        obtain ⟨hrow, _, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hle
        rw [← hc'] at hrow hreply
        let challenge : conn.Conn B E :=
          { c with incarnation.ack_owed := if sent then true else c.ack_owed
                   incarnation.challenge := ch }
        let bit := challenge.incarnation.ack_owed
        let act := if bit then RxAction.replyAck else .dropSilent
        refine OutcomePlus.nonProc act (!bit) hrep (by dsimp [act]; split <;> simp)
          ?_ hrow (by rw [hc'])
          (Or.inr ⟨challenge, howe, by rw [hc'], fun havail =>
            challenge_answered_of_available a p c challenge rs t bts arv env.phase hv1 hv2
              (Or.inl hrs) howe sent ch rfl havail⟩)
          hreply ?_
        · refine hunproc act false (!bit) (ite_ne_process' _) (by simp) ?_
          refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
          refine synced_rst_challenge rb key a p _ _ hrs hq ?_ (challengeOk_of rb key bit)
          change rstInCurrentWindow 0 (effectiveRcvWnd a p (openRx c t bts arv act false rs.queued none))
            ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
          rw [heff]; exact hw
        · intro held
          have noAck : challenge.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], challenge, howe, noAck⟩
      · have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]
        refine OutcomePlus.nonProc .dropSilent false hrep (Or.inl rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id)
          rfl (Or.inl rfl) (fun hh => by cases hh) (by simp)
        refine hunproc .dropSilent false false (by decide) (fun hh => by cases hh) ?_
        refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
        refine synced_rst_drop rb key a p _ _ hrs hq ?_ rfl
        rw [openRxWithThrottle_false, heff]; exact hw
  · have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
    by_cases hm : missingStamp c sg = true
    · obtain ⟨hrep, hcc⟩ := aogw_missing iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm
      rw [hcc]
      have hmiss : rxMissing c arv.segment = true := by rw [← missingStamp_eq c hseg hrs]; exact hm
      have hv : rxVerd c arv.segment = .dropMissingTs := by simp [rxVerd, hmiss]
      refine OutcomePlus.nonProc .dropSilent false hrep (Or.inl rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id)
        rfl (Or.inl rfl) (fun hh => by cases hh) (by simp)
      exact hunproc .dropSilent false false (by decide) (fun hh => by cases hh)
        (actionOk_missing rb key a p _ env.phase env.time_wait hv rfl)
    · have hm' : missingStamp c sg = false := Bool.eq_false_iff.mpr hm
      have hmiss : rxMissing c arv.segment = false := by rw [← missingStamp_eq c hseg hrs]; exact hm'
      obtain ⟨L, W, isAcc, ls, hL, hW, hacc, hls, hpaws_case, hout_case⟩ :=
        aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm'
      obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW] at hW'; obtain rfl := ok_inj hW'
      have hacc_eq : isAcc = rxInWin c arv.segment :=
        acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
      have hzw_iff := zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls
      have hprej := pawsRejects_eq c hseg
      by_cases hp : pawsRejects c sg = true
      · obtain ⟨hrep, hcc⟩ := hpaws_case hp
        rw [hcc]
        have hrej : rxPawsRej c arv.segment = true := by rw [← hprej]; exact hp
        have hv : rxVerd c arv.segment = .rejectSendAck := by simp [rxVerd, hmiss, hrej]
        refine OutcomePlus.nonProc .replyAck false hrep (Or.inr rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
          rfl (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) (by simp)
        exact hunproc .replyAck false false (by decide) (fun hh => by cases hh)
          (actionOk_reject rb key a p _ env.phase env.time_wait hv rfl)
      · have hp' : pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
        have hrej : rxPawsRej c arv.segment = false := by rw [← hprej]; exact hp'
        have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        by_cases hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true
        · have hpass : ChecksPass iR iM eR eM c sg := by
            refine ⟨hp', fun L' W'' isAcc' ls' hL' hW'' hacc' hls' => ?_⟩
            rw [hL] at hL'; obtain rfl := ok_inj hL'
            rw [hW] at hW''; obtain rfl := ok_inj hW''
            rw [hacc] at hacc'; obtain rfl := ok_inj hacc'
            rw [hls] at hls'; obtain rfl := ok_inj hls'
            exact hgo
          have hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
              (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
                (arv.segment.header.seq = rxRcvNxt c ∨
                  (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1))) := by
            rcases hgo with hg | hg
            · exact Or.inr (Or.inl (by rw [← hacc_eq]; exact hg))
            · obtain ⟨hw0, hsy, hsq⟩ := hzw_iff.mp hg
              refine Or.inr (Or.inr ⟨hw0, hsy, ?_⟩)
              rcases hsq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h2, h1⟩
          by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
          · have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
            obtain ⟨hrep, hsy1⟩ :=
              aogw_syn_handled iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm' hpass hsyn
            obtain ⟨c2, hsy2, sent, ch, hc2, _, _, hle, hchallenge⟩ :=
              TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_sync_spec iR iM eR eM c sg hns env.next_lim
            rw [hsy1] at hsy2; obtain rfl := ok_inj hsy2
            rw [hc2]
            obtain ⟨hrow, _, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hle
            let challenge : conn.Conn B E :=
              { c with incarnation.ack_owed := if sent then true else c.ack_owed
                       incarnation.challenge := ch }
            let bit := challenge.incarnation.ack_owed
            let act := if bit then RxAction.replyAck else .dropSilent
            refine OutcomePlus.nonProc act (!bit) hrep (by dsimp [act]; split <;> simp)
              ?_ hrow rfl
              (Or.inr ⟨challenge, hchallenge, rfl, fun havail =>
                challenge_answered_of_available a p c challenge rs t bts arv env.phase hv1 hv2
                  (Or.inr ⟨hss, hrs⟩) hchallenge sent ch rfl havail⟩)
              hreply ?_
            · refine hunproc act false (!bit) (ite_ne_process' _) (by simp) ?_
              refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
              exact synced_syn rb key a p _ _ env.phase hrs hss (challengeOk_of rb key bit)
            · intro held
              have noAck : challenge.incarnation.ack_owed = false := by simpa [bit] using held
              exact ⟨by simp [act, bit, noAck], challenge, hchallenge, noAck⟩
          · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
            have hss : arv.segment.header.flags.syn = false := by rw [hfl]; exact hsyn'
            have hpost : PostSyn iR iM eR eM c sg c := ⟨hsyn', rfl⟩
            by_cases hack : (Flags.ofNat sg.flags.val).ack = true
            · exact classify_checked_ack_plus rb key net lwB lwE env t bts arv hseg ht hrecv hdisc
                h hr' hunsent hm' hpass hpost hack hrs hss hv1 hv2 hpass_spec
            · have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
              have has : arv.segment.header.flags.ack = false := by rw [hfl]; exact hack'
              obtain ⟨hrep, hcc⟩ :=
                aogw_no_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hm' hpass hpost hack'
              subst c'
              refine OutcomePlus.nonProc .dropSilent false hrep (Or.inl rfl) ?_
                (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id)
                rfl (Or.inl rfl) (fun hh => by cases hh) (by simp)
              refine hunproc .dropSilent false false (by decide) (fun hh => by cases hh) ?_
              refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
              exact synced_no_ack rb key a p _ _ hrs hss has rfl
        · have hgo' : isAcc = false ∧ zeroWindowAllow c sg W ls = false := by
            constructor
            · cases hh : isAcc with | false => rfl | true => exact absurd (Or.inl hh) hgo
            · cases hh : zeroWindowAllow c sg W ls with | false => rfl | true => exact absurd (Or.inr hh) hgo
          obtain ⟨hrep, crossed, hcrossed, htwa⟩ := hout_case hp' hgo'.1 hgo'.2
          simp only [TcpLayerArrive.crossing_arrived_inactive iR iM eR eM
            { c with owes := true, incarnation.ack_owed := true } sg (Or.inl hns), ite_self] at hcrossed
          obtain rfl := (ok_inj hcrossed).symm
          obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
            { c with owes := true, incarnation.ack_owed := true } c' sg.flags sg.seq
            sg.text hB2 htwa
          have hcc : c' = { c with owes := true, incarnation.ack_owed := true } :=
            htw2 (fun hh => hntw hh.1)
          rw [hcc]
          have hinw : rxInWin c arv.segment = false := by rw [← hacc_eq]; exact hgo'.1
          have hv : rxVerd c arv.segment = .outsideWindow := by simp [rxVerd, hmiss, hrej, hinw]
          refine OutcomePlus.nonProc .replyAck false hrep (Or.inr rfl) ?_
            (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
            rfl (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) (by simp)
          refine hunproc .replyAck false false (by decide) (fun hh => by cases hh) ?_
          refine actionOk_outside rb key a p _ env.phase env.time_wait
            (by show rxVerd c arv.segment ≠ _; rw [hv]; decide)
            (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hrs hinw ?_ rfl
          rintro ⟨hw0, hsy, hsq, hu⟩
          have : zeroWindowAllow c sg W ls = true := hzw_iff.mpr ⟨hw0, hsy, Or.inl ⟨hsq, Or.inr hu⟩⟩
          rw [hgo'.2] at this; cases this

end ClassifierPlus

section CoreSteps

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`ProcOut` + `RowRecords` gives a carried `RecordsStep`.**
Discharges `ReopenKept` unconditionally from `ProcRowOk.from_tw_clear`. -/
theorem arrive_process_step_records_of_out
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hout : ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now) at_ row row' init inc x m rest inc' urg)
    (hrecords : RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row' inc')
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row')) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧
    OnTime r l es t t ∧
    RecordsStep mem laws config key s cs s' (l ++ es) := by
  have ht_eq : (tcpHostForm config.receive_bytes key).clock l now = s'.clock.val := by
    rw [hs'_clk, hrel.clock_inv.clock_eq]
    rfl
  refine arrive_process_step_records (cs' := Function.update cs (slotRecordId at_ row) (init ++ [inc']))
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal
    (fun hnone e he r hqr => by
      obtain ⟨n, hsome, _⟩ := hout.rest_reports e he r hqr
      rw [hnone] at hsome; cases hsome)
    hout.rest_urgent
    (by simp) (fun n hne => by simp [hne])
    hout.reads hout.carried hout.syns hout.acks
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at
    hout.gen hout.ends hout.not_closed hout.not_listen (by rw [← ht_eq]; exact hout.now_le)
    hout.deferred hout.reports_none hout.reports_some hout.advice hout.ok hrecords
    (fun _ hftw => by rw [hout.ok.from_tw_clear] at hftw; cases hftw)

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
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecovery row inc)
    (hne : x.d.action ≠ .process)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowRecovery (owing row ak ow ch ece cm) inc' := by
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
  refine
    { newreno_sync := fun hf hsyn => by
        rw [hag, hlog, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact old.newreno_sync hf hsyn
      limited_sync := fun hf hest hep hdup => by
        change established inc'.agreed (proj (entries inc'.log)) = true at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
          TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup] at hdup
        simp only [Bool.false_eq_true, ↓reduceIte] at hdup
        rw [hag, hlog, limitedSent_snoc_received_old _ _ x m hno_ack]
        exact old.limited_sync hf hest hep hdup
      retrans_origin_sync := fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := old.retrans_origin_sync hf hflt
        rw [hag, hlog, hpos_eq, hord_eq _ hp, hcnt_eq _ hp]
        exact ⟨hp, hs, hc⟩
      rto_sync := fun hf hsyn rp hrp => by
        rw [hag, hlog, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, hno_ack] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrp
          exact old.rto_sync hf hsyn rp (hr0.trans hrp)
      handoff_sync := fun hf hidle => by
        obtain ⟨hd, hn⟩ := old.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag, hlog, hdef_eq]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        rw [hag, hlog, hdef_eq, hpos_eq, hcnt_eq _ hpos]
        exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
      syn_resent_timeout := TcpLayerTopRowRecovery.synResentTimeout_of_same old id rfl
        (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
      karn_before := TcpLayerTopRowRecovery.karnBefore_snoc old.karn_before id rfl rfl rfl rfl hag hlog
        (fun _ _ h => by cases h)
      rto_est_sync := TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync id rfl
        (by rw [hag, hlog]; exact TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc _ _ _ _
          (fun _ _ h => by cases h) (fun _ h => by cases h))
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync id rfl
        (by
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          change ((txs inc'.proto).filter _).getLast?.map _ = ((txs inc.proto).filter _).getLast?.map _
          rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])
      karn_after := karnAfter_snoc old.karn_after id rfl rfl rfl rfl hag hlog
        (fun _ _ h => by cases h) }

/-- `RowReads` preserved across any open-data `owing` non-`.process` arrival. -/
theorem rowReads_nonProcess_open {row : conn.Conn Bf Rn}
    {ak ow ece : Bool} {ch : conn.ChallengeLimit} {cm : U8}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowReads row inc)
    (hopen : IsOpenDataState row.state)
    (hpeer : (peerSyn inc.proto).isSome = true)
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
            challengeAnswered (tcpLocalConfigOf rb' k') inc.agreed inc.proto x = true))
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowReads (owing row ak ow ch ece cm) inc' := by
  have hne := open_data_state_ne hopen
  have hft := open_data_has_four_tuple hopen
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have notSynRecv : (owing row ak ow ch ece cm).state ≠ .SynReceived := hne.2.2.2.1
  obtain ⟨wnd, marker⟩ := unsent_of_not (Or.inl notSynRecv)
  refine
    { ka_off_probes := kaOffProbes_of_same old.ka_off_probes rfl rfl rfl
      tw_probes_zero := twProbesZero_of_not_tw hne.2.1
      ecn_off_quiet := ecnOffQuiet_of_same old.ecn_off_quiet rfl rfl hece
      ecn_may_mark := ecnMayMark_of_mono old.ecn_may_mark rfl rfl (fun hm => by
        rw [hproto]
        exact ecnMayMark_append inc.proto [.received x] (by simp [txs, Event.tx?]) hm)
      tw_no_handoff := twNoHandoff_of_not_tw hne.2.1
      challenge_sync := by
        rw [hag, hlog]
        rcases hchal with hsame | ⟨after_ch, howe, hceq, hrec⟩
        · exact challengeSync_of_append old.challenge_sync rfl (Nat.le_refl _) hsame
        · intro _
          have oldCh := old.challenge_sync hft
          refine ⟨?_, fun rb' k' => ?_⟩
          · have h1 := (TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
              (lcfg := tcpLocalConfigOf config.receive_bytes key) (a := inc.agreed) (tr := entries inc.log) (x := x) (m := m)
              howe hxt oldCh.1 (oldCh.2 config.receive_bytes key)
              (fun hav => hrec hav config.receive_bytes key)).1
            change ch.window_ms.val ≤ row.now.val
            rw [hceq]
            have hnow_eq : after_ch.now = row.now := by
              obtain ⟨res, howe', _, _, hfr, -⟩ :=
                TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row
              rw [howe] at howe'; obtain rfl := ok_inj howe'; rw [hfr]
            rwa [hnow_eq] at h1
          · have h2 := (TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
              (lcfg := tcpLocalConfigOf rb' k') (a := inc.agreed) (tr := entries inc.log) (x := x) (m := m)
              howe hxt oldCh.1 (oldCh.2 rb' k') (fun hav => hrec hav rb' k')).2
            change ch.count.val ≤ _
            rw [hceq]
            exact h2
      syn_sent := synSent_of_not_synSent hne.2.2.2.2
      probe_sync := probeSync_of_same old.probe_sync rfl rfl rfl
        (by rw [hag, hproto, TcpLayerTopRowsInvPlusClose.effProbeAny_snoc_received])
      crossing_taken := crossingTaken_of_not_synRecv notSynRecv
      crossing_awaited := crossingAwaited_of_not_synRecv notSynRecv
      unsent_wnd := wnd
      unsent_crossing := marker
      awaited_syns := awaitedSyns_of_not_synRecv notSynRecv
      reopened_settled := reopenedSettled_of_not_synRecv notSynRecv
      fin_ack_owed := finAckOwed_of_same old.fin_ack_owed rfl rfl rfl hack_mono
      awaited_fresh := awaitedFresh_of_not_synRecv notSynRecv
      synrecv_max := synRecvMaxLe_of_not_synRecv notSynRecv
      awaited_open := awaitedOpen_of_not_synRecv notSynRecv
      awaited_quiet := awaitedQuiet_of_not_synRecv notSynRecv
      syn_unseen := synUnseen_of_same old.syn_unseen rfl rfl rfl rfl
      synack_head := synackHead_of_synced old.synack_head rfl hag [.received x] hproto hpeer
      shift_off := shiftOff_of_agreed old.shift_off rfl rfl
      closing_no_text := closingNoText_of_same old.closing_no_text rfl rfl rfl rfl }

/-- `RowRecords` preserved across any open-data `owing` non-`.process` arrival. -/
theorem rowRecords_nonProcess_open {row : conn.Conn Bf Rn}
    {ak ow ece : Bool} {ch : conn.ChallengeLimit} {cm : U8}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecords (runsLaw laws) row inc)
    (hopen : IsOpenDataState row.state)
    (hpeer : (peerSyn inc.proto).isSome = true)
    (hne : x.d.action ≠ .process)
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
            challengeAnswered (tcpLocalConfigOf rb' k') inc.agreed inc.proto x = true))
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowRecords (runsLaw laws) (owing row ak ow ch ece cm) inc' :=
  ⟨rowRecovery_nonProcess_open old.1 hne hag hlog,
   rowReads_nonProcess_open (mem := mem) (config := config) (key := key)
     old.2.1 hopen hpeer hxt hece hack_mono hchal hag hlog,
   old.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hlog
     (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
   old.2.2.2.of_append id rfl hlog
     (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)⟩

/-- **Carried non-`.process` arrival step on an open-data row (`RecordsStep` + `TcpTopRel`).**
Uses `TcpLayerTopRowsInvPlusProc.arrive_process_step_records` with `rest := []`, `urg := none`
and `rowRecords_nonProcess_open`. -/
theorem arrive_nonProcess_step_records
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {ak ow ece : Bool} {ch : conn.ChallengeLimit} {cm : U8}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hopen : IsOpenDataState row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : IsNonProcessReply x.d.action)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hrow_now : x.t = row.now.val)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some (owing row ak ow ch ece cm)))
    (hece_eq : ece = row.ecn.ece_owed)
    (hchal_le : ch.count.val ≤ row.settings.challenge_limit.val)
    (hchal_sync : ch = row.challenge ∨
      ∃ after_ch, conn.Conn.owe_challenge_ack
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row = ok after_ch ∧
        ch = after_ch.challenge ∧
        (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable row = true →
          ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
            challengeAnswered (tcpLocalConfigOf rb' k') inc.agreed inc.proto x = true))
    (hnow' : row.now.val ≤ s'.clock.val)
    (hdef' : (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold' : ColdMaskSound (owing row ak ow ch ece cm))
    (howes_mono : row.owes = true → ow = true)
    (hack_mono : row.ack_owed = true → ak = true)
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred (owing row ak ow ch ece cm))
    (hreply_ack : x.d.action = .replyAck → ak = true)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ ece = true) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    RecordsStep mem laws config key s cs s' (l ++ [ev]) := by
  intro r t nm ev
  let row' : conn.Conn Bf Rn := owing row ak ow ch ece cm
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hne := isNonProcessReply_ne_process hact
  have hft : HasFourTuple row.state := open_data_has_four_tuple hopen
  have hne_st := open_data_state_ne hopen
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]
    rcases hopen with h0 | h0 | h0 | h0 <;> simp [rowPhase, h0]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hphase]; nofun
  have hpeer := TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized _ _ hphase
  have hclk := hrel.clock_inv
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    rw [← hclk.clock_eq]
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hproto_inc' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) =
      proj (entries (inc.carried ++ inc.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
  have hent_inc' : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hinc_ok0 := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hwf0 := hRows.slot_wf at_ row hslot
  have hft_wf0 := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 :=
    ⟨hft_wf0.2.1, Nat.le_trans hft_wf0.2.2.1 hft_wf0.2.2.2.1, hft_wf0.2.2.2.2.2.1⟩
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnil := hmatch0.unsent_syn_no_syns hft heq_im
      have hnone := sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      rw [hnone] at hiss_some; cases hiss_some
  -- 1. `inc'.Ok` and `HostReads`:
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    obtain ⟨net, hnet, hown_ok, htr0⟩ := hinc_ok0
    refine ⟨net, hnet, ?_, ?_⟩
    · intro e0 he0
      simp only [inc', List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown_ok e0 he0
      · trivial
    · have hvalid0 := htr0.2.2.2.2.1
      have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
        intro y hy
        have h1' := inc_entries_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem y hy
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t
      have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
        intro last0 hl0
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem last0
          (List.mem_of_getLast? hl0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t
      have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
        have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hmatch0.in_names inc hinc_mem
        unfold ConnectionPortsOk; dsimp only
        have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
            | .sent s0 => some (s0.seg.header.srcPort, s0.seg.header.dstPort)
            | .received r0 => some (r0.seg.header.dstPort, r0.seg.header.srcPort)
            | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
          intro q hq
          obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
          rcases List.mem_append.mp he with he | he
          · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
            cases en with
            | sent s0 n0 =>
              simp [Entry.event?] at hev; subst hev; simp only [Option.some.injEq] at hfe
              have h1 := hp_mem.1 s0 n0 hen; rw [← hfe, h1.1, h1.2.1]
            | received r0 m0 =>
              simp [Entry.event?] at hev; subst hev; simp only [Option.some.injEq] at hfe
              have h1 := hp_mem.2 r0 m0 hen; rw [← hfe, h1.1, h1.2.1]
            | wire w =>
              simp [Entry.event?] at hev; subst hev
              have hsh := htr0.1 (.wire w) hen; cases w <;> simp at hsh hfe
            | user _ uc => cases uc <;> simp [Entry.event?] at hev; subst hev; simp at hfe
            | _ => simp [Entry.event?] at hev
          · simp only [List.mem_singleton] at he; subst he; simp only [Option.some.injEq] at hfe
            rw [← hfe, hfits.1, hfits.2.1]
        intro a ha b hb; rw [hall a ha, hall b hb]
      have hss := hmatch0.state_sync hft
      have hntw_p : timeWait inc.agreed inc.proto = false := by
        rw [hss.1]; cases hs : row.state <;> first | exact absurd hs hne_st.2.1 | rfl
      have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
        rw [hss.2.2.1, hss.2.2.2]; cases hs : row.state <;> simp
      have hvalid' := validTraceUntimed_snoc_nonProcess_open hvalid0 hmatch0.not_ended
        hmatch0.not_awaiting_rst hmatch0.not_pending_abort hnla_p hntw_p
        hports' rfl htime_p hne hnc (hrecv net hnet)
      have hloc_net : m.localAddress = net.localAddress := by
        rw [hfits.2.2]
        unfold network at hnet
        cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
          simp [hla, hra] at hnet <;> (subst hnet; rfl)
      rw [show entries inc'.toConn.log = entries inc.log ++ [.received x m] from hent_inc']
      exact endpointTraceUntimed_snoc_nonProcess_open htr0 hmatch0.no_pending_obl
        hmatch0.not_ended hntw_p hchallenge hph_ne htime_tr hvalid' hloc_net hretRoute
        hmatch0.no_abort_call hne hflt_at
  have hreop_nm' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) :=
    incReopens_snoc_last_nonProcess
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hact
      (fun net hnet => by
        obtain ⟨net0, hnet0, _, htr'⟩ := hinc'_ok
        rw [show inc'.pair = inc.pair from rfl, hnet] at hnet0
        obtain rfl := Option.some.inj hnet0
        have h1 := htr'.2.2.2.2.1
        rw [show proj (entries inc'.log) = inc.proto ++ [.received x] from hproto_inc'] at h1
        exact h1)
      (fun prev hprev e0 he0 => by
        have hmem_p : prev ∈ cs nm := by rw [hcs_nm]; exact List.mem_append_left _ hprev
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names prev hmem_p e0
          (List.mem_of_getLast? he0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t)
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append]
    exact hostReads_snoc_conn_received hR hmatch0.in_names hcs_nm hmatch0.not_ended hph_ne
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hinc'_ok hfits ⟨by rcases hact with h0 | h0 <;> simp [h0], by rcases hact with h0 | h0 <;> simp [h0]⟩
      hreop_nm' hdispatch
  -- 2. `RowMatchesInc` on `row'`:
  have hrn : row.state ≠ .SynSent → ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next := by
    intro hne_ss rs hrs
    obtain ⟨net0, hnet0, _, _⟩ := hinc_ok0
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]
      rcases hopen with h0 | h0 | h0 | h0 <;> simp [rowPhase, h0]
    have hro := ((hrecv net0 hnet0).2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    rowMatchesInc_snoc_nonProcess_open (bufLaw laws) (runsLaw laws) hft hmatch0 hact hnc hq hflt_at
      hflt_row hrn hack_mono (fun hrep => ⟨hreply_ack hrep, hne_st.2.2.2.2⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl hts_sync' hece_sync'
  -- 3. `ProcRowOk` on `row'` (`s'`, `l ++ [ev]`):
  have hact0 : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, hne_st.1, by rw [hcs_nm]; simp, hmatch0⟩
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [toHostLog_append, names_append, List.mem_append]
    simp only [ev, toHostLog, names, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun heq => heq ▸ hmatch0.in_names), Or.inl⟩
  have hrow_rd_mono : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    intro h0; rcases h0 with ho | hd
    · exact Or.inl (howes_mono ho)
    · exact Or.inr (by change (cm.val &&& conn.COLD_DEFERRED.val) ≠ 0; rw [hdef']; exact hd)
  have hsyns' : crossingSyns inc'.proto = false →
      (∀ s1 ∈ ourSyns inc'.proto, ∀ s2 ∈ ourSyns inc'.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc'.proto, ∀ s2 ∈ peerSyns inc'.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro hcr
    rw [hproto_inc', TcpLayerTopHandshakeSynSentDropSpec.crossingSyns_snoc_np hne] at hcr
    rw [hproto_inc', TcpLayerTopRowsInvPlusClose.ourSyns_snoc_received,
      TcpLayerTopHandshakeSynSentDropSpec.peerSyns_snoc_np hne hnc]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem hcr
  have hack' : r.Recoverable l t →
      AckDeadlinesOkCalls (l ++ [ev]) nm inc'.agreed inc'.proto ∧
      ∀ idx rx, inc'.proto[idx]? = some (.received rx) →
        needsAck inc'.agreed (inc'.proto.take idx) rx = true →
        rx.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < rx.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) rx tx = true) ∨
        AckDeferredBelow (l ++ [ev]) nm rx := by
    intro hrec
    have hsub : ∀ z ∈ l, z ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
    have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
      intro ev0 hev0
      have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem ev0 hev0
      rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
    obtain ⟨hd0, hfr0⟩ := ackDeadlines_and_fresh_of_recoverable hrec hR hmatch0.in_names
      hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data nm hmatch0.in_names)
      (hRows.listen_start_clean nm hmatch0.in_names) hproto_le_l
    rw [hproto_inc']
    refine ⟨?_, ?_⟩
    · intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
      have hlt_idx : idx < inc.proto.length := by
        have hle_i : idx ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
        · exact hlt
        · subst heq; simp at hidx; subst hidx
          unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
      rw [getElem?_snoc_lt hlt_idx] at hidx
      rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
      have hle_j : j ≤ inc.proto.length := by
        have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
      rcases Nat.lt_or_eq_of_le hle_j with hltj | heqj
      · rw [getElem?_snoc_lt hltj] at hej
        rcases hd0 idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩ with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hdb
        · left
          exact ⟨k, tx, hik, hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk, htk,
            by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
        · exact Or.inr (ackDeferredBelow_mono hsub hdb)
      · subst heqj; simp at hej; subst hej
        have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, hxt] using hle_ej
        rcases hfr0 idx rx hidx hneeds hxt_le with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
        · left
          exact ⟨k, tx, hik, hkl, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
            by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
        · exact Or.inr (ackDeferredBelow_mono hsub hdb)
    · intro idx rx hidx hneeds hle_t
      have hlt_idx : idx < inc.proto.length := by
        have hle_i : idx ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
        · exact hlt
        · subst heq; simp at hidx; subst hidx
          unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
      rw [getElem?_snoc_lt hlt_idx] at hidx
      rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
      rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
          by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
      · exact Or.inr (ackDeferredBelow_mono hsub hdb)
  have hfrom_tw : row'.reopen.from_tw = false := by
    cases hftw : row.reopen.from_tw with
    | false => exact hftw
    | true =>
      have h0 := hRows.reopen_saved_sync at_ row inc hact0 hftw
      exact absurd h0.1 hne_st.2.2.2.1
  have hok : ProcRowOk mem laws config key s' (l ++ [ev]) at_ row' inc' :=
    { gen_mono := fun g hmem => hRows.gen_mono at_ row g hslot ((hnames_eq _).mp hmem)
      cold_mask_sound := hcold'
      live_no_reset := hRows.live_no_reset at_ row hslot
      live_no_close_report := hRows.live_no_close_report at_ row hslot
      est_fin_none := hRows.est_fin_none at_ row hslot
      rx_shift_eq := hRows.rx_shift_eq at_ row hslot
      retrans_limits_wf := hRows.retrans_limits_wf at_ row hslot
      syn_una_iss_sync := hRows.syn_una_iss_sync at_ row hslot
      ts_offset_sync := hRows.ts_offset_sync at_ row hslot
      receive_shift_sync := hRows.receive_shift_sync at_ row hslot
      pre_sync_clean := hRows.pre_sync_clean at_ row hslot
      send_max_le_buf := hRows.send_max_le_buf at_ row hslot
      slot_wf := by
        refine ⟨hwf0.1, hwf0.2.1, hwf0.2.2.1, hwf0.2.2.2.1, hwf0.2.2.2.2.1, hwf0.2.2.2.2.2.1,
          hwf0.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.1, hchal_le,
          hwf0.2.2.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun hcl => absurd hcl hne_st.1, fun hlis => absurd hlis hne_st.2.2.1, fun _ => ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
          a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _, _, _, hgen_pos⟩ := hft_wf0
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
          a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, hmatch', hgen_pos⟩
      rto_floor := hNB.rto_floor at_ row inc hact0
      persist_floor := hNB.persist_floor at_ row inc hact0
      persist_at_una := (hNB.persist_at_una at_ row inc hact0).clock_mono (by rw [hs'_clk]; omega)
      time_wait_exact := fun htw => absurd htw hne_st.2.1
      time_wait_only := hNB.time_wait_only at_ row hslot
      user_timeout_valid := hNB.user_timeout_valid at_ row hslot
      idle_positive_and_eligible := hNB.idle_positive_and_eligible at_ row hslot
      idle_deadlines_exact := hNB.idle_deadlines_exact at_ row hslot
      rtt_min_floor := hNB.rtt_min_floor at_ row hslot
      timers_wake_eq := hNB.timers_wake_eq at_ row hslot
      owed_conn_replies := fun how_ne => by
        rcases hact with hr | hd
        · exact hreply_owes hr
        · rw [hproto_inc', owedReplies_snoc_dropSilent _ _ _ hd] at how_ne
          exact hrow_rd_mono (hDue.owed_conn_replies at_ row inc hact0 how_ne)
      active_open_syn_due := fun hss => absurd hss hne_st.2.2.2.2
      ack_deadline_armed := fun idx rx hidx hneeds hno_ack => by
        rw [hproto_inc'] at hidx
        have hle_idx : idx ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_idx with hlt | heq
        · rw [getElem?_snoc_lt hlt] at hidx
          rw [hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at hneeds
          have hno_ack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
              acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
            intro k tx hik hk
            have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            have := hno_ack k tx hik (by rw [hproto_inc', getElem?_snoc_lt hklt]; exact hk)
            rwa [hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at this
          obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0 hidx hneeds hno_ack0
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | htimer
          · exact Or.inl ⟨hack_mono ha, howes_mono ho⟩
          · refine Or.inr (Or.inl ⟨hack_mono ha, by change (cm.val &&& conn.COLD_DEFERRED.val) ≠ 0; rw [hdef']; exact hdef, ?_⟩)
            rcases hsub with hdb | hle_c
            · exact Or.inl (ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
            · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
          · exact Or.inr (Or.inr htimer)
        · subst heq; simp at hidx; subst hidx
          unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
      unacked_rto_armed := fun t0 heo => by
        have heo0 : earliestOutstanding inc.agreed inc.proto = some t0 := by
          unfold earliestOutstanding at heo ⊢
          rw [hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at heo; exact heo
        obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ row inc t0 hact0 heo0
        refine ⟨hlt, ?_⟩
        rcases hdisj with hrd | hrt | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
      zwp_armed := fun b0 hpw hbuf => by
        have hpw0 : peerAckWindow inc.agreed inc.proto = some (b0, 0) := by
          unfold peerAckWindow at hpw ⊢
          rw [hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at hpw; exact hpw
        obtain ⟨hz1, hz2⟩ := hDue.zwp_armed at_ row inc b0 hact0 hpw0 hbuf
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases hz1 heq with hrd | hp | hrt | hsat
          · exact Or.inl (hrow_rd_mono hrd)
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inl hrt))
          · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
        · rcases hz2 hlt with hrd | hrt | hsat
          · exact Or.inl (hrow_rd_mono hrd)
          · exact Or.inr (Or.inl hrt)
          · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
      fin_queued_progress := fun hfin => by
        rcases hDue.fin_queued_progress at_ row inc hact0 hfin with hrd | hbuf | hp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl hbuf)
        · exact Or.inr (Or.inr (Or.inl hp))
        · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
      fin_queued_ready := fun hfin huna hlen =>
        hrow_rd_mono (hDue.fin_queued_ready at_ row inc hact0 hfin huna hlen)
      unsent_progress := fun hft_i hne_ss hpos heq => by
        rcases hDue.unsent_progress at_ row inc hact0 hft_i hne_ss hpos heq with hrd | hp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
      pending_reset_tracked := fun hrst_ne =>
        howes_mono (hDue.pending_reset_tracked at_ row hslot hrst_ne)
      pending_report_pullable := fun hnot_np => absurd hmatch'.no_pending_obl hnot_np
      from_tw_clear := hfrom_tw }
  exact arrive_process_step_records (rest := []) (urg := none) (cs' := cs') (inc' := inc') (row' := row')
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hxt hb
    (fun _ he => by cases he) (fun _ _ he => by cases he) (fun _ h0 => by cases h0)
    (by simp [cs']) (fun n hne0 => by simp [cs', hne0]) hR' rfl hsyns' hack'
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at rfl rfl hne_st.1 hne_st.2.2.1 hnow' hdef'
    (fun _ => ⟨rfl, rfl⟩) (fun _ h0 => by cases h0) rfl hok
    (fun oldRec => rowRecords_nonProcess_open (mem := mem) (config := config) (key := key)
      oldRec hopen hpeer hne hrow_now hece_eq hack_mono hchal_sync rfl hent_inc')
    (ReopenKept.of_not_synReceived hne_st.2.2.2.1)

/-- **Carried accepted-`<RST>` arrival step on an open-data row (`RecordsStep` + `TcpTopRel`).**
Uses `TcpLayerTopDataArriveRst.arrive_reset_step_rel` for `(TcpTopRel, At, OnTime)` and
`TcpLayerTopFrameHost.rowsInv_after` / `TcpLayerTopFrameHostDue` + `recordsInv_arrive_reset`
for `RecordsStep`. -/
theorem arrive_reset_step_records
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hopen : IsOpenDataState row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrst : x.d.action = .reset)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (true || (row.reports.pending || s.reports_owed)))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed)
    (hgen : row'.generation = row.generation)
    (hreset : row'.reset = row.reset)
    (hadv_row : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (hr2_syn : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (hsendBuf_cap : ((bufLaw laws).view row'.send_buffer.storage).length =
      ((bufLaw laws).view row.send_buffer.storage).length)
    (hrecvBuf_cap : ((bufLaw laws).view row'.recv_buffer.storage).length =
      ((bufLaw laws).view row.recv_buffer.storage).length)
    (hearly_cap : ((runsLaw laws).view row'.early.rows).length =
      ((runsLaw laws).view row.early.rows).length)
    (hsacked_cap : ((runsLaw laws).view row'.sacked.rows).length =
      ((runsLaw laws).view row.sacked.rows).length)
    (hrecv_edge : row'.recv = row.recv)
    (hearly_len : row'.early.len = 0#usize)
    (hsacked_len : row'.sacked.len = 0#usize)
    (hrecv_len : row'.recv_buffer.len = 0#usize)
    (hsend_len : row'.send_buffer.len = 0#usize)
    (hsend_una_le : row'.send.una.val ≤ row'.send.max.val)
    (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (hchal : row'.challenge.count.val ≤ row'.settings.challenge_limit.val)
    (howes : row'.owes = false)
    (hrep_pend : row'.reports.pending = true)
    (hrep_close : row'.reports.close = .Aborted)
    (hrep_icmp : row'.reports.icmp = row.reports.icmp)
    (hrep_r1 : row'.reports.r1 = row.reports.r1)
    (hrep_urg : row'.reports.urgent = row.reports.urgent)
    (hrep_urg_rem : row'.reports.urgent_remaining = row.reports.urgent_remaining)
    (hring_recv : RingWf (bufLaw laws) row'.recv_buffer)
    (hring_send : RingWf (bufLaw laws) row'.send_buffer)
    (htimers : row'.timers = { retransmit := seq.FAR, ack := seq.FAR, time_wait := seq.FAR,
                               persist := seq.FAR, idle := seq.FAR, wake := seq.FAR })
    (htw_far : row'.tw_at_far = false)
    (hut_at : row'.user_timeout_at = seq.FAR)
    (hka_at : row'.keep_alive_at = seq.FAR)
    (hka_owed : row'.keep_alive_owed = conn.KeepAlive.No)
    (hidle : row'.idle = conn.Idle.Off)
    (hut_ms : row'.user_timeout_ms = seq.FAR)
    (hka_ms : row'.keep_alive_ms = seq.FAR)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hdef0 : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold' : ColdMaskSound row')
    (hnow' : row'.now.val ≤ s'.clock.val) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t .aborted
    TcpTopRel mem laws config key s' (l ++ [ev1, ev2]) (h ++ [.below b]) ∧
    r.At t [ev1, ev2] ∧
    OnTime r l [ev1, ev2] t t ∧
    RecordsStep mem laws config key s cs s' (l ++ [ev1, ev2]) := by
  intro r t nm ev1 ev2
  have hft : HasFourTuple row.state := open_data_has_four_tuple hopen
  have hne_st := open_data_state_ne hopen
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]
    rcases hopen with h0 | h0 | h0 | h0 <;> simp [rowPhase, h0]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hph_sync]; decide
  have hnr : row.reset = conn.Reset.None := hRows.live_no_reset at_ row hslot hne_st.1
  have hwf0 := hRows.slot_wf at_ row hslot
  have hft_wf0 := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hrep_owed_eq : s'.reports_owed = (true || s.reports_owed) := by
    rw [hs'_rep]
    cases row.reports.pending <;> cases s.reports_owed <;> rfl
  obtain ⟨hRel', hAt', hOT'⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_rel
    (x := x) (m := m) (s' := s') (now := now) (b := b) (rep := .aborted) (crep := .Aborted)
    hrel hR hRows hNB hDue hslot hft hne_st.2.1 hph_ne hcs_nm hmatch0 hrst hxt hb hfits hretRoute
    hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hrep_owed_eq
    hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at
    hstate hgen (by show TcpLayerTopCloseSpec.resetOwes row.reset = false; rw [hnr]; rfl) hreset
    (fun hadv => hrel.host_queue.advice_owed_sound hadv at_ row hslot)
    hr2_syn hsendBuf_cap hrecvBuf_cap hearly_cap hsacked_cap hrecv_edge hearly_len hsacked_len
    hrecv_len hsend_len hsend_una_le hack_delay hchal howes (Or.inl ⟨rfl, rfl⟩)
    (by unfold resetReport; rw [hph_sync]; rfl) hrep_pend hrep_close hrep_icmp hrep_r1 hrep_urg
    hrep_urg_rem hring_recv hring_send htimers htw_far hut_at hka_at hka_owed hidle hut_ms hka_ms
    hrtt_cfg hdef0 hcold' hnow'
  refine ⟨hRel', hAt', hOT', ?_⟩
  -- Build `RecordsStep` on the exact witness `cs2` using `SlotStep` + `rowsInv_after` / `notBefore_after` / `due_after` + `recordsInv_arrive_reset`.
  let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let inc2 : Inc Msg := { inc1 with own := inc1.own ++ [.entry (.report t .aborted)] }
  let cs1 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc1] else cs n
  let cs2 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hne : x.d.action ≠ .process := by rw [hrst]; decide
  have hnc : crossingSynAck inc.proto x = false := crossingSynAck_false_of_reset inc.proto x hrst
  have hclk := hrel.clock_inv
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    rw [← hclk.clock_eq]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) =
      proj (entries (inc.carried ++ inc.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
  have hent1 : entries inc1.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  have hent2 : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.report t .aborted] := by
    show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.report t .aborted)])) = _
    rw [← List.append_assoc, ← List.append_assoc, entries_snoc_entry, entries_snoc_entry]
  have hproto2 : inc2.proto = inc.proto ++ [.received x] := by
    show proj (entries inc2.log) = _
    rw [hent2, TcpLayerTopDataRfcReactTrace.proj_snoc_report, proj_snoc_received]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  obtain ⟨net, hnet, hown_ok, htr0⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have htime_tr0 : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
    intro y hy
    have h1' := inc_entries_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem y hy
    rw [hxt]; exact Nat.le_trans h1' hnow_le_t
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hiss_le := hft_wf0.2.1
    have huna_le := Nat.le_trans hft_wf0.2.2.1 hft_wf0.2.2.2.1
    have hmax_le := hft_wf0.2.2.2.2.2.1
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnone := sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im)
      rw [hnone] at hiss_some; cases hiss_some
  have htr1 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ [.received x m]) inc.start.isReopened := by
    have hvalid0 := htr0.2.2.2.2.1
    have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
      intro last0 hl0
      have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem last0
        (List.mem_of_getLast? hl0)
      rw [hxt]; exact Nat.le_trans h1' hnow_le_t
    have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
      have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hmatch0.in_names inc hinc_mem
      unfold ConnectionPortsOk; dsimp only
      have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
          | .sent s0 => some (s0.seg.header.srcPort, s0.seg.header.dstPort)
          | .received r0 => some (r0.seg.header.dstPort, r0.seg.header.srcPort)
          | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
        intro q hq
        obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
        rcases List.mem_append.mp he with he | he
        · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
          cases en with
          | sent s0 n0 =>
            simp [Entry.event?] at hev; subst hev; simp only [Option.some.injEq] at hfe
            have h1 := hp_mem.1 s0 n0 hen; rw [← hfe, h1.1, h1.2.1]
          | received r0 m0 =>
            simp [Entry.event?] at hev; subst hev; simp only [Option.some.injEq] at hfe
            have h1 := hp_mem.2 r0 m0 hen; rw [← hfe, h1.1, h1.2.1]
          | wire w =>
            simp [Entry.event?] at hev; subst hev
            have hsh := htr0.1 (.wire w) hen; cases w <;> simp at hsh hfe
          | user _ uc => cases uc <;> simp [Entry.event?] at hev; subst hev; simp at hfe
          | _ => simp [Entry.event?] at hev
        · simp only [List.mem_singleton] at he; subst he; simp only [Option.some.injEq] at hfe
          rw [← hfe, hfits.1, hfits.2.1]
      intro a ha b hb; rw [hall a ha, hall b hb]
    have hss := hmatch0.state_sync hft
    have hntw_p : timeWait inc.agreed inc.proto = false := by
      rw [hss.1]; cases hs : row.state <;> first | exact absurd hs hne_st.2.1 | rfl
    have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
      rw [hss.2.2.1, hss.2.2.2]; cases hs : row.state <;> simp
    have hvalid' := validTraceUntimed_snoc_nonProcess_open hvalid0 hmatch0.not_ended
      hmatch0.not_awaiting_rst hmatch0.not_pending_abort hnla_p hntw_p
      hports' rfl htime_p hne hnc (hrecv net hnet)
    have hloc_net : m.localAddress = net.localAddress := by
      rw [hfits.2.2]
      unfold network at hnet
      cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
        simp [hla, hra] at hnet <;> (subst hnet; rfl)
    exact endpointTraceUntimed_snoc_nonProcess_open htr0 hmatch0.no_pending_obl
      hmatch0.not_ended hntw_p hchallenge hph_ne htime_tr0 hvalid' hloc_net hretRoute
      hmatch0.no_abort_call hne hflt_at
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [show entries inc1.toConn.log = entries inc.log ++ [.received x m] from hent1]; exact htr1⟩
    simp only [inc1, List.mem_append, List.mem_singleton] at he0
    rcases he0 with he0 | rfl
    · exact hown_ok e0 he0
    · trivial
  have htr2 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed ((entries inc.log ++ [.received x m]) ++ [.report t .aborted]) inc.start.isReopened := by
    refine TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact (Or.inr (Or.inr ⟨t, .aborted, rfl⟩)) htr1
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · have := htime_tr0 y hy; rw [hxt] at this; exact this
        · simp only [List.mem_singleton] at hy; subst hy; simp only [Entry.time, hxt]; exact Nat.le_refl t)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi_end
      have hi_eq : i = (entries inc.log).length := by simp at hi_end; omega
      subst hi_eq
      refine ⟨fun _ _ _ _ => ⟨t, ?_⟩, fun t0 c0 hi _ => by simp at hi⟩
      rw [List.take_left]; unfold resetReport; rw [hph_sync]; rfl
    · intro i _ _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · intro i _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · intro i tu hi hlive hph
      have hlt : i < (entries inc.log).length :=
        (lt_length_of_getElem?_snoc_ne hi (by intro h0; cases h0)).1
      rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
      obtain ⟨ha, hb0⟩ := hmatch0.no_pending_obl.2.2.2.2.1 i tu hi hlive hph
      exact ⟨by simp; omega, fun hq => by have := hb0 hq; simp; omega⟩
    · intro i tu hi hut
      have hlt : i < (entries inc.log).length :=
        (lt_length_of_getElem?_snoc_ne hi (by intro h0; cases h0)).1
      rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hut
      have := hmatch0.no_pending_obl.2.2.2.2.2.2.2.2.2.2.1 i tu hi hut; simp; omega
    · intro i _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · intro _ _ h0; cases h0
    · intro _ _ h0; cases h0
    · intro _ _ h0; cases h0
    · intro _ _ h0; cases h0
    · intro _ _ h0; cases h0
    · intro _ _ _ _ h0; injection h0 with _ h0; cases h0
    · intro t0 r0 hrep_eq
      injection hrep_eq with ht0 hr0; subst hr0
      have hresp : inResponse (entries inc.log ++ [Entry.received x m] ++ [Entry.report t .aborted])
          (entries inc.log).length (entries inc.log ++ [Entry.received x m]).length = true := by
        have hlen : (entries inc.log ++ [Entry.received x m]).length = (entries inc.log).length + 1 := by simp
        rw [hlen]; exact TcpProtoSpec.inResponse_next _ _
      exact Or.inl ⟨(entries inc.log).length, x, m, hresp, by simp, hrst⟩
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc2.log) inc.start.isReopened; rw [hent2]; exact htr2⟩
    simp only [inc2, inc1, List.mem_append, List.mem_singleton] at he0
    rcases he0 with (he0 | rfl) | rfl
    · exact hown_ok e0 he0
    · trivial
    · trivial
  have hreop1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc1]) :=
    incReopens_snoc_last_reset
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hrst
      (fun net' hnet' => by
        rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'
        have h1 := htr1.2.2.2.2.1; rw [proj_snoc_received] at h1; exact h1)
      (fun prev hprev e0 he0 => by
        have hmem_p : prev ∈ cs nm := by rw [hcs_nm]; exact List.mem_append_left _ hprev
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names prev hmem_p e0
          (List.mem_of_getLast? he0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t)
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 :=
    hostReads_snoc_conn_received hR hmatch0.in_names hcs_nm hmatch0.not_ended hph_ne
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hinc1_ok hfits ⟨by rw [hrst]; decide, by rw [hrst]; decide⟩ hreop1 hdispatch
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev1, ev2])) cs2 := by
    have hlog_eq : toHostLog (l ++ [ev1, ev2]) =
        (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) ++
        [.conn nm ⟨none, none, .entry (.report t .aborted)⟩] := by
      rw [toHostLog_append]; simp [ev1, ev2, toHostLog, List.append_assoc]
    rw [hlog_eq]
    refine hostReads_snoc_conn_nonWireReact (nm := nm) (init := init) (last := inc1)
      (Or.inr (Or.inr ⟨t, .aborted, rfl⟩)) hR1
      (by rw [names_append]; exact List.mem_append_left _ hmatch0.in_names)
      (by simp [cs1]) ?_ hinc2_ok ?_
    · intro ev0 hev0 te hte
      rcases List.mem_append.mp hev0 with hev0 | hev0
      · exact Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) hnow_le_t
      · simp only [List.mem_singleton] at hev0; subst hev0
        simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hte
        rw [← hte, hxt]; exact Nat.le_refl _
    · show nextStart inc1.toConn ≠ .listen
      unfold nextStart
      rw [show inc1.toConn.proto = inc.proto ++ [.received x] from hproto1,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp [hrst]
  have hSlotStep : SlotStep mem laws s s' cs cs2 l [ev1, ev2] t at_ row row' init inc inc2 :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other
      generation_eq := hgen, cs_nm := hcs_nm, cs'_nm := by simp [cs2]
      cs'_other := fun n hne0 => by simp [cs2, hne0]
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl
      match0 := hmatch0
      quiet := fun h0 hh0 => by
        simp only [ev1, ev2, toHostLog, List.mem_cons, List.not_mem_nil, or_false] at hh0
        rcases hh0 with rfl | rfl
        · exact ⟨nm, ⟨some inc.pair, none, .entry (.received x m)⟩, rfl, rfl,
            (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
            (fun _ h => by simp [HostEv.time, Ev.time, Entry.time] at h; rw [← h, hxt])⟩
        · exact ⟨nm, ⟨none, none, .entry (.report t .aborted)⟩, rfl, rfl,
            (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
            (fun _ h => by simp [HostEv.time, Ev.time, Entry.time] at h; exact h.symm)⟩
      clk_le := by rw [hs'_clk]; omega
      reports_owed := fun _ => by rw [hrep_owed_eq]; rfl }
  have hno_four' : ¬ HasFourTuple row'.state := by rw [hstate]; exact id
  have hno_act' : ¬ ActiveRowInc mem laws s' cs2 (l ++ [ev1, ev2]) at_ row' inc2 :=
    fun ha => ha.2.1 hstate
  have hRows2 : RowsInv mem laws config key s' cs2 (l ++ [ev1, ev2]) := by
    refine rowsInv_after hSlotStep hR hRows hR2 hRel'.clock_inv ?_ ?_
    · refine
        { cold_mask_sound := hcold'
          live_no_reset := fun h0 => absurd hstate h0
          live_no_close_report := fun h0 => absurd hstate h0
          est_fin_none := fun h0 => by rw [hstate] at h0; cases h0
          rx_shift_eq := by rw [hrecvBuf_cap]; exact hRows.rx_shift_eq at_ row hslot
          retrans_limits_wf := by rw [hr2_syn]; exact hRows.retrans_limits_wf at_ row hslot
          syn_una_iss_sync := fun h0 => False.elim (hno_four' h0)
          ts_offset_sync := fun h0 => False.elim (hno_four' h0)
          receive_shift_sync := fun h0 => False.elim (hno_four' h0)
          pre_sync_clean := ⟨fun _ => by rw [hrecv_edge]; exact hft_wf0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            fun h0 => by rw [hstate] at h0; cases h0, fun h0 => by rw [hstate] at h0; cases h0⟩
          send_max_le_buf := fun h0 => False.elim (hno_four' h0)
          reopen_no_syn_data := hRows.reopen_no_syn_data nm hmatch0.in_names inc hinc_mem
          listen_start_clean := fun hns => by
            exfalso; unfold nextStart at hns
            rw [show inc2.toConn.proto = inc.proto ++ [.received x] from hproto2,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hns
            simp [hrst] at hns
          all_syns_ws := fun hcr => by
            rw [hproto2, TcpLayerTopHandshakeSynSentDropSpec.crossingSyns_snoc_np hne] at hcr
            rw [hproto2, TcpLayerTopRowsInvPlusClose.ourSyns_snoc_received,
              TcpLayerTopHandshakeSynSentDropSpec.peerSyns_snoc_np hne hnc]
            exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem hcr
          slot_wf := by
            refine ⟨hring_recv, hring_send,
              by rw [hrecvBuf_cap]; exact hwf0.2.2.1,
              by rw [hsendBuf_cap]; exact hwf0.2.2.2.1,
              by rw [hearly_cap]; exact hwf0.2.2.2.2.1,
              by rw [hsacked_cap]; exact hwf0.2.2.2.2.2.1,
              ?_, ?_, by rw [hack_delay]; exact hwf0.2.2.2.2.2.2.2.2.1, hchal,
              Or.inl hka_ms, Or.inl hut_ms, by simp [hidle, hka_ms, hut_ms],
              fun _ => ⟨by rw [howes, hreset, hnr], by rw [htimers], hdef0⟩,
              fun h0 => by rw [hstate] at h0; cases h0,
              fun h0 => False.elim (hno_four' h0)⟩
            · refine ⟨by rw [hsacked_len]; exact Nat.zero_le _, ?_, ?_⟩
              · simp [TcpLayerSackInv.boardOf, hsacked_len, TcpLayerSackInv.Apart]
              · intro p hp; simp [TcpLayerSackInv.boardOf, hsacked_len] at hp
            · refine ⟨by rw [hearly_len]; exact Nat.zero_le _, ?_, ?_⟩
              · simp [TcpLayerSackInv.boardOf, hearly_len, TcpLayerSackInv.Apart]
              · intro p hp; simp [TcpLayerSackInv.boardOf, hearly_len] at hp
          closed_inc_ended := fun _ => by
            have hend2 : ended inc2.proto = true := by
              rw [hproto2]; exact ended_snoc_reset inc.proto x hrst
            refine ⟨hend2, ⟨net, hnet, by rw [hent2]; exact htr2,
              by rw [hproto2]; exact owedReplies_snoc_reset inc.agreed inc.proto x hrst,
              by rw [hproto2]; exact TcpLayerTopDataArriveRst.pendingAbort_snoc_reset inc.agreed inc.proto x hrst hmatch0.not_pending_abort,
              fun _ => hend2,
              TcpLayerTopDataArriveRst.noPendingEndpointObligations_snoc_reset_report htr0
                hmatch0.no_pending_obl hmatch0.not_ended hph_ne hrst (by unfold resetReport; rw [hph_sync]; rfl)
                (by rw [hent2]),
              fun _ => Or.inr hend2, fun _ => hend2,
              by rw [hent2]; exact TcpLayerTopDataArriveRst.retransmittedOnExpiry_snoc_reset_report
                hmatch0.retrans_on_expiry hne hrst,
              by rw [hent2]; exact TcpLayerTopDataArriveRst.activeOpenSentOk_snoc_reset_report
                (hmatch0.active_open_sent net hnet) hne⟩,
              fun hrec => TcpLayerTopCloseHelpers.closed_inc_ack_of_recoverable hR2
                (fun c0 hc0 y m0 hcar => by
                  simp only [cs2, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
                  rcases hc0 with hp | rfl
                  · exact hRows.reopen_no_syn_data nm hmatch0.in_names c0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) y m0 hcar
                  · exact hRows.reopen_no_syn_data nm hmatch0.in_names inc hinc_mem y m0 hcar)
                (fun c0 hc0 hns => by
                  simp only [cs2, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
                  rcases hc0 with hp | rfl
                  · exact hRows.listen_start_clean nm hmatch0.in_names c0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) hns
                  · exfalso; unfold nextStart at hns
                    rw [show inc2.toConn.proto = inc.proto ++ [.received x] from hproto2,
                      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hns
                    simp [hrst] at hns)
                (fun hcr => by
                  rw [hproto2, TcpLayerTopHandshakeSynSentDropSpec.crossingSyns_snoc_np hne] at hcr
                  rw [hproto2, TcpLayerTopRowsInvPlusClose.ourSyns_snoc_received,
                    TcpLayerTopHandshakeSynSentDropSpec.peerSyns_snoc_np hne hnc]
                  exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem hcr)
                (fun e he t0 ht0 => by
                  rw [← hRel'.clock_inv.clock_eq]; exact hRel'.clock_inv.host_time_le e he t0 ht0)
                hrec ((names_after hSlotStep _).mpr hmatch0.in_names)
                (by simp [cs2]) hend2⟩
          reopen_saved_sync := fun ha => False.elim (hno_act' ha) }
    · exact
        { unique_tcb := fun _ _ _ _ h0 => False.elim (hno_four' h0)
          unique_listen_left := fun _ _ _ _ h0 => by rw [hstate] at h0; cases h0
          unique_listen_right := fun _ _ _ _ _ h0 => by rw [hstate] at h0; cases h0 }
  have hNB2 : NotBeforeInv mem laws s' cs2 (l ++ [ev1, ev2]) :=
    notBefore_after hSlotStep hRows hNB
      { rto_floor := fun ha => False.elim (hno_act' ha)
        persist_floor := fun ha => False.elim (hno_act' ha)
        persist_at_una := fun ha => False.elim (hno_act' ha)
        time_wait_exact := fun ha => False.elim (hno_act' ha)
        time_wait_only := fun _ => ⟨by rw [htimers], htw_far⟩
        user_timeout_valid := fun h0 => absurd hut_at h0
        idle_positive_and_eligible := fun h0 => absurd (by rw [htimers]) h0
        idle_deadlines_exact := ⟨by rw [htimers, hka_at, hut_at]; simp,
          fun _ => hka_owed, fun _ => ⟨hka_at, hut_at, hka_owed⟩,
          fun h0 => by rw [hidle] at h0; cases h0⟩
        rtt_min_floor := by rw [hrtt_cfg]; exact hNB.rtt_min_floor at_ row hslot
        timers_wake_eq := by rw [htimers]; simp }
  have hDue2 : DueInv mem laws s' cs2 (l ++ [ev1, ev2]) :=
    due_after hSlotStep hRows hDue
      { owed_conn_replies := fun ha => False.elim (hno_act' ha)
        active_open_syn_due := fun ha => False.elim (hno_act' ha)
        ack_deadline_armed := fun _ _ ha => False.elim (hno_act' ha)
        unacked_rto_armed := fun _ ha => False.elim (hno_act' ha)
        zwp_armed := fun _ ha => False.elim (hno_act' ha)
        fin_queued_progress := fun ha => False.elim (hno_act' ha)
        fin_queued_ready := fun ha => False.elim (hno_act' ha)
        unsent_progress := fun ha => False.elim (hno_act' ha)
        pending_reset_tracked := fun h0 => absurd (hreset.trans hnr) h0 }
  exact arrive_reset_recordsStep hs'_cnt hs'_other hslot hs'_at hstate
    ⟨cs2, hR2, hRows2, hNB2, hDue2, fun n hne0 => by simp [cs2, hne0]⟩

end CoreSteps

/-! ## Section 2: Unified classified open-data step (`openData_classified_step_records`) -/

section UnifiedOpenStep

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowRecords` preservation predicate for open-data `.Go` steps (`hasFin = false` or `true`). -/
def OpenGoRowRecords : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
    {net : TcpProtoSpec.Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {bytes : Slice U8} {netR : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    {rest : List (CallsEv Msg)} {urg : Option Nat},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c → IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    RowRecords (runsLaw laws) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
      (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg →
    RowRecords (runsLaw laws) c' inc'

/-- **Unified open-data arrival step carrying `RecordsStep` across all three classifier outcomes
(`reset`, `nonProc`, and `ackStage/.Go`), for both `hasFin = false` and `hasFin = true`,
and both quiet and post-kept-tick hosts.** -/
theorem openData_classified_step_records
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now1 : U64) (b : Bl)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {sy : Syns}
    {at_ : Usize} {row0 final : conn.Conn Bf Rn} {hasFin : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hRec : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row0)
    (hopen : IsOpenDataState row0.state)
    (hclk_s : s.clock = now1)
    (hnow_row : row0.now = now1)
    (hb : b = .Upward (.Transport proto dg))
    (ha : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hn : network_of src dst = ok (some net))
    (hd : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hdp_eq : row0.ends.local_port = decoded.fields.destination_port)
    (hsp_eq : row0.ends.remote_port = decoded.fields.source_port)
    (hnet_m : NetMatches row0.ends.network net)
    (hfin_match : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hrun : arrive.Conn.arrive_open_general_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes (runSack row0 decoded sg (dgCeBit dg))
      (runSackLen row0 decoded sg (dgCeBit dg))
      (if sackUsed row0 decoded sg (dgCeBit dg) then dgCeBit dg else false) =
        ok (arrive.Reply.None, final))
    (quietGo : DataQuietGoPlusStep)
    (peerFinGo : PeerFinGoPlusStep)
    (goRecords : OpenGoRowRecords) :
    let r := tcpHostForm config.receive_bytes key
    ∃ (rows_final : Rw) (es : List (CallsEv Msg)),
      let s' : Tcp M Bf Rn Rw Ow := { s with
        rows := rows_final
        reports_owed := final.reports.pending || s.reports_owed }
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final at_ = ok (some final) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      (final.state = .Closed ∨ (final.state ≠ .Closed ∧ final.state ≠ .Listen)) ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
      r.At now1.val es ∧
      OnTime r l es now1.val now1.val ∧
      RecordsStep mem laws config key s cs s' (l ++ es) := by
  intro r
  have h4t0 : HasFourTuple row0.state := open_data_has_four_tuple hopen
  have hne0 := open_data_state_ne hopen
  have hL : r.clock l now1 = now1.val := by
    unfold r Machines.Rfc.clock
    rw [← hrel.clock_inv.clock_eq, hclk_s, Nat.max_self]
  have hnow0 : row0.now.val = r.clock l now1 := by rw [hL, hnow_row]
  have hwf0 := slotWf_of_rowsInv hRows hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf at_ row0 hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hrec0 : RowRecords (runsLaw laws) row0 inc := (hRec at_ row0 hslot).last inc hlast
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    config.receive_bytes key hrec0.2.1 h4t0
  have hst6 := open_data_state6 (st := row0.state) hopen
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t0
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hlast hmatch hco)
  have hnet_m_sym : NetMatches net row0.ends.network := by
    cases h1 : net <;> cases h2 : row0.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [ha] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hn] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row0.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg', hseg', -, -, hseg_fl, -⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg'; obtain rfl := ok_inj hseg'
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨hunicast, hdis_f⟩
  have hce' : (if sackUsed row0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have hce_back' : arv.ce = true → row0.agreed.ecn = .On →
      (if sackUsed row0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true :=
    fun hc hecn => sackUsed_ce_back row0 decoded sg (dgCeBit dg) hc hecn
  -- Prepare row-table update on `s.rows` at slot `at_` with `final`.
  obtain ⟨_, back, erow, emut⟩ := laws.rows.1 s.rows at_
  obtain ⟨_, _, _, hread0⟩ := hslot
  rw [hread0] at erow; obtain rfl := ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows at_ row0 back emut final
  let rows_final : Rw := back (some final)
  have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := fun j hj => by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some final)) j = _
    rw [eread]; simp [hj]
  have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final at_ = ok (some final) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some final)) at_ = _
    rw [eread]; simp
  let s' : Tcp M Bf Rn Rw Ow := { s with
    rows := rows_final
    reports_owed := final.reports.pending || s.reports_owed }
  have hrep_s' : s'.reports_owed = (s.reports_owed || row0.reports.pending || final.reports.pending) := by
    change (final.reports.pending || s.reports_owed) =
      (s.reports_owed || row0.reports.pending || final.reports.pending)
    cases hp : row0.reports.pending with
    | false => cases final.reports.pending <;> cases s.reports_owed <;> rfl
    | true =>
      cases hro : s.reports_owed with
      | true => cases final.reports.pending <;> rfl
      | false =>
        have := hrel.host_queue.reports_owed_sound hro at_ row0 hslot
        rw [hp] at this; cases this
  have hclk_s' : s'.clock.val = max now1.val s.clock.val := by rw [hclk_s]; exact (Nat.max_self _).symm
  have outcome := classify_general_plus config.receive_bytes key (netSwap (TcpSegmentRfc.netOf net))
    (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val) arv hsr
    (congrArg UScalar.val hnow_row).symm hrecv hdisc hrun
  cases outcome with
  | reset _ hrecvR hseq hrst =>
    have hrst' : (Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := aogw_rst mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 sg bytes _ _ _ _ final hrun hrst'
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hne0.2.2.2.1 env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := ok_inj hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = rxRcvNxt row0 := hseq
      rw [hsr.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq] at e; exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p0, hp0, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp0; obtain rfl := ok_inj hp0
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    let xR : Rx := openRx row0 now1.val (tcpOcts bytes.val) arv .reset false rs.queued none
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb]; exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow_row] at hchallenge
    have hwf := hRows.slot_wf at_ row0 hslot
    have hrep_r : s'.reports_owed = (true || (row0.reports.pending || s.reports_owed)) := by
      change (true || s.reports_owed) = (true || (row0.reports.pending || s.reports_owed))
      rfl
    obtain ⟨hRel', hAt', hOT', hStep'⟩ := arrive_reset_step_records (x := xR) (m := m) (s' := s')
      (now := now1) (b := b) hrel hR hRows hNB hDue hslot hopen hcs_eq hmatch rfl hL.symm hb_read
      ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, openRx]))
      ⟨hnd, rfl, (mem_held_tcbs_iff hR hRows inc.pair).mpr ⟨at_, row0, hslot, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      hclk_s' rfl rfl rfl rfl rfl hrep_r rfl rfl rfl ecount hother' hat'
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hwf.2.2.2.2.2.2.2.2.2.1
      rfl rfl rfl rfl rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change row0.now.val ≤ s.clock.val; rw [hnow_row, hclk_s])
    rw [hL] at hRel' hAt' hOT' hStep'
    exact ⟨rows_final, _, ecount, hat', hother', Or.inl rfl, hRel', hAt', hOT', hStep'⟩
  | nonProc act throttled _ hact hrecvN hrowN hece_eq hchal_sync hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    let xN : Rx := openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv act false rs.queued none throttled
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb]; exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act false rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => (hthrottle ht).2)
    rw [hnow_row] at hchallenge
    have hon_of : row0.agreed.stamps = conn.Stamps.On → rxTsOn row0 = true := by
      intro hst; show (match row0.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hts' : row0.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat row0.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row0.last_ack_sent.val ∧
          tc.lastRecordMs = row0.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs < row0.now.val - row0.recv_cold.ts_recent_at.val) ∧
          row0.last_ack_sent.val ≤ row0.recv.next.val ∧
          row0.recv.edge.val - row0.last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := tsState_snoc_open_stay inc.agreed inc.proto row0 (owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync (by rw [hnow_row]) hne rfl rfl rfl
        (Nat.le_refl _) (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hne0.2.2.2.2)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔ ece = true := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, openRxWithThrottle, openRx, Bool.false_eq_true, ↓reduceIte,
        show (act == .process) = false by simpa using hne, Bool.and_false]
      rw [hece_eq]
      exact (hmatch.ecn_sync h4t0).2.2.2.1
    obtain ⟨hRel', hAt', hOT', hStep'⟩ := arrive_nonProcess_step_records (x := xN) (m := m) (s' := s')
      (now := now1) (b := b) hrel hR hRows hNB hDue hslot hopen hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hL.symm (congrArg UScalar.val hnow_row).symm hb_read ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, openRxWithThrottle, openRx]))
      ⟨hnd, rfl, (mem_held_tcbs_iff hR hRows inc.pair).mpr ⟨at_, row0, hslot, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      hclk_s' rfl rfl rfl rfl rfl hrep_s' rfl rfl rfl ecount hother' hat'
      hece_eq hrowN.challenge_le hchal_sync
      (by change row0.now.val ≤ s.clock.val; rw [hnow_row, hclk_s])
      hrowN.deferred hrowN.cold hrowN.owes_mono hrowN.ack_mono
      (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    rw [hL] at hAt' hOT'
    exact ⟨rows_final, _, ecount, hat', hother', Or.inr ⟨hne0.1, hne0.2.2.1⟩, hRel', hAt', hOT', hStep'⟩
  | ackStage hverd hflags hact hstep hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) hopen hwf0 (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    have hclk_eq' : s'.clock.val = r.clock l now1 := by rw [hL]; exact congrArg UScalar.val hclk_s
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :
        ∃ ceHon q samp rest inc' urg,
          ProcOut mem laws config key s' cs l (r.clock l now1) at_ row0 final init inc
            (openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m rest inc' urg := by
      cases hasFin with
      | false =>
        have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
          rw [hseg_fl]; exact fin_bit_u8_false_of_nat decoded.fields.flags hfin_match.symm
        have hfin_arv : arv.segment.header.flags.fin = false := by
          change segSpec.header.flags.fin = false; rw [hfl]; exact flags_fin_false_of_u8 sg.flags hfin_u8
        exact quietGo (m := m) hrel hR hRows hNB hDue hslot hopen hcs_eq hmatch hrec0 env hnow0
          hrecv hdec hseg rfl rfl hrep hdisc hce' hce_back' hnet_pair hloc_a.symm hloc_port hrem_port
          rfl hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hnd hact hgo hrun
          hclk_eq' rfl rfl rfl rfl rfl hrep_s' rfl rfl rfl ecount hother' hat'
      | true =>
        have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
          rw [hseg_fl]; exact fin_bit_u8_of_nat decoded.fields.flags hfin_match.symm
        have hfin_arv : arv.segment.header.flags.fin = true := by
          change segSpec.header.flags.fin = true; rw [hfl]; exact flags_fin_of_u8 sg.flags hfin_u8
        exact peerFinGo (m := m) hrel hR hRows hNB hDue hslot hopen hcs_eq hmatch hrec0 env hnow0
          hrecv hdec hseg rfl hrep hdisc (hnc _ rfl) hnet_pair hloc_a.symm hloc_port hrem_port
          (fun hr => absurd hr (by simp [arv, dgArrival]))
          hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact hgo hrun
          hclk_eq' rfl rfl rfl rfl rfl hrep_s' rfl rfl rfl ecount hother' hat'
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp).input m)) := by
      rw [hb]; exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hrec_go : RowRecords (runsLaw laws) row0 inc → RowRecords (runsLaw laws) final inc' :=
      fun oldRec => goRecords (netR := net) (decoded := decoded) hrel hR hRows hNB hDue hslot hopen
        hcs_eq hmatch oldRec env hgo hrun hout
    obtain ⟨hRel', hAt', hOT', hStep'⟩ := arrive_process_step_records_of_out hrel hR hRows hNB hDue
      hslot h4t0 hcs_eq hmatch hb_read hout hrec_go hclk_s' rfl rfl rfl rfl rfl hrep_s'
      rfl rfl rfl ecount hother' hat'
    rw [hL] at hAt' hOT'
    exact ⟨rows_final, _, ecount, hat', hother', Or.inr ⟨hout.not_closed, hout.not_listen⟩,
      hRel', hAt', hOT', hStep'⟩

end UnifiedOpenStep

/-! ## Section 3: Closing-tick second-lookup `ArriveOblPlus` (`arrive_open_tick_closed_plus`) -/

section ClosingTickSecondLookup

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem has_flag' (flags flag : U8) :
    arrive.has flags flag = ok ((flags &&& flag) != 0#u8) := by
  unfold arrive.has; simp [lift]

private theorem ended_of_mem_init_linked'' {b : Option (Conn Msg)} :
    ∀ (init : List (Inc Msg)) (last : Inc Msg),
      Linked b ((init ++ [last]).map Inc.toConn) →
      ∀ d ∈ init, ended d.proto = true
  | [], _, _, _, hd => by cases hd
  | a :: rest, last, hlk, d, hd => by
    simp only [List.cons_append, List.map_cons] at hlk
    rcases List.mem_cons.mp hd with rfl | hr
    · cases rest with
      | nil => simp [Linked, Follows] at hlk; exact hlk.1
      | cons b2 rest2 => simp [Linked, Follows] at hlk; exact hlk.1
    · cases rest with
      | nil => cases hr
      | cons b2 rest2 =>
        simp only [List.cons_append, List.map_cons, Linked] at hlk
        exact ended_of_mem_init_linked'' (b2 :: rest2) last hlk.2 d hr

/-- Compose a prior `events` burst (at effective arrival clock `clock`) with a second-lookup
`TcpTopInvPlus` suffix (modulo `TcpObsEq`) into `ArriveOblPlus`. -/
theorem compose_arriveOblPlus_after_events
    {s sg sf : Tcp M Bf Rn Rw Ow} {l events suffix : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (b : Bl)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, sf))
    (obs : TcpObsEq mem sf sg)
    (related : TcpTopInvPlus mem laws config key sg (l ++ events ++ suffix) (h ++ .below b :: answer .Done))
    (atTime : (tcpHostForm config.receive_bytes key).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix clock.val clock.val) :
    ArriveOblPlus mem laws config key s l h now b := by
  have relatedSf : TcpTopInvPlus mem laws config key sf (l ++ (events ++ suffix))
      (h ++ .below b :: answer .Done) := by
    simpa only [List.append_assoc] using tcpTopInvPlus_of_obsEq obs related
  refine ⟨.Done, sf, arrived, trivial, .inl ⟨events ++ suffix, relatedSf, ?_, ?_, ?_, ?_⟩⟩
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

/-- Full-queue untaken second-lookup arm over `TcpTopInvPlus`. -/
theorem finish_open_due_untaken_plus
    {s after sf : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record b)))
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, sf))
    (obs : TcpObsEq mem sf after)
    (kept : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    ArriveOblPlus mem laws config key s l h now b := by
  have positive : 0 < s.owed_len.val := by
    have cap := rel.clock_inv.owed_cap_pos
    rw [full, Slice.len_val]
    exact cap
  have offered : TcpTopInvPlus mem laws config key after (l ++ events) (h ++ [.offered b]) := by
    have hKept : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ events) (h ++ [.offered b]) := by
      refine ⟨kept.kept.allowed, ?_, ?_, ?_, ?_⟩
      · simpa only [tookBelow_append, show tookBelow tcpReading h [.offered b] = [] from rfl,
          List.append_nil] using kept.kept.below
      · simpa only [tookAbove_append, show tookAbove tcpReading h [.offered b] = [] from rfl,
          List.append_nil] using kept.kept.above
      · simpa only [ups_append, show ups ([.offered b] : List LayerEv) = [] from rfl,
          List.append_nil] using kept.kept.up
      · simpa only [downs_append, show downs ([.offered b] : List LayerEv) = [] from rfl,
          List.append_nil] using kept.kept.down
    exact ⟨hKept, kept.clock_inv, kept.host_queue, kept.witness, kept.no_wire_close, kept.open_first⟩
  exact ⟨.Done, sf, arrived, trivial,
    Or.inr ⟨rfl, prepare positive, control, events, tcpTopInvPlus_of_obsEq obs offered, atTime, onTime⟩⟩

/-- Closed-port non-`<RST>` second-lookup arm with reset-ring room over `TcpTopInvPlus`. -/
theorem finish_open_due_closed_plus
    {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (syns : syns_of dg = ok sy)
    (keepsSyn : syn_ignored decoded.fields.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (resume : ∀ r next, Tcp.take_general mem after net bytes sy ce clock = ok (r, next) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem sf next) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', sy', _, input, addresses', network', data', syns', _,
    inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  rw [syns] at syns'; obtain rfl := ok_inj syns'
  have localAddress : input.facts.broadcastDestination = false := broadcast.trans unicast
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨gseq, gack, gfl, _, _, gtxt, _, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireRst : wireSegment.header.flags.rst = false := by
    have nativeRst := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noRst] at nativeRst
    rw [header, ← gfl]; exact (ok_inj nativeRst).symm
  have hseg_data_len : seg.text.val = wireSegment.data.length := by
    rw [wire.2.2.2.2.2.2.1, gtxt, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]; simp only [tcpOcts, List.length_map, Slice.length]
  have hseg_txt_lt : seg.text.val < 4294967296 := by
    have longest := wire.2.1
    have bound : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
      cases net <;> exact Nat.le_of_ble_eq_true rfl
    simp only [tcpOcts, List.length_map] at longest
    rw [gtxt, Slice.len_val, Slice.length]; omega
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨rep, hrep, _, hrf_ack, hrf_noack⟩ :=
    TcpLayerTopHandshakeConnSpecs.reset_for_spec seg wireSegment (by rw [header, gfl])
  have hrep_ne : rep ≠ .None := by
    cases ha : wireSegment.header.flags.ack with
    | true => rw [hrf_ack wireRst ha]; simp
    | false => obtain ⟨a, heq, -⟩ := hrf_noack wireRst ha; rw [heq]; simp
  let seg_ts_present : Bool := match seg.stamps with | none => false | some _ => true
  let seg_ts_ecr : U32 := match seg.stamps with | none => 0#u32 | some p => p.1
  obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, _, _, hs2_rep, hs2_adv, hs2_dm, hs2_da, hs2_st,
    hs2_cap, _, hs2_some⟩ :=
    owe_with_ts_spec laws after prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends rep 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
  have hs2_clk : s2.clock = clock := (owe_with_ts_clock howe).trans clockAfter
  have hstepAfter : Tcp.step_clock mem after clock = ok (clock, after) := by
    simpa only [effNow, stepped, clockAfter, lt_irrefl, ↓reduceIte] using step_clock_eq mem after clock
  have howed_len_ne : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
    intro heq; have h1 := congrArg UScalar.val heq; rw [Slice.len_val] at h1; omega
  have htake : Tcp.take_general mem after net bytes sy ce clock = ok (.Closed, s2) := by
    unfold Tcp.take_general
    rw [hstepAfter, bind_ok]; simp only [uncurry_apply_pair]
    rw [decode, bind_ok]; dsimp only
    have hign_sg : syn_ignored seg.flags sy net = ok false := by rw [gfl]; exact keepsSyn
    rw [segment, bind_ok, hign_sg, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_ok_congr (a := (seg.stamps, seg_ts_present, seg_ts_ecr))
    · cases hs : seg.stamps with
      | none => simp [seg_ts_present, seg_ts_ecr, hs]
      | some p => rcases p with ⟨v, e⟩; simp [seg_ts_present, seg_ts_ecr, hs]
    · simp only [uncurry_apply_pair]
      rw [unmatched, bind_ok]; dsimp only
      rw [(owedLaw laws).as_ref, bind_ok]; simp only [howed_len_ne, ↓reduceIte]
      rw [hends, bind_ok]
      have hsg_eta : ({ seg with stamps := seg.stamps } : arrive.Seg) = seg := rfl
      rw [hsg_eta, hrep, bind_ok, howe, bind_ok]
  obtain ⟨sf, arrived, obs⟩ := resume .Closed s2 htake
  obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
    hs2_some hrep_ne
  let arr : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have hpair_eq : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, header]
  have hacc : arr.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by rw [hpair_eq]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  obtain ⟨syns'', hsyns'', hign_rfc⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment (by rw [header, gfl])
  rw [syns] at hsyns''; obtain rfl := ok_inj hsyns''
  rw [gfl, keepsSyn] at hign_rfc
  have hdisc_false : discardsSyn arr.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arr]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn; cases net <;> exact (ok_inj hign_rfc).symm
  have hitem_pair : endsToPair item.ends = arr.pair := by
    rw [hitem_ends, hpair_eq]; exact ends_pair network hends
  obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl_r, -, -⟩ :=
    build_owed_reset_seg arr (netSwap (TcpSegmentRfc.netOf net)) item
      (by rw [hpair_eq]; exact pairNet _ _) hitem_pair hitem_tos hitem_hop
  have hrst_ok : RstFormOk arr.seg r_seg :=
    rstFormOk_of_reset_for seg wireSegment rep item r_seg (by rw [header, gseq]) (by rw [header, gack])
      (by rw [header, gfl]) hseg_data_len hseg_txt_lt wireRst hrep
      (by cases rep <;> exact hitem_rep) hsp hdp hsq hak hfl_r
  have hno_match : ∀ cs0,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ events)) cs0 →
      RowsInv mem laws config key after cs0 (l ++ events) →
      arr.pair ∉ (held cs0 (toHostLog (l ++ events))).tcbs ∧
      ∀ w ∈ (held cs0 (toHostLog (l ++ events))).listening, ¬ w.takes arr.pair := by
    intro cs0 hreads0 hrows0
    obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows after n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [unmatched] at hres; obtain rfl := ok_inj hres
    refine ⟨fun hmem => ?_, fun w hw htk => ?_⟩
    · obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1 ((matchesPeerConn_iff_endsToPair rj src dst net _ _ network).mpr ⟨hft, hpeq⟩)
    · obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads0 hrows0 w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2 ((matchesPeerListen_iff_takes rj src dst net _ _ network).mpr ⟨hlis, htk⟩)
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let ev : CallsEv Msg := .closedOwe t arr r_seg bs
  let he : HostEv Msg := .closed t arr (some (r_seg, bs))
  have hclosed_ok : ClosedOk arr.arrival (some r_seg) := by
    rw [ClosedOk, hdisc_false, localAddress]
    simp only [HostForm.Arriving.arrival, arr, wireRst, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨r_seg, rfl, hrst_ok⟩
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  obtain ⟨rel2, atTime, onTime, reads2, rows2, nb2, due2⟩ := step_host_reply_owe_with
    (s' := s2) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock ev he arr r_seg bs item prior.toRel effective
    rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ hc => by simp [ev] at hc)
    (fun cs1 reads1 rows1 => by
      obtain ⟨hnt, hnl⟩ := hno_match cs1 reads1 rows1
      exact ⟨inputLocal, hacc, hrep_ok, hnt, hnl, hclosed_ok⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [ev, arr, CallsEv.below, tookBelow, answer, below])
    (by simp [ev, CallsEv.above, tookAbove, answer])
    (by simp [ev, CallsEv.up, ups, answer])
    (by simp [ev, CallsEv.down, downs, answer])
    hs2_rows hs2_key hs2_turn hs2_rep hs2_adv hs2_dm hs2_da hs2_clk hs2_st hs2_cap hs2_len room
    hs2_old hs2_new hmatch reads0 rows0 nb0 due0
  have hplus2 : TcpTopInvPlus mem laws config key s2 (log ++ [ev])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads2, ⟨rows2, recordsInv_of_rows_eq rec0 hs2_rows⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Closed-port `<RST>` drop second-lookup arm over `TcpTopInvPlus`. -/
theorem finish_open_due_closed_rst_plus
    {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {owed : Ow}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (rstFlag : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (view : (owedLaw laws).view owed = (owedLaw laws).view after.owed)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    {sf : Tcp M Bf Rn Rw Ow}
    (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf))
    (obs : TcpObsEq mem sf { after with owed := owed }) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, _, gfl, _, _, _, _, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireRst : wireSegment.header.flags.rst = true := by
    have nativeRst := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, rstFlag] at nativeRst
    rw [header, ← gfl]; exact (ok_inj nativeRst).symm
  let arr : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have hpair_eq : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, header]
  have hacc : arr.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by rw [hpair_eq]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  have hno_match : ∀ cs0,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ events)) cs0 →
      RowsInv mem laws config key after cs0 (l ++ events) →
      arr.pair ∉ (held cs0 (toHostLog (l ++ events))).tcbs ∧
      ∀ w ∈ (held cs0 (toHostLog (l ++ events))).listening, ¬ w.takes arr.pair := by
    intro cs0 hreads0 hrows0
    obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows after n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [unmatched] at hres; obtain rfl := ok_inj hres
    refine ⟨fun hmem => ?_, fun w hw htk => ?_⟩
    · obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1 ((matchesPeerConn_iff_endsToPair rj src dst net _ _ network).mpr ⟨hft, hpeq⟩)
    · obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads0 hrows0 w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2 ((matchesPeerListen_iff_takes rj src dst net _ _ network).mpr ⟨hlis, htk⟩)
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let he : HostEv Msg := .closed t arr none
  have hclosed_ok : ClosedOk arr.arrival none := by
    simp [ClosedOk, HostForm.Arriving.arrival, arr, wireRst]
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  obtain ⟨rel1, atTime, onTime, reads1, rows1, nb1, due1⟩ := step_host_non_conn_with_rec_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock he prior.toRel effective (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun cs1 reads1 rows1 => by
      obtain ⟨hnt, hnl⟩ := hno_match cs1 reads1 rows1
      exact ⟨inputLocal, hacc, trivial, hnt, hnl, hclosed_ok⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    reads0 rows0 nb0 due0
  obtain ⟨rel2, rows2, nb2, due2⟩ := tcpTopRel_of_owed_view_eq_with
    (s0 := { after with owed := owed }) (s := { after with clock := clock })
    view rfl rfl rfl rfl rfl rfl rfl rfl clockAfter rfl (fun _ => rfl) rel1 rows1 nb1 due1
  have hplus2 : TcpTopInvPlus mem laws config key { after with owed := owed } (log ++ [.host he])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec0⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Second-lookup listener ignored-segment arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_ignored_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8))
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem sf final) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, _, flags, _, _, _, _, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flags]
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have accepted : arriving.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by simp [HostForm.Arriving.pair, arriving, header]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  obtain ⟨mode, readMode, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode; obtain rfl := ok_inj readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn; cases net <;> exact (ok_inj guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans unicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have ignores (offer : Bool) : ListenOk offer arriving.arrival .ignore := by
    rcases ignore with reset | ⟨notReset, notAck, notSyn⟩
    · refine .inr (.inr (.inl ?_))
      change wireSegment.header.flags.rst = true
      rw [wireFlags, resetBit]; exact bne_iff_ne.mpr reset
    · refine .inr (.inr (.inr ?_))
      change wireSegment.header.flags.rst = false ∧ wireSegment.header.flags.ack = false ∧
        wireSegment.header.flags.syn = false
      rw [wireFlags, resetBit, ackBit, synBit, notReset, notAck, notSyn]
      exact ⟨rfl, rfl, rfl⟩
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]; exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf index row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨back, mutate, raw⟩ := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_ignore
    mem laws starting clocked after net bytes sy ce startNow clock decoded seg initial index row ends
    advance decode segment admitted find tick next readEnds slot listens wakeFar localTime ignore
  let final : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some { row with now := clock }),
                 reports_owed := row.reports.pending || after.reports_owed }
  obtain ⟨sf, arrived, obs⟩ := publicRun _ final raw
  have reportsKeep : (row.reports.pending || after.reports_owed) = after.reports_owed := by
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let he : HostEv Msg := .listen t (slotRecordId index row) arriving none
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_non_conn_with_rec_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock he prior.toRel effective (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun cs1 reads1 rows1 => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads1 rows1 slot listens network next
      obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      exact ⟨inputLocal, accepted, trivial, awaits, routes, holds, ignores _⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    reads0 rows0 nb0 due0
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate { row with now := clock }
  have hother : ∀ j, j ≠ index → mem.fictionet_corelayerRowsSelf_RowsConnInst.row final.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows j := fun j hj => by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some { row with now := clock })) j = _
    rw [rowReads j, ite_eq_right hj]
  have hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row final.rows index =
      ok (some { row with now := clock }) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some { row with now := clock })) index = _
    rw [rowReads index, ite_eq_left rfl]
  obtain ⟨rel2, rows2, nb2, due2⟩ := replace_listen_row_now_with
    (s := after) (s_a := final) (s_b := { after with clock := clock })
    index clock row listens rfl rfl rfl rfl rfl reportsKeep rfl rfl rfl clockAfter rfl
    sameCount rfl hother hat slot baseRel reads1 rowsBase nbBase dueBase
  have rec2 : RecordsInv laws final cs0 :=
    recordsInv_step rec0 sameCount hother (fun _ _ => rfl) slot hat
      (fun _ => LastRecords.of_not_four (by change ¬ HasFourTuple row.state; rw [listens]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key final (log ++ [.host he])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Second-lookup listener non-reset ACK reset arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_reset_ack_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem sf final) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, ackField, flags, _, _, _, _, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flags]
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  have accepted : arriving.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by rw [pair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  obtain ⟨mode, readMode, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode; obtain rfl := ok_inj readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn; cases net <;> exact (ok_inj guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans unicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have wireRst : wireSegment.header.flags.rst = false := by rw [wireFlags, resetBit, noRst]; rfl
  have wireAck : wireSegment.header.flags.ack = true := by rw [wireFlags, ackBit]; exact bne_iff_ne.mpr ackSet
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]; exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf index row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot; exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain; obtain rfl := ok_inj readAgain
  obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
    intro full; have lengths := congrArg UScalar.val full; rw [Slice.len_val] at lengths
    exact (Nat.ne_of_lt room) lengths
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_room_spec mem laws
    starting net bytes sy ce startNow clock decoded seg initial index clocked after row back ends
    present echo advance decode segment admitted stamps find tick next mutate listens readEnds true roomNe
  let ready : conn.Conn Bf Rn := { row with now := clock }
  have answered : arrive_row_with bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.Reset seg.ack, ready) := by
    rw [listener_row_reads bR bM eR eM row after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar localTime]
    exact (listen_spec bR bM eR eM ready after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock).2.1 noRst (bne_iff_ne.mpr ackSet)
  have reportsKeep : (ready.reports.pending || after.reports_owed) = after.reports_owed := by
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some ready), reports_owed := ready.reports.pending || after.reports_owed }
  obtain ⟨final, enqueue, finalRows, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queued⟩ :=
    owe_with_ts_spec laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.Reset seg.ack) 0#u8 none present 0#u32 echo
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun state => absurd listens state.2⟩
  have run : Tcp.take_general mem starting net bytes sy ce startNow = ok (.Row index, final) :=
    (take.2 (fun full => roomNe full.1) (.Reset seg.ack) ready 0#u8 none answered marks).2 final
      (by intro impossible; cases impossible) enqueue
  obtain ⟨sf, arrived, obs⟩ := publicRun _ _ run
  have finalClock : final.clock = clock := (owe_with_ts_clock enqueue).trans clockAfter
  obtain ⟨finalLen, finalOld, item, finalNew, itemEnds, itemTos, itemHop, _, _, _, itemReply⟩ :=
    queued (by intro impossible; cases impossible)
  have itemPair : endsToPair item.ends = arriving.pair := by
    rw [itemEnds, pair]; exact ends_pair network readEnds
  obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, _, replyFlags, _, _⟩ :=
    build_owed_reset_seg arriving (netSwap (TcpSegmentRfc.netOf net)) item
      (by rw [pair]; exact pairNet _ _) itemPair itemTos itemHop
  have resetForm : RstFormOk arriving.seg reply :=
    rstFormOk_of_listen_ack seg wireSegment item reply (by rw [header, ackField]) wireAck
      itemReply.1 itemReply.2.2 sp dp sq replyFlags
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_reply_owe_with
    (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock ev he arriving reply replyBytes item prior.toRel effective
    rfl (fun _ _ impossible => by simp [he] at impossible) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [ev] at impossible)
    (fun cs1 reads1 rows1 => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads1 rows1 slot listens network next
      obtain ⟨listener, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      exact ⟨inputLocal, accepted, replyOk, listener, routes, holds,
        ⟨noSynDiscard, notGroup, wireRst, Or.inl wireAck, resetForm⟩⟩)
    (fun _ _ _ impossible => by simp [he] at impossible)
    (by simp [ev, arriving, CallsEv.below, tookBelow, answer, below])
    (by simp [ev, CallsEv.above, tookAbove, answer])
    (by simp [ev, CallsEv.up, ups, answer])
    (by simp [ev, CallsEv.down, downs, answer])
    rfl finalKey finalTurn (finalReports.trans reportsKeep) finalAdvice finalMask finalDeferred
    finalClock finalStart finalCap finalLen room finalOld finalNew itemMatches
    reads0 rows0 nb0 due0
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate ready
  have hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count final.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count after.rows := by rw [finalRows]; exact sameCount
  have hother : ∀ j, j ≠ index → mem.fictionet_corelayerRowsSelf_RowsConnInst.row final.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows j := fun j hj => by
    rw [finalRows, rowReads j, ite_eq_right hj]
  have hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row final.rows index = ok (some ready) := by
    rw [finalRows, rowReads index, ite_eq_left rfl]
  obtain ⟨rel2, rows2, nb2, due2⟩ := replace_listen_row_now_with (s := after) (s_a := final) (s_b := base)
    index clock row listens rfl rfl rfl rfl rfl rfl rfl rfl rfl finalClock finalClock
    hcnt rfl hother hat slot baseRel reads1 rowsBase nbBase dueBase
  have rec2 : RecordsInv laws final cs0 :=
    recordsInv_step rec0 hcnt hother (fun _ _ => rfl) slot hat
      (fun _ => LastRecords.of_not_four (by change ¬ HasFourTuple row.state; rw [listens]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key final (log ++ [ev])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Second-lookup listener zero-MSS SYN reset arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_zero_mss_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (offerRead : OfferTimestampsRead laws)
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem sf final) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨sequence, acknowledgment, flags, _, _, text, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flags]
  have sequenceWire : wireSegment.header.seq = UInt32.ofNat seg.seq.val := by rw [header, sequence]
  have ackWire : wireSegment.header.ack = UInt32.ofNat seg.ack.val := by rw [header, acknowledgment]
  have textWire : seg.text.val = wireSegment.data.length := by
    rw [wire.2.2.2.2.2.2.1, text, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]; simp only [tcpOcts, List.length_map, Slice.length]
  have textBound : seg.text.val < 4294967296 := by
    have longest := wire.2.1
    have bound : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
      cases net <;> exact Nat.le_of_ble_eq_true rfl
    simp only [tcpOcts, List.length_map] at longest
    rw [text, Slice.len_val, Slice.length]; omega
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  have accepted : arriving.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by rw [pair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  obtain ⟨mode, readMode, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode; obtain rfl := ok_inj readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn; cases net <;> exact (ok_inj guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans unicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have wireRst : wireSegment.header.flags.rst = false := by rw [wireFlags, resetBit, noRst]; rfl
  have wireNoAck : wireSegment.header.flags.ack = false := by rw [wireFlags, ackBit, noAck]; rfl
  have wireSyn : wireSegment.header.flags.syn = true := by rw [wireFlags, synBit]; exact bne_iff_ne.mpr synSet
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]; exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  obtain ⟨wakeFar, inc, latest, matched, _⟩ :=
    (rows0.slot_wf index row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listens
  have rowOpen : row.opened = .Passive := by
    have logListens := (matched.listen_sync listens).2.1
    unfold listening at logListens; simp only [Bool.and_eq_true, beq_iff_eq] at logListens
    have passive : openedPassively (entries inc.log) = true := by
      unfold openedPassively; rw [logListens.1.1.1]; rfl
    have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive] at native
    cases mode : row.opened with | Active => rw [mode] at native; cases native | Passive => rfl
  have ordinary : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have conflicting := rows0.reopen_saved_sync index row inc
        ⟨slot, by rw [listens]; exact conn.State.noConfusion, latest, matched⟩ read
      rw [listens] at conflicting; cases conflicting.1
  obtain ⟨ends, readEnds, endsLocal, _, _⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot; exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain; obtain rfl := ok_inj readAgain
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
    intro full; have lengths := congrArg UScalar.val full; rw [Slice.len_val] at lengths
    exact (Nat.ne_of_lt room) lengths
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_room_spec mem laws
    starting net bytes sy ce startNow clock decoded seg initial index clocked after row back ends
    present echo advance decode segment admitted stampMarks find tick next mutate listens readEnds
    false roomNe
  obtain ⟨final, listener, answerAck, item, taken, finalRows, _, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    acceptedRow, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    take_listener_zero_mss_with_room laws starting after net bytes
      sy ce startNow clock decoded seg wireSegment index row back ends false present echo take readEnds room
      prior.clock_inv.owed_cap_ok prior.clock_inv.owed_start_lt localTime wakeFar listens rowOpen
      ordinary rejected stamps wireFlags sequenceWire textWire textBound wireRst wireNoAck wireSyn
  obtain ⟨sf, arrived, obs⟩ := publicRun _ _ taken
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some listener), reports_owed := listener.reports.pending || after.reports_owed }
  obtain ⟨queued, enqueueRun, _, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queuedMarks⟩ :=
    owe_with_ts_spec laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have queuedEq := ok_inj (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨finalLen, finalOld, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, _⟩ :=
    queuedMarks (by intro impossible; cases impossible)
  have itemEq := Option.some.inj (itemStored.symm.trans stored)
  subst queuedItem
  have itemPair : endsToPair item.ends = arriving.pair := by
    rw [itemEnds, pair]; exact ends_pair network readEnds
  obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
    build_owed_reset_seg arriving (netSwap (TcpSegmentRfc.netOf net)) item
      (by rw [pair]; exact pairNet _ _) itemPair itemTos itemHop
  have exactReset : RstFormOk wireSegment reply :=
    rstFormOk_of_reset_for seg wireSegment (.ResetAck answerAck) item reply sequenceWire ackWire wireFlags
      textWire textBound wireRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
  have finalClock : final.clock = clock := (owe_with_ts_clock enqueue).trans clockAfter
  have reportsKeep : final.reports_owed = after.reports_owed := by
    rw [finalReports]; change (listener.reports.pending || after.reports_owed) = after.reports_owed
    rw [sameReports]
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_reply_owe_with
    (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock ev he arriving reply replyBytes item prior.toRel effective
    rfl (fun _ _ impossible => by simp [he] at impossible) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [ev] at impossible)
    (fun cs1 reads1 rows1 => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads1 rows1 slot listens network next
      obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      have offer : row.settings.offer_timestamps = tsForNewAt cs1 (toHostLog log) (slotRecordId index row) :=
        listener_timestamp_of_row_readback index row slot listens reads1 rows1 (fun inc m => offerRead _ _ _ inc m)
      exact ⟨inputLocal, accepted, replyOk, awaits, routes, holds,
        listen_zero_mss_reply_ok row decoded arriving.arrival reply _ rejected options offer
          noSynDiscard notGroup wireSyn wireRst exactReset⟩)
    (fun _ _ _ impossible => by simp [he] at impossible)
    (by simp [ev, arriving, CallsEv.below, tookBelow, answer, below])
    (by simp [ev, CallsEv.above, tookAbove, answer])
    (by simp [ev, CallsEv.up, ups, answer])
    (by simp [ev, CallsEv.down, downs, answer])
    rfl finalKey finalTurn reportsKeep finalAdvice finalMask finalDeferred finalClock finalStart
    finalCap finalLen room finalOld stored itemMatches reads0 rows0 nb0 due0
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base final index listener :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [finalRows]; exact sameCount,
     fun j different => by rw [finalRows, rowReads j, ite_eq_right different],
     by rw [finalRows, rowReads index, ite_eq_left rfl]⟩
  have port : ends.local_port = row.ends.local_port :=
    endsLocal.trans (listener_dispatch reads0 rows0 slot listens network next).1.symm
  obtain ⟨rel2, rows2, nb2, due2⟩ := replace_listener_after_zero_mss_with baseRel reads1 rowsBase nbBase dueBase
    (show SlotSome mem base index row from slot) listens port finalClock accepts restore shape cold clear
    replaced rfl rfl
  have listenerSt : listener.state = .Listen := by
    obtain ⟨_, actual, _, actualRestore, layout, -⟩ := TcpLayerTopTimersTickRto.listen_again_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { acceptedRow with incarnation.send_cold := { acceptedRow.send_cold with ts_offset := offset } }
    rw [restore] at actualRestore; obtain rfl := ok_inj actualRestore
    rw [shape, layout]
  have rec2 : RecordsInv laws final cs0 :=
    recordsInv_step rec0 replaced.count replaced.other (fun _ _ => rfl) slot replaced.at_row
      (fun _ => LastRecords.of_not_four (by rw [listenerSt]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key final (log ++ [ev])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Carried twin of `TcpLayerTopCloseArriveTwAccept.listen_syn_accept_rel` over `TcpTopInvPlus`,
preserving `RecordsInv` via `TcpLayerTopRowsInvPlusArrive.recordsInv_accept_syn`. -/
theorem listen_syn_accept_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (segIn : SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hPlus : TcpTopInvPlus mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hrec_raw : Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hmss_oc : OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (eff : U64) (ts_off : U32) (s2 : Tcp M Bf Rn Rw Ow) (row' : conn.Conn Bf Rn)
    (sg : arrive.Seg) (ends : conn.Ends)
    (heff : eff.val = max s.clock.val now.val)
    (hsg_seq : sg.seq = decoded.fields.sequence)
    (hsg_flags : sg.flags = decoded.fields.flags)
    (hsg_stamps : sg.stamps = (decoded.options.timestamps.map fun t => (t.value, t.echo)))
    (hhel : ends.local_port = decoded.fields.destination_port)
    (hher : ends.remote_port = decoded.fields.source_port)
    (hhen : ends.network = swapNet net)
    (htsOffset : ts_offset s.key ends = ok ts_off)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok row')
    (finalOwed : s2.owed = s.owed) (finalOwedStart : s2.owed_start = s.owed_start)
    (finalOwedLen : s2.owed_len = s.owed_len)
    (finalKey : s2.key = s.key) (finalTurn : s2.turn = s.turn) (finalReports : s2.reports_owed = s.reports_owed)
    (finalAdvice : s2.advice_owed = s.advice_owed)
    (finalDeferred : s2.deferred_mask = s.deferred_mask) (finalDeferredAt : s2.deferred_at = s.deferred_at)
    (finalClock : s2.clock = eff)
    (finalCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (finalSelected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ =
      ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }))
    (finalOther : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    ∃ es, TcpTopInvPlus mem laws config key s2 (l ++ es) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now) ((tcpHostForm config.receive_bytes key).clock l now) := by
  have hRel := hPlus.toRel
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := by
    intro entry member time recorded
    have before := hRel.clock_inv.host_time_le entry member time recorded
    rw [hRel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨cs, hreads, hrows, hnb, hdue, hrec⟩ := hPlus.witness_records
  have hwf_at := hrows.slot_wf at_ row hslot
  obtain ⟨-, inc, hlast_inc, hrm_old, hgen_pos⟩ := hwf_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hrec_nm := hreads.1 (slotRecordId at_ row) hrm_old.in_names
  rw [hcs_nm] at hrec_nm
  have hfl : inc.start = .fresh ∨ inc.start = .listen :=
    inc_start_fresh_or_listen hrec_nm (hrm_old.listen_sync hlis).2.2.1
  have hnot_reop : inc.start ≠ .reopened := by rcases hfl with h1 | h1 <;> rw [h1] <;> decide
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc (by simp)
  have hls := hrm_old.listen_sync hlis
  have hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk row.bound e := by
    intro e he
    have known := hls.2.2.2.2.1 e he
    cases e with
    | user _ call => cases call with | receive data => cases data <;> exact known | _ => exact known
    | refused _ call _ => cases call <;> exact known
    | _ => exact known
  have hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none := by
    intro e member
    let tagged := subLog (slotRecordId at_ row) (toHostLog l)
    let prior := (init.map fun c => c.own).flatten
    have events : tagged.map Tagged.ev = prior ++ inc.own := by
      simpa [tagged, prior, List.map_append, List.flatten_append] using hrec_nm.2.2.2.2.2.1
    obtain ⟨k, inOwn, indexed⟩ := List.getElem_of_mem member
    let i := prior.length + k
    have inLog : i < tagged.length := by
      have lengths := congrArg List.length events; simp [i] at lengths ⊢; omega
    have read : tagged[i]? = some tagged[i] := List.getElem?_eq_getElem inLog
    obtain ⟨_, _, tagOk⟩ := hrec_nm.2.2.2.2.2.2.2.1 i _ read
    have same : tagged[i].ev = e := by
      have mapped : (tagged.map Tagged.ev)[i]? = some tagged[i].ev := by rw [List.getElem?_map, read]; rfl
      rw [events, List.getElem?_append_right (by dsimp [i]; omega)] at mapped
      simp only [i, Nat.add_sub_cancel_left] at mapped
      rw [List.getElem?_eq_getElem inOwn, indexed, Option.some.injEq] at mapped
      exact mapped.symm
    have noPair : tagged[i].pair = none := by
      apply hls.2.2.2.2.2
      have offset : tagged.length - inc.own.length = prior.length := by
        have lengths := congrArg List.length events; simp at lengths; omega
      change tagged[i] ∈ tagged.drop (tagged.length - inc.own.length)
      rw [offset]; apply List.mem_of_getElem? (i := k); rw [List.getElem?_drop]; exact read
    have unaddressed : e.addressed = false := by
      cases addressed : e.addressed with
      | false => rfl
      | true => have hp := tagOk.2.1 (by rwa [same]); rw [noPair] at hp; cases hp
    refine ⟨unaddressed, ?_⟩
    cases e with
    | entry x => cases x <;> simp_all [Ev.addressed, Ev.ends]
    | dropped _ _ _ => simp [Ev.addressed] at unaddressed
    | reset _ _ _ => simp [Ev.addressed] at unaddressed
  have hclean : ListenClean l (slotRecordId at_ row) row.bound inc :=
    ⟨hls.2.2.1, hno_addr, hent_ok, hls.2.2.2.2.2⟩
  have ht_le : ∀ e ∈ entries inc.log, e.time ≤ t :=
    inc_entries_time_le_of_host_le hreads hhost_le hrm_old.in_names inc (by rw [hcs_nm]; simp)
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  obtain ⟨res_f, hres_f, hsome_f, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
    decoded.fields.source_port decoded.fields.destination_port
  rw [hfind] at hres_f; obtain rfl := ok_inj hres_f
  obtain ⟨row_f, ⟨_, _, _, hrf_at⟩, hm_f⟩ := hsome_f at_ rfl
  have hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrf_eq : row_f = row := Option.some.inj (ok_inj (hrf_at.symm.trans hrow_at))
  rw [hrf_eq] at hm_f
  have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
      ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
    rcases hm_f with hc | hl
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
    · exact hl
  have hloc_bound : ∀ a, boundToAddr row.bound = some a → (netSwap (netOf net)).localAddress = a := by
    intro a ha
    have hbd := hml.1.2.2
    cases hrb : row.bound with
    | Any => rw [hrb] at ha; cases ha
    | V4 b4 =>
      rw [hrb] at ha hbd
      cases hnn : net with
      | V4 s4 d4 => rw [hnn] at hbd; simp [boundToAddr] at ha; subst a; simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress, boundToAddr]
      | V6 _ _ => rw [hnn] at hbd; cases hbd
    | V6 b6 =>
      rw [hrb] at ha hbd
      cases hnn : net with
      | V4 _ _ => rw [hnn] at hbd; cases hbd
      | V6 s6 d6 => rw [hnn] at hbd; simp [boundToAddr] at ha; subst a; simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress, boundToAddr]
  let pair' : Lookup.Pair AddressesRoutes.Address :=
    ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
     ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have ht_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]
    show max now.val (r.latest l) = max (r.latest l) now.val; exact Nat.max_comm _ _
  have rowFacts :=
    @accept_syn_row_wf M Bf Rn Rw Ow mem laws config key s cs l at_ row row'
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff hrows hnb hslot hlis hacc
  have hcms' := rowFacts.1
  have hr'_st := rowFacts.2.1
  have hr'_gen := rowFacts.2.2.1
  have hr'_rst := rowFacts.2.2.2.1
  have hr'_rep := rowFacts.2.2.2.2.1
  have hr'_rep_cl := rowFacts.2.2.2.2.2.1
  have hr'_owes := rowFacts.2.2.2.2.2.2.1
  have hr'_cm_def := rowFacts.2.2.2.2.2.2.2.1
  have hr'_nega := rowFacts.2.2.2.2.2.2.2.2.1
  have bufferFacts := rowFacts.2.2.2.2.2.2.2.2.2
  have hr'_rxsh := bufferFacts.1
  have hr'_smax := bufferFacts.2.1
  have hring_r' := bufferFacts.2.2.1
  have hring_s' := bufferFacts.2.2.2.1
  have hrb_len' := bufferFacts.2.2.2.2.1
  have hsb_len' := bufferFacts.2.2.2.2.2.1
  have her_len' := bufferFacts.2.2.2.2.2.2.1
  have hsk_len' := bufferFacts.2.2.2.2.2.2.2.1
  have hsk_inv' := bufferFacts.2.2.2.2.2.2.2.2.1
  have her_inv' := bufferFacts.2.2.2.2.2.2.2.2.2.1
  have timerFacts := bufferFacts.2.2.2.2.2.2.2.2.2.2
  have had' := timerFacts.1
  have hch' := timerFacts.2.1
  have hka_b' := timerFacts.2.2.1
  have hut_b' := timerFacts.2.2.2.1
  have hidle_iff' := timerFacts.2.2.2.2.1
  have hft_wf' := timerFacts.2.2.2.2.2.1
  have hnb_row' := timerFacts.2.2.2.2.2.2.1
  have retransLimits := timerFacts.2.2.2.2.2.2.2.1
  have receiveShift := timerFacts.2.2.2.2.2.2.2.2
  let rx : Rx :=
    { t := t, arrival := arr.arrival, bytes := tcpOcts bytes.val,
      d := { action := .process, verdict := .accept, inWindow := true, invalidate := false,
             queued := [], rttSampleTicks := none,
             tsVal := decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val),
             rstEcho := none, ceHonored := false, rcvNxt := 0, rcvWnd := 0 } }
  let more : RecvMore := { localAddress := tcpToAddr dstA, ipOptions := [] }
  let net' : TcpProtoSpec.Network := netSwap (netOf net)
  let agreed' : Agreed :=
    { sendMss := match decoded.options.mss with | none => defaultSendMss net'.version | some m => m.val
      rcvShift := row'.agreed.receive_shift.val
      sndShift := row'.agreed.send_shift.val
      tsOk := match row'.agreed.stamps with | .On => true | .Off => false
      pawsEnabled := true }
  let inc' : Inc Msg := { inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }
  let nm := slotRecordId at_ row
  let he : HostEv Msg := .conn nm ⟨some pair', none, .entry (.received rx more)⟩
  have pairEq : arr.pair = pair' := by simp [arr, pair', HostForm.Arriving.pair, hseg_hdr]
  have acceptedIncarnation :
      inc'.proto = [.received rx] ∧
      inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row' inc' := by
    have matched :=
      accept_syn_rowMatchesInc_core (mem := mem) (laws := laws) (config := config)
        (key := key) (arr := arr) hrm_old hclean hlis hnet_of
        hhel (hhel.trans hml.1.2.1.symm) hher hhen hsg_seq hsg_flags hsg_stamps hacc
        hinc_ok hnot_reop hfl ht_le hloc_bound ⟨rfl, hsegIn_ret⟩
        pairEq hrec_raw hseg_hdr hmss_oc hws_oc hts_oc
        hdisc_false hloc_grp_false hrst hack hsyn ht_eff
    dsimp only at matched; rw [pairEq] at matched; exact matched
  obtain ⟨hproto', hinc'_ok, hrm_new⟩ := acceptedIncarnation
  let cs' : Nat → List (Inc Msg) :=
    fun n => if n = nm then init ++ [inc'] else if n ∈ names (toHostLog l) then cs n else []
  let xs : List LayerEv := .below (.Upward (.Transport proto dg)) :: answer .Done
  obtain ⟨actual, acceptedSpec, -, -, endsEq, -, nowEq, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff
  rw [hacc] at acceptedSpec; have hrow'_eq : row' = actual := ok_inj acceptedSpec
  have hr'_now : row'.now = eff := by rw [hrow'_eq]; exact nowEq
  have hr'_ends : row'.ends = ends := by rw [hrow'_eq]; exact endsEq
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  have matchedFinalRow : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm finalRow inc' := by
    cases hrm_new; constructor <;> assumption
  have offsetValue : ts_off.val = (tcpTsOffset key
      (match ends.network with
        | .V4 source destination => TcpProtoSpec.Network.ipv4 source.bv destination.bv
        | .V6 source destination => TcpProtoSpec.Network.ipv6 source.bv destination.bv)
      (UInt16.ofNat ends.local_port.val) (UInt16.ofNat ends.remote_port.val)) % 4294967296 := by
    obtain ⟨computed, evaluated, value⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec s.key ends
    rw [htsOffset] at evaluated; have equal := ok_inj evaluated
    rw [equal, ← hRel.clock_inv.key_eq]
    calc computed.val = computed.val % 4294967296 :=
          (Nat.mod_eq_of_lt (show computed.val < 4294967296 from computed.hBounds)).symm
      _ = _ := congrArg (fun n => n % 4294967296) value
  obtain ⟨hkept', hclk_inv', hqueue', hreads', hAt, hOnTime_of_rows⟩ :=
    arrive_listen_syn_host_and_ontime (s2 := s2) (row' := finalRow) now eff proto dg srcA dstA net bytes segIn decoded seg rx more agreed'
      hRel hreads hrows hslot hlis hcs_nm hclean hfind hnet_of heff hhost_le rfl rfl hsegIn_bytes.symm rfl rfl
      rfl rfl hsegIn_loc hsegIn_opts hsourceMatch hseg_hdr hdisc_false hnotGroup hrst hack hsyn hbelow_eq hinc'_ok
      finalOwed finalOwedStart finalOwedLen finalKey finalTurn finalReports finalAdvice finalDeferred finalDeferredAt finalClock finalCount finalSelected finalOther
      hr'_st hr'_gen hr'_now hr'_rst hr'_rep hr'_cm_def hr'_nega
  have ⟨n_s, hn_s, hlt_s, _⟩ := hslot
  have hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n1, hn1, hlt1, hr1⟩
      by_cases hja : j = at_
      · subst hja; rw [finalSelected] at hr1; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr1)⟩
      · rw [finalOther j hja] at hr1; exact Or.inr ⟨hja, n1, finalCount.symm.trans hn1, hlt1, hr1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n1, hn1, hlt1, hr1⟩)
      · exact ⟨n_s, finalCount.trans hn_s, hlt_s, finalSelected⟩
      · exact ⟨n1, finalCount.trans hn1, hlt1, by rw [finalOther j hne]; exact hr1⟩
  have hrid : slotRecordId at_ finalRow = nm := by simp [slotRecordId, nm, finalRow, hr'_gen]
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames' : ∀ n, n ∈ names (toHostLog (l ++ [.host he])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hthl, names_append]
    simp only [names, he, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => h1.elim id (fun h2 => by rw [h2]; exact hrm_old.in_names), Or.inl⟩
  have hostSuffix : toHostLog (l ++ [.host he]) = toHostLog l ++
      ([⟨some pair', none, .entry (.received rx more)⟩] : List (Tagged Msg)).map (HostEv.conn nm) := hthl
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) n r0 c0 :=
    fun _ _ _ different matched => TcpLayerTopCloseHelpers.rmi_other_slot (laws := laws) different hostSuffix matched
  have hrm_other_back : ∀ n r0 c0, n ≠ nm →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 :=
    fun _ _ _ different matched => TcpLayerTopCloseHelpers.rmi_other_slot_back (laws := laws) different hostSuffix matched
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    intro j rj c0 ⟨hsj, hne, hgl, hm⟩
    rcases (hslot2_cases j rj).mp hsj with ⟨sameSlot, sameRow⟩ | ⟨hja, hs_old⟩
    · have sameName : slotRecordId j rj = nm := by rw [← sameSlot, ← sameRow, hrid]
      rw [sameName] at hgl
      simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hgl
      exact Or.inl ⟨sameSlot, sameRow, hgl⟩
    · have hnm_ne := hslot_ne_nm j rj hja hs_old
      have hnm_l := (hnames' _).mp hm.in_names
      simp only [cs', hnm_ne, hnm_l, ↓reduceIte] at hgl
      exact Or.inr ⟨hja, hs_old, hne, hgl, hrm_other_back _ _ _ hnm_ne hm⟩
  have reopenNoSynData : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      ∀ y m, (c.start = .reopened ∧ c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c0 hc0 y m hcar
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.reopen_no_syn_data nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) y m hcar
      · exact hrows.reopen_no_syn_data nm hn_l inc (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)) y m hcar
    · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0
      exact hrows.reopen_no_syn_data n hn_l c0 hc0 y m hcar
  have listenStartClean : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c0 hc0 next
    have named := (hnames' n).mp hn
    by_cases same : n = nm
    · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with prior | rfl
      · exact hrows.listen_start_clean nm named c0 (by rw [hcs_nm]; exact List.mem_append_left _ prior) next
      · have proto : inc'.toConn.proto = [.received rx] := hproto'
        simp [nextStart, proto, rx] at next
    · simp only [cs', same, named, ↓reduceIte] at hc0
      exact hrows.listen_start_clean n named c0 hc0 next
  have allSynsWindowScale : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      crossingSyns c.proto = false →
      (∀ a ∈ ourSyns c.proto, ∀ b ∈ ourSyns c.proto, a.wsValues.isEmpty = b.wsValues.isEmpty) ∧
      (∀ a ∈ peerSyns c.proto, ∀ b ∈ peerSyns c.proto, a.wsValues.isEmpty = b.wsValues.isEmpty) := by
    intro n hn c0 hc0 hnc
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.all_syns_ws nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) hnc
      · have emptySent : ourSyns inc'.proto = [] := by rw [hproto']; rfl
        have peer : peerSyns inc'.proto = [seg] := by
          rw [hproto']
          have rxSeg : rx.seg = seg := rfl
          have initial : rx.seg.isInitialSyn = true := by rw [rxSeg]; simp [Segment.isInitialSyn, Segment.isSyn, hsyn, hrst, hack]
          have notAck : rx.seg.isSynAck = false := by rw [rxSeg]; simp [Segment.isSynAck, Segment.isSyn, hsyn, hrst, hack]
          simp only [rxSeg] at initial notAck
          have action : rx.d.action = .process := rfl
          simp [peerSyns, withPrefix, withPrefixAux, rxs, Event.rx?, initial, notAck, rxSeg, action]
        refine ⟨fun sent member => by rw [emptySent] at member; cases member, fun first fM second sM => ?_⟩
        rw [peer, List.mem_singleton] at fM sM; rw [fM, sM]
    · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0
      exact hrows.all_syns_ws n hn_l c0 hc0 hnc
  have hrows' : RowsInv mem laws config key s2 cs' (l ++ [.host he]) :=
    { count_ok := by obtain ⟨n0, h1, h2⟩ := hrows.count_ok; exact ⟨n0, finalCount.trans h1, h2⟩
      gen_mono := fun j rj g hsj hmem => by
        have hmem_l := (hnames' _).mp hmem
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · rw [hr'_gen]; exact hrows.gen_mono at_ row g hslot hmem_l
        · exact hrows.gen_mono j rj g hs_old hmem_l
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hcms'
        · exact hrows.cold_mask_sound j rj hs_old
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rst
        · exact hrows.live_no_reset j rj hs_old hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rep_cl
        · exact hrows.live_no_close_report j rj hs_old hne
      est_fin_none := fun j rj hsj established => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · rw [hr'_st] at established; cases established
        · exact hrows.est_fin_none j rj hs_old established
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rxsh
        · exact hrows.rx_shift_eq j rj hs_old
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> rw [hr'_st] at h0 <;> cases h0
        · exact hrows.pre_sync_clean j rj hs_old
      send_max_le_buf := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_smax
        · exact hrows.send_max_le_buf j rj hs_old hft
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · exact retransLimits
        · exact hrows.retrans_limits_wf j rj prior
      ts_offset_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · dsimp only [finalRow]; rw [hr'_ends]; exact offsetValue
        · exact hrows.ts_offset_sync j rj prior hft
      receive_shift_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · dsimp only [finalRow]; rw [hr'_st]
          cases scaling : row'.agreed.scaling <;> simpa only [scaling] using receiveShift
        · exact hrows.receive_shift_sync j rj prior hft
      syn_una_iss_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · have seated : finalRow.send.una = finalRow.send.iss := by
            obtain ⟨actual1, accepted1, -, -, -, -, -, -, -, -, -, -, -, -, iss, una, -⟩ :=
              accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                (bufLaw laws) { row with now := eff } decoded.options.mss
                decoded.options.window_scale decoded.options.sack_permitted sg ends eff
            rw [hacc] at accepted1; have same : row' = actual1 := ok_inj accepted1
            change row'.send.una = row'.send.iss; rw [same]; exact una.trans iss.symm
          exact ⟨fun _ => seated, fun _ => Or.inr (Or.inl hr'_st)⟩
        · exact hrows.syn_una_iss_sync j rj hs_old hft
      reopen_no_syn_data := reopenNoSynData
      listen_start_clean := listenStartClean
      all_syns_ws := allSynsWindowScale
      slot_wf := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hs_old⟩
        · have noClosed : finalRow.state ≠ .Closed := fun closed => by rw [hr'_st] at closed; cases closed
          have noListen : finalRow.state ≠ .Listen := fun listen => by rw [hr'_st] at listen; cases listen
          refine ⟨hring_r', hring_s', hrb_len', hsb_len', her_len', hsk_len', hsk_inv', her_inv',
            had', hch', hka_b', hut_b', hidle_iff',
            fun hcl => (noClosed hcl).elim, fun hl => (noListen hl).elim, fun _ => ?_⟩
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩ := hft_wf'
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
            inc', by rw [hrid]; simp [cs'], (by simpa only [hrid] using matchedFinalRow), by rw [hr'_gen]; exact hgen_pos⟩
        · have hw := hrows.slot_wf j rj hs_old
          have hnm_ne := hslot_ne_nm j rj hja hs_old
          refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hl
            obtain ⟨hwk, c0, hgl, hm, hg⟩ := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨hwk, c0, by simp [cs', hnm_ne, hm.in_names, hgl], hrm_other _ _ _ hnm_ne hm, hg⟩
          · intro hft
            obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
                a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hgl, hm, hg⟩ :=
              hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
              c0, by simp [cs', hnm_ne, hm.in_names, hgl], hrm_other _ _ _ hnm_ne hm, hg⟩
      closed_inc_ended := fun n hn c0 hc0 hnot => by
        have hn_l := (hnames' n).mp hn
        have hc_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ h1
            · apply False.elim; apply hnot
              refine ⟨at_, finalRow, (hslot2_cases at_ finalRow).mpr (Or.inl ⟨rfl, rfl⟩), ?_, hrid, matchedFinalRow⟩
              rw [hr'_st]; intro impossible; cases impossible
          · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0; exact hc0
        have hnot_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_cl, hid, hrmj⟩
          by_cases hja : j = at_
          · subst hja
            have rj_eq : rj = row := by obtain ⟨_, _, _, h1⟩ := hsj; exact Option.some.inj (ok_inj (h1.symm.trans hrow_at))
            subst rj_eq; have hn_eq : n = nm := hid.symm; subst hn_eq
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · have := ended_of_mem_init_linked'' init inc hrec_nm.2.1 c0 h1
              rw [hrmj.not_ended] at this; cases this
            · have differentLength : inc'.own.length ≠ inc.own.length := by simp [inc']
              have incarnationEq : inc' = inc := by
                rw [hcs_nm] at hc_old
                rcases List.mem_append.mp hc_old with previous | last
                · have endedOld := ended_of_mem_init_linked'' init inc hrec_nm.2.1 inc' previous
                  rw [hrmj.not_ended] at endedOld; cases endedOld
                · exact List.mem_singleton.mp last
              exact differentLength (congrArg (fun z : Inc Msg => z.own.length) incarnationEq)
          · have hnm_ne := hslot_ne_nm j rj hja hsj; rw [hid] at hnm_ne
            exact hnot ⟨j, rj, (hslot2_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_cl, hid,
              hrm_other n rj c0 hnm_ne hrmj⟩
        obtain ⟨ended, endpointTrace, -⟩ := hrows.closed_inc_ended n hn_l c0 hc_old hnot_old
        refine ⟨ended, endpointTrace, fun recoverable =>
          TcpLayerTopCloseHelpers.closed_inc_ack_of_recoverable hreads'
            (reopenNoSynData n hn) (listenStartClean n hn) (allSynsWindowScale n hn c0 hc0)
            (fun e member t0 time => by rw [← hclk_inv'.clock_eq]; exact hclk_inv'.host_time_le e member t0 time)
            recoverable hn hc0 ended⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hft1 hft2 => by
        have hno_match_ends : ∀ k rk, SlotSome mem s k rk → HasFourTuple rk.state → rk.ends ≠ ends := by
          intro k rk hsk hftk heq; apply hml.2 k rk hsk
          refine ⟨hftk, by rw [heq, hhel], by rw [heq, hher], ?_⟩
          rw [heq, hhen]; cases net <;> simp [swapNet]
        rcases (hslot2_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot2_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · rw [hr'_ends]; exact (hno_match_ends j r2 hs2' hft2).symm
        · rw [hr'_ends]; exact hno_match_ends i r1 hs1' hft1
        · exact hrows.unique_tcb i j r1 r2 hij hs1' hs2' hft1 hft2
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp => by
        rcases (hslot2_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot2_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · rw [hr'_st] at hl1; cases hl1
        · rw [hr'_st] at hl2; cases hl2
        · exact hrows.unique_listen i j r1 r2 hij hs1' hs2' hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · rw [hnb_row'.2.2.2.2.2.2.2.2.2.1] at hftw; cases hftw
        · have h0 := hrows.reopen_saved_sync j rj c0 ha0 hftw
          have hnm_ne := hslot_ne_nm j rj hja ha0.1
          have hnm_l := (hnames' _).mp (hrm_other _ _ _ hnm_ne ha0.2.2.2).in_names
          simpa [cs', hnm_ne, hnm_l] using h0 }
  have hnb' := listen_syn_not_before hnb (by rw [finalClock]; exact hclk_le)
    hact_cases hslot2_cases hr'_st hnb_row'
  have hdue' : DueInv mem laws s2 cs' (l ++ [.host he]) :=
    dueInv_after_listen_syn hdue hact_cases hslot2_cases hr'_owes hr'_rst
      matchedFinalRow.no_pending_obl hproto' (needsAck_listen_syn agreed' rx rfl rfl)
      finalClock hclk_le finalReports
  -- `RecordsInv` via `TcpLayerTopRowsInvPlusArrive.recordsInv_accept_syn`:
  obtain ⟨acceptedFacts, _, _, _, _⟩ := accept_syn_with_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } row' decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg ends eff hlis hacc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchal_cnt, hchal_win,
    hhandoff, hprobe_seen, hece_off, _, _⟩ := acceptedFacts
  have hlog' : entries inc'.log = entries inc.log ++ [.received rx more] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received rx more)])) =
      entries (inc.carried ++ inc.own) ++ [.received rx more]
    rw [← List.append_assoc, entries_snoc_entry]
  have hecn_mark : row'.agreed.ecn = conn.Ecn.On → TcpProtoSpec.ecnMayMark inc'.proto = true := by
    intro hon
    have hsync_ecn := (hrm_new.ecn_sync (by rw [hr'_st]; trivial)).1
    have hecn_on : TcpProtoSpec.ecnOk inc'.agreed inc'.proto = true := hsync_ecn.mpr hon
    unfold TcpProtoSpec.ecnMayMark
    rw [hproto'] at hecn_on ⊢
    -- On `inc'.proto = [.received rx]`, `txs = []` and `peerSyns = [seg]` with `seg.header.flags.ece && cwr = true` from `ecnOk`.
    unfold TcpProtoSpec.ecnOk at hecn_on
    simp only [ourSyns, txs, List.filterMap, Event.tx?, List.filter_nil, List.all_nil, Bool.true_and] at hecn_on ⊢
    exact hecn_on.2
  have hrec' : RecordsInv laws s2 cs' :=
    recordsInv_accept_syn hrec hrows finalCount finalOther hslot hlis finalSelected
      (by simp [cs']) (fun n hne hn => by simp [cs', hne, hn]) hacc hhandoff hprobe_seen
      hent_ok hls.2.2.1 hlog' hproto' (fun hoff => by rw [hece_off]) hecn_mark
      (by rw [hr'_now]; exact hchal_win) hchal_cnt
  have hPlus2 : TcpTopInvPlus mem laws config key s2 (l ++ [.host he]) (h ++ xs) :=
    ⟨hkept', hclk_inv', hqueue', ⟨cs', hreads', ⟨hrows', hrec'⟩, hnb', hdue'⟩,
      hRel.no_wire_close.appendCalls (NoWireClose.conn (by intro _ equal; cases equal)),
      hRel.open_first.appendCalls (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))⟩
  exact ⟨[.host he], hPlus2, hAt, hOnTime_of_rows hrows'⟩

/-- Second-lookup listener usable-MSS SYN accept arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_accept_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (usable : ListenSynMssUsable row decoded)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem sf final) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, _, read, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨sequence, _, flags, _, _, _, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have decodedFlags : wireSegment.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
  have wireRst : wireSegment.header.flags.rst = false := by rw [decodedFlags, ← flags, resetBit, noRst]; rfl
  have wireNoAck : wireSegment.header.flags.ack = false := by rw [decodedFlags, ← flags, ackBit, noAck]; rfl
  have wireSyn : wireSegment.header.flags.syn = true := by rw [decodedFlags, ← flags, synBit]; exact bne_iff_ne.mpr synSet
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice wireSegment.mssValues (decoded.options.mss.map (·.val)) := by
    rw [options.mss]; exact choice wireSegment.mssValues
  have scaleChoice : OptionChoice wireSegment.wsValues (decoded.options.window_scale.map (·.val)) := by
    rw [options.ws]; exact choice wireSegment.wsValues
  have timestampChoice : OptionChoice wireSegment.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice wireSegment.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [options.ts]; exact choice wireSegment.tsValues
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) => item.ip.ipOptions = [] ∧ item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← read]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ipOptions, returnRoute, sourceMatch⟩ := inputMetadata
  have admitSyn : syn_ignored decoded.fields.flags sy net = ok false := by rw [← flags]; exact admitted
  obtain ⟨mode, readMode, validate⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags wireSegment decodedFlags
  rw [syns] at readMode; obtain rfl := ok_inj readMode
  rw [admitSyn] at validate
  have nativeAdmitted : discardsSyn
      ({ segment := wireSegment
         broadcastDestination := dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
           (netSwap (TcpSegmentRfc.netOf net)).localGroup
         sourceValid := !dg.source_directed_broadcast && !dg.source_anycast &&
           !(netSwap (TcpSegmentRfc.netOf net)).remoteGroup
         sourceUnspecified := unspecifiedSource (TcpSegmentRfc.netOf net).localAddress } : Arrival) = false := by
    cases net <;> exact (ok_inj validate).symm
  have inputAdmitted : discardsSyn
      ({ segment := wireSegment, broadcastDestination := input.facts.broadcastDestination
         sourceValid := input.facts.sourceValid, more := input.facts.more
         ce := input.facts.ce, returnRoute := input.facts.returnRoute
         sourceUnspecified := unspecifiedSource (tcpToAddr src) } : Arrival) = false := by
    change (wireSegment.header.flags.syn &&
      (input.facts.broadcastDestination || !input.facts.sourceValid ||
        unspecifiedSource (tcpToAddr src))) = false
    rw [broadcast, sourceValid, ← netOf_source_of_network network]; exact nativeAdmitted
  have localUnicast : (netSwap (TcpSegmentRfc.netOf net)).localGroup = false :=
    (Bool.or_eq_false_iff.mp unicast).2
  have localTime : row.now.val ≤ clock.val := by rw [← clockAfter]; exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, _, rows0, _, _⟩ := prior.toRel.witness
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf index row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listens).1
  obtain ⟨ends, readEnds, endsLocal, endsRemote, endsNet⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot; exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain; obtain rfl := ok_inj readAgain
  let row1 : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨offset, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec after.key ends
  obtain ⟨accepted, acceptRun, acceptedState, _, _, _, _, _, _, _, _, _, _, acceptedReports, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock
  let stamped : conn.Conn Bf Rn :=
    { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
  have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by rw [stamps, Option.isSome_map]
  have usableStampMss : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome))) = false := by
    rw [stampsPresent]; exact usable
  have nonzeroMss : accepted.agreed.send_mss ≠ 0#u64 := by
    intro zero
    obtain ⟨m, decodedMss, small⟩ :=
      TcpLayerDispatch.accept_syn_zero _ _ _ _ row1 accepted _ _ _ seg ends clock acceptRun zero
    rw [decodedMss] at usableStampMss
    have rejectedMss : m.val + 20 ≤ synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome) := by
      rcases small with atZero | ⟨under, offer, stamp⟩
      · rw [atZero]; cases row.settings.offer_timestamps && seg.stamps.isSome <;> decide
      · change row.settings.offer_timestamps = true at offer
        rw [offer, stamp]; simpa [synHdrSize, fixedHeaderLen] using under
    simp [rejectedMss] at usableStampMss
  have listened : listen bR bM eR eM row1 after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock = ok (.None, stamped) := by
    rw [(listen_spec bR bM eR eM row1 after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock).2.2.1 noRst noAck (bne_iff_ne.mpr synSet),
      offsetRun, bind_ok, acceptRun, bind_ok]
    simp only [nonzeroMss, ↓reduceIte]; rfl
  have answered : arrive_row_with bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.None, stamped) :=
    (listener_row_reads bR bM eR eM row after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar localTime).trans listened
  have quietReset : Tcp.row_would_owe_reset mem after index seg = ok false := by
    unfold Tcp.row_would_owe_reset
    rw [readRow, bind_ok, has_flag']
    simp [noRst, show row.incarnation.state = .Listen from listens, has_flag', noAck]
  have quietOpening : Tcp.listen_syn_would_owe_reset mem after index seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index row seg decoded.options.mss
      readRow listens, usableStampMss, Bool.and_false]
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
    starting net bytes sy ce startNow clock decoded seg initial index clocked after row back ends
    present echo advance decode segment admitted stampMarks find tick next mutate listens readEnds
    false false (fun _ => quietReset) (fun _ => quietOpening)
  obtain ⟨tos, tosRun⟩ : ∃ tos : U8, conn.Conn.tx_tos bR bM eR eM stamped 0#u64 0#u64 arrive.RST = ok tos := by
    unfold conn.Conn.tx_tos
    cases stamped.agreed.ecn <;> simp [arrive.has, arrive.RST, arrive.SYN, arrive.ACK, lift]
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM stamped tos stamped.hop_limit := by
    have state : stamped.incarnation.state = .SynReceived := acceptedState
    refine ⟨fun closed => ?_, fun _ => ⟨tosRun, rfl⟩⟩
    rw [state] at closed; rcases closed with impossible | impossible <;> cases impossible
  have run := (take.2 (fun impossible => by cases impossible.2) .None stamped tos stamped.hop_limit
    answered marks).1 rfl
  have reportsKeep : (stamped.reports.pending || after.reports_owed) = after.reports_owed := by
    change (accepted.reports.pending || after.reports_owed) = after.reports_owed
    rw [acceptedReports]
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  rw [reportsKeep] at run
  let final : Tcp M Bf Rn Rw Ow := { after with rows := back (some stamped) }
  obtain ⟨sf, arrived, obs⟩ := publicRun _ final run
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate stamped
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨suffix, related, atTime, onTime⟩ :=
    listen_syn_accept_plus clock proto dg src dst net bytes sy input
      decoded wireSegment index row prior network decode admitSyn next slot listens wireRst wireNoAck
      wireSyn receivedWire header mssChoice scaleChoice timestampChoice inputBytes inputLocal ipOptions
      sourceMatch returnRoute inputAdmitted (broadcast.trans unicast) localUnicast read
      clock offset final accepted seg ends effective sequence flags stamps endsLocal endsRemote
      (by cases net <;> exact endsNet) offsetRun acceptRun rfl rfl rfl rfl rfl rfl rfl rfl rfl clockAfter
      sameCount (by rw [rowReads index, ite_eq_left rfl])
      (fun j other => by rw [rowReads j, ite_eq_right other])
  have suffixClock : (tcpHostForm config.receive_bytes key).clock (l ++ events) clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs related atTime onTime

/-- Complete post-closing-tick `ArriveOblPlus` dispatcher covering all 8 second-lookup arms
(listener ignored, listener full-queue untaken, listener ACK reset, listener zero-MSS SYN reset,
listener usable-MSS SYN accept, closed-port full-queue untaken, closed-port `<RST>` drop, and
closed-port non-`<RST>` reset), generalized over `start` / `startNow` / `TcpObsEq` so it serves
both `ce = true` and `ce = false` (`take_route` + `fold`) identically. -/
theorem finish_open_after_closing_tick_plus
    {s start after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now startNow : U64} {b : Bl}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (total : PrepareTotal mem laws config key)
    (offerRead : OfferTimestampsRead laws)
    (four : HasFourTuple row.state)
    (unicast : DestinationUnicast b)
    (sameOwedStart : start.owed = s.owed ∧ start.owed_len = s.owed_len)
    (startRel : TcpTopRel mem laws config key start (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)])) h)
    (clockMatch : (effNow start startNow).val = (tcpHostForm config.receive_bytes key).clock l now)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem start i row ∧ ce_of net dg = ok ce)
    (startTarget : TargetsRow mem start b i row hasFin)
    (publicRun : ∀ r final, Tcp.take_general mem start net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now b = ok (.Done, sf) ∧ TcpObsEq mem sf final)
    (step : Tcp.step_clock mem start startNow = ok (effNow start startNow, stepped start startNow))
    (tick : Tcp.tick_row_for_take mem (stepped start startNow) i (effNow start startNow) = ok (true, after))
    (frame : TickFrame mem (stepped start startNow) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes key).At (effNow start startNow).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow start startNow).val (effNow start startNow).val)
    (controlOf : ∀ proto dg src dst decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))) :
    ArriveOblPlus mem laws config key s l h now b := by
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    keep, _, _, _⟩ := observed
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', keepSeg, findStepped, lookup⟩ :=
      open_after_closing_tick_lookup startNow b startRel startTarget four step tick frame currentSlot closed
  have consistent := input.symm.trans transport
  injection consistent with upwardEq; injection upwardEq with _ _
  subst p; subst d
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  rw [decode] at decode'; injection (ok_inj decode') with _; subst decoded'
  rw [syns] at syns'; obtain rfl := ok_inj syns'
  have inputEq : b = .Upward (.Transport proto dg) := input
  subst input
  have broadcastFree := unicast _ _ _ _ _ rfl addresses network
  have clockAfter : after.clock = effNow start startNow := frame.clock.trans (stepped_clock start startNow)
  have sameLen : after.owed_len = s.owed_len := by
    rw [frame.owed_len]; unfold stepped; split <;> exact sameOwedStart.2
  have sameOwed : after.owed = s.owed := by
    rw [frame.owed]; unfold stepped; split <;> exact sameOwedStart.1
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have prepare := prepare_owed total now rel
  have atTime' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by
    rw [← clockMatch]; exact atTime
  have onTime' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← clockMatch]; exact onTime
  rcases lookup with ⟨index, listener, _, slot, listening, found⟩ |
      ⟨unmatched, restart, receiveReset, untaken⟩
  · by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
        (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8)
    · exact finish_open_due_listener_ignored_plus now (effNow start startNow) startNow proto dg
        addresses network data syns decode segment keepSeg broadcastFree step findStepped tick
        found slot listening ignore clockAfter clockMatch kept atTime onTime publicRun
    · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := by by_contra set; exact ignore (.inl set)
      have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨ (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
        by_contra none; simp only [not_or, not_not] at none; exact ignore (.inr ⟨noRst, none.1, none.2⟩)
      have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index = ok (some listener) := by
        obtain ⟨_, _, _, read⟩ := slot; exact read
      have wouldReset : Tcp.row_would_owe_reset mem after index seg = ok ((seg.flags &&& arrive.ACK) != 0#u8) := by
        unfold Tcp.row_would_owe_reset; rw [readRow, bind_ok, has_flag']
        simp [noRst, show listener.incarnation.state = .Listen from listening, has_flag']
      have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index listener seg
        decoded.options.mss readRow listening
      let open_ := (Flags.ofNat seg.flags.val).syn && !(Flags.ofNat seg.flags.val).rst &&
        decoded.options.mss.any (fun m => decide (m.val + 20 ≤
          synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome)))
      by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧
          (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true
      · obtain ⟨ends, readEnds, _, _, _⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
        obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
        rw [readRow] at readAgain; obtain rfl := ok_inj readAgain
        have take := (TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
          start net bytes sy ce startNow (effNow start startNow) decoded seg i index (stepped start startNow) after
          listener back ends present echo step decode segment keepSeg stamps findStepped tick found
          mutate listening readEnds ((seg.flags &&& arrive.ACK) != 0#u8) open_
          (fun _ => wouldReset) (fun _ => opening)).1 offered
        obtain ⟨sf, arrived, obs⟩ := publicRun _ _ take
        have control := controlOf proto dg src dst decoded seg inputEq addresses network data decode
          segment (fullBefore offered.1) (by simp [noRst])
        exact finish_open_due_untaken_plus now _ rel (fullBefore offered.1) prepare control
          arrived obs kept atTime' onTime'
      · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
            after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same; apply offered; refine ⟨UScalar.eq_of_val_eq ?_, owes⟩; rw [Slice.len_val]; exact same
          omega
        by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
        · exact finish_open_due_listener_reset_ack_plus now (effNow start startNow) startNow proto dg
            addresses network data syns decode segment keepSeg broadcastFree step findStepped tick
            found slot listening noRst ackSet (roomOf (by simp [bne_iff_ne.mpr ackSet]))
            clockAfter clockMatch kept atTime onTime publicRun
        · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
          have synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
            rcases flagged with ack | syn
            · exact absurd ack ackSet
            · exact syn
          obtain ⟨_, _, _, _, _, _, _, stamps⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
          have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
            rw [stamps, Option.isSome_map]
          by_cases usable : ListenSynMssUsable listener decoded
          · exact finish_open_due_listener_accept_plus now (effNow start startNow) startNow proto dg
              addresses network data syns decode segment keepSeg broadcastFree step findStepped tick
              found slot listening noRst noAck synSet usable clockAfter clockMatch kept atTime onTime publicRun
          · have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
              have test := TcpLayerArrive.has_rst seg.flags
              rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
            have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
              have test := TcpLayerArrive.has_syn seg.flags
              rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test; exact (ok_inj test).symm
            have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
                synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) = true := by
              rw [stampsPresent]; unfold ListenSynMssUsable at usable
              by_contra no; exact usable (Bool.eq_false_iff.mpr no)
            have opens : open_ = true := by
              simp only [open_, resetBit, synBit, noRst, small, bne_iff_ne.mpr synSet]; rfl
            exact finish_open_due_listener_zero_mss_plus offerRead now (effNow start startNow) startNow
              proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped tick
              found slot listening noRst noAck synSet usable (roomOf (by rw [opens, Bool.or_true]))
              clockAfter clockMatch kept atTime onTime publicRun
  · cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · obtain ⟨sf, arrived, obs⟩ := publicRun .Untaken after (untaken ce full resetFlag)
        have control := controlOf proto dg src dst decoded seg inputEq addresses network data decode
          segment (fullBefore full) resetFlag
        exact finish_open_due_untaken_plus now _ rel (fullBefore full) prepare control
          arrived obs kept atTime' onTime'
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same; apply full; apply UScalar.eq_of_val_eq; rw [Slice.len_val]; exact same
          omega
        have resume (r next) (run : Tcp.take_general mem after net bytes sy ce (effNow start startNow) =
            ok (r, next)) :
            ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
              TcpObsEq mem sf next := by
          apply publicRun r next; rw [restart ce (.inr full)]; exact run
        exact finish_open_due_closed_plus now (effNow start startNow) proto dg addresses network data
          decode segment syns keep broadcastFree resetFlag unmatched roomAfter clockAfter clockMatch
          kept atTime onTime resume
    · obtain ⟨owed, view, raw⟩ := receiveReset ce resetFlag
      obtain ⟨sf, arrived, obs⟩ := publicRun .Closed { after with owed := owed } raw
      exact finish_open_due_closed_rst_plus now (effNow start startNow) proto dg addresses network data
        decode segment broadcastFree resetFlag unmatched view clockAfter clockMatch kept atTime onTime
        arrived obs

/-- **`ArriveOblPlus` for a due open-data arrival whose `tick_row_for_take` closed slot `i`.**
Discharges `controlOnly` for idle closes and outstanding-R2 aborts via `open_due_controlOnly`,
delegating only deferred-R2 aborts on a full reset ring to `deferredControl`. -/
theorem arrive_open_tick_closed_plus
    {s start after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now startNow : U64} {b : Bl}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (total : PrepareTotal mem laws config key)
    (offerRead : OfferTimestampsRead laws)
    (openRow : IsOpenDataState row.state)
    (unicast : DestinationUnicast b)
    (sameOwedStart : start.owed = s.owed ∧ start.owed_len = s.owed_len)
    (sFind : ∀ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (sSlot : SlotSome mem s i row)
    (startRel : TcpTopRel mem laws config key start (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)])) h)
    (effEq : effNow start startNow = effNow s now)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem start i row ∧ ce_of net dg = ok ce)
    (startTarget : TargetsRow mem start b i row hasFin)
    (publicRun : ∀ r final, Tcp.take_general mem start net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now b = ok (.Done, sf) ∧ TcpObsEq mem sf final)
    (step : Tcp.step_clock mem start startNow = ok (effNow start startNow, stepped start startNow))
    (tick : Tcp.tick_row_for_take mem (stepped start startNow) i (effNow start startNow) = ok (true, after))
    (frame : TickFrame mem (stepped start startNow) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes key).At (effNow start startNow).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow start startNow).val (effNow start startNow).val)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))) :
    ArriveOblPlus mem laws config key s l h now b := by
  have four : HasFourTuple row.state := open_data_has_four_tuple openRow
  have ⟨_, _, _, _, _, _, _, _, _, dec0, _, _, _, startSlot, _⟩ := observed
  obtain ⟨_, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  obtain ⟨_, sameRows, _, _, steppedRel, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads startNow startRel reads startRows notBefore dueBefore
  have steppedSlot : SlotSome mem (stepped start startNow) i row := by
    unfold SlotSome; rw [show (stepped start startNow).rows = start.rows from sameRows]; exact startSlot
  have closes := open_tick_closes steppedRel steppedSlot openRow tick rfl
  rw [effEq] at closes
  have clockMatch : (effNow start startNow).val = (tcpHostForm config.receive_bytes key).clock l now := by
    rw [effEq]; exact TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  refine finish_open_after_closing_tick_plus rel total offerRead four unicast sameOwedStart
    startRel clockMatch observed startTarget publicRun step tick frame currentSlot closed kept
    atTime onTime ?_
  intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' full noRst'
  obtain ⟨_, idle | ⟨_, _, outstanding, _⟩ | ⟨defDue, reached⟩⟩ := closes
  · rw [dec0] at dec'; injection (ok_inj dec') with sameDec; subst sameDec
    exact open_due_controlOnly (h := h) (proto := proto') rel four
      (idle_close_control_guard rel sSlot idle) addr' net' data' dec0 segOf'
      (sFind proto' dg' src' dst' decoded' input' addr' net' data' dec0) sSlot noRst'
  · rw [dec0] at dec'; injection (ok_inj dec') with sameDec; subst sameDec
    exact open_due_controlOnly (h := h) (proto := proto') rel four (.inl outstanding)
      addr' net' data' dec0 segOf'
      (sFind proto' dg' src' dst' decoded' input' addr' net' data' dec0) sSlot noRst'
  · exact deferredControl defDue reached full proto' dg' net bytes decoded' seg' input' data' dec' segOf' noRst'

end ClosingTickSecondLookup


/-! ## Section 4: Quiet and due open-data arrival over `TcpTopInvPlus` -/

section QuietAndDueOpenData

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried quiet open-data arrival (`ArriveOblPlus`):**
handles BOTH `hasFin = false` and `hasFin = true`, BOTH `ce = false` and `ce = true`,
via `TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records`
and `openData_classified_step_records`. -/
theorem openData_quiet_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (H : TcpTopInvPlus mem laws config key s l h)
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (target : TargetsRow mem s b at_ row hasFin)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (quietGo : DataQuietGoPlusStep)
    (peerFinGo : PeerFinGoPlusStep)
    (goRecords : OpenGoRowRecords) :
    ArriveOblPlus mem laws config key s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  have hrecObl : ArriveOblRecords mem laws config key s cs l h now b := by
    refine TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records
      H.toRel reads rows notBefore due target ?_
    intro proto dg src dst net bytes sy ce base effective hb ha hn hd hunicast hsy hce hroute
      baseRel baseReads baseRows baseNb baseDue baseRec baseClock baseTarget
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
    let L0 : List (CallsEv Msg) := l ++ prelude
    let now1 : U64 := arrivalClock base effective
    have hnow1_eq : now1 = arrivalClock s now := by
      rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow base effective,
        TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow s now]
      exact effNow_route_eq mem s base now effective ce hroute
    have hnow1_t : now1.val = t := by
      rw [hnow1_eq]
      show (arrivalClock s now).val = (tcpHostForm config.receive_bytes key).clock l now
      rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow, effNow_val]
      unfold Machines.Rfc.clock
      rw [← H.toRel.clock_inv.clock_eq]
    obtain ⟨p', d', src', dst', net', bytes', decoded, sy', hb', ha', hn', hd', hdec, hsy', hign,
      hfind, hslot, hfin_eq⟩ := baseTarget
    have hpd : p' = proto ∧ d' = dg := by
      have heq := hb'.symm.trans hb
      injection heq with hu; injection hu with h1 h2; exact ⟨h1, h2⟩
    subst hpd.1; subst hpd.2
    rw [ha] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
    rw [hn] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
    rw [hd] at hd'; obtain rfl := ok_inj hd'
    rw [hsy] at hsy'; obtain rfl := ok_inj hsy'
    have hce_eq : ce = dgCeBit dg := ok_inj (hce.symm.trans (ce_of_eq_dgCeBit ha hn))
    subst hce_eq
    obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
    obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
    have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
    have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
    -- 1. Advance `base` clock to `now1` (`s1`), keeping `cs` and `RecordsInv`.
    obtain ⟨relC0, atC0, onC0, hRC0, hRowsC0, hNbC0, hDueC0⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with effective []
        (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs])
        baseRel baseReads baseRows baseNb baseDue
    let s1 : Tcp M Bf Rn Rw Ow := { base with clock := now1 }
    have hs1_eq : s1 = (if effective > base.clock then { base with clock := effective } else base) := by
      dsimp only [s1, now1, arrivalClock]; split <;> rfl
    let L : List (CallsEv Msg) := L0 ++ [.clockTick t]
    have rel1 : TcpTopRel mem laws config key s1 L h := by
      rw [hs1_eq]; simpa only [L, List.append_nil, baseClock] using relC0
    have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog L) cs := by
      simpa only [L, baseClock] using hRC0
    have hRows1 : RowsInv mem laws config key s1 cs L := by
      rw [hs1_eq]; simpa only [L, baseClock] using hRowsC0
    have hNb1 : NotBeforeInv mem laws s1 cs L := by
      rw [hs1_eq]; simpa only [L, baseClock] using hNbC0
    have hDue1 : DueInv mem laws s1 cs L := by
      rw [hs1_eq]; simpa only [L, baseClock] using hDueC0
    have hRec1 : RecordsInv laws s1 cs := baseRec records
    have atC : r.At t [.clockTick t] := by dsimp only [r]; simpa only [baseClock] using atC0
    have onC : OnTime r L0 [.clockTick t] t t := by dsimp only [r]; simpa only [baseClock] using onC0
    -- 2. Bump slot `at_` row clock to `now1` (`s1b`, `row0`), keeping `cs` and `RecordsInv`.
    have hle : row.now.val ≤ now1.val := by
      have h0 := baseRel.clock_inv.row_now_le at_ row hslot
      have h1 : now1.val = max effective.val base.clock.val := by
        rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow, effNow_val]
      omega
    let row0 : conn.Conn Bf Rn := { row with now := now1 }
    have hslot1 : SlotSome mem s1 at_ row := hslot
    obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
    obtain ⟨_, back0, erow0, emut0⟩ := laws.rows.1 s1.rows at_
    rw [hread1] at erow0; obtain rfl := ok_inj erow0
    obtain ⟨ecount0, eread0⟩ := laws.rows.2.1 s1.rows at_ row back0 emut0 row0
    let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back0 (some row0) }
    have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b at_ row0 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount0,
        fun j hj => by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row0)) j = _
          rw [eread0]; simp only [hj, ↓reduceIte],
        by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row0)) at_ = _
          rw [eread0]; simp⟩
    obtain ⟨rel1b, hRows1b, hNb1b, hDue1b⟩ :=
      TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records rel1 hR1 hRows1 hNb1 hDue1
        ⟨n1, hcount1, hi1, hread1⟩ hup id id rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
        (fun hsi => TcpLayerTopTimersTickFrame.slotInv_host
          (TcpLayerTopTimersTickNow.slotInv_now_bump hsi hle (le_refl _)) hup.clock id id)
    have hRec1b : RecordsInv laws s1b cs :=
      recordsInv_of_now_bump hRec1 ⟨n1, hcount1, hi1, hread1⟩ hle ecount0 hup.other hup.at_row
    have hslot1b : SlotSome mem s1b at_ row0 := ⟨n1, ecount0.trans hcount1, hi1, hup.at_row⟩
    -- 3. Establish `arrive_row_with` and `arrive_open_general_with` totality on `row0`.
    have hwf1b := slotWf_of_rowsInv hRows1b hslot1b
    have hsound1b := hRows1b.cold_mask_sound _ _ hslot1b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc0, hlast0, hmatch0, _⟩ := (hRows1b.slot_wf at_ row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
    have hst6 := open_data_state6 (st := row0.state) openRow
    have hco0 : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc0.agreed inc0.proto :=
      hmatch0.crossing_offers h4t
    obtain ⟨rs0, env0⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows1b hslot1b hst6 hmatch0
      (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows1b hR1 hslot1b hst6
        hlast0 hmatch0 hco0)
    have hsyn_est := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows1b hslot1b
    have hquiet_now1 : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := by
      rw [hnow1_eq]; exact quiet
    have htick : TcpLayerTopDataGeneralRowWith.rowTick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row0 now1 = ok row0 := by
      have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
      have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := hquiet_now1
      simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, hwake0]
    obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
      decoded.fields.source_port decoded.fields.destination_port
    have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 row0 base.key decoded sg bytes net decoded.fields.source_port
      decoded.fields.destination_port (dgCeBit dg) now1 ends htick
      (open_data_open_with_state openRow) hends
    obtain ⟨final, hopen_with, hrun⟩ :=
      arrive_open_with_open_data_reduce_and_total row decoded sg bytes ends (dgCeBit dg) now1
        openRow hwf1b hsound1b env0 hsyn_est (by omega) (by omega)
    have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row0 base.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
          ok (.None, final) := by
      rw [hrow_arr]; exact hopen_with
    -- 4. Run unified classified open-data step on `(s1b, row0)`.
    obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem base net decoded.fields.source_port
      decoded.fields.destination_port at_ row hfind hslot h4t
    have hrun_row0 : arrive.Conn.arrive_open_general_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row0 sg bytes (runSack row0 decoded sg (dgCeBit dg))
        (runSackLen row0 decoded sg (dgCeBit dg))
        (if sackUsed row0 decoded sg (dgCeBit dg) then dgCeBit dg else false) =
          ok (arrive.Reply.None, final) := hrun
    obtain ⟨rows_final, es, hcnt_f, hat_f, hother_f, hst_disj, hRel', hAt', hOT', hStep'⟩ :=
      openData_classified_step_records (hasFin := hasFin) now1 b rel1b hR1 hRows1b hNb1b hDue1b
        hRec1b hslot1b openRow rfl rfl hb ha hn hd hdec hseg hsy hign hunicast
        hdp_eq hsp_eq hnet_m hfin_eq hrun_row0 quietGo peerFinGo goRecords
    -- 5. Execute `Tcp.take_general` on `base` and transport `TcpTopRel` + `RecordsStep` via `TcpObsEq`.
    have hclk_step : Tcp.step_clock mem base effective = ok (now1, { base with clock := now1 }) := by
      unfold Tcp.step_clock; dsimp only [now1, arrivalClock]; split <;> rfl
    have hfind1 : Tcp.find_for mem { base with clock := now1 } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) :=
      TcpLayerTopDataTake.find_for_congr mem base { base with clock := now1 } net _ _
        rfl (fun _ => rfl) _ hfind
    have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
      rw [(baseNb.time_wait_only at_ row hslot (open_data_state_ne openRow).2.1).2]
      exact fun h0 => Bool.false_ne_true h0.2
    have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases he : base.advice_owed with
      | false => rw [baseRel.host_queue.advice_owed_sound he at_ row hslot]; rfl
      | true => exact Bool.or_true _
    have hrep_eq : (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (final.reports.pending || base.reports_owed) := by
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : base.reports_owed with
        | true => cases final.reports.pending <;> rfl
        | false =>
          have := baseRel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this
    have ⟨rows_take, htake, hcount_t, hrow_t, hother_t⟩ :
        ∃ rows_take,
          Tcp.take_general mem base net bytes sy (dgCeBit dg) effective = ok (.Row at_, { base with
            clock := now1
            rows := rows_take
            reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
            advice_owed := row.retrans.negative_advice_owed || base.advice_owed }) ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_take =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_take at_ = ok (some final) ∧
          (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_take j =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j) := by
      rcases hst_disj with hcl | hlive
      · exact take_general_open_ticked_closed mem laws base net bytes sy (dgCeBit dg) effective
          now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step hle hquiet_now1 htw harr hcl
      · exact take_general_open_ticked mem laws base net bytes sy (dgCeBit dg) effective
          now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step hle hquiet_now1 htw harr hlive
    let afterT : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_take
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := rows_final
      reports_owed := final.reports.pending || s1b.reports_owed }
    have hobs : TcpObsEq mem afterT s' := by
      refine ⟨?_, ?_, ?_⟩
      · show ({ afterT with rows := () } : Tcp M Bf Rn Unit Ow) = { s' with rows := () }
        dsimp only [afterT, s', s1b, s1]
        rw [hrep_eq, hadvice]
      · exact hcount_t.trans (hcnt_f.trans ecount0).symm
      · intro j
        by_cases hj : j = at_
        · subst hj; rw [hrow_t, hat_f]
        · rw [hother_t j hj, hother_f j hj, hup.other j hj]
    obtain ⟨cs', hR', hRows', hNb', hDue', hCarry'⟩ := hStep'
    obtain ⟨relAfter, rowsAfter, nbAfter, dueAfter⟩ :=
      tcpTopRel_of_obsEq_with_records hobs hRel' hR' hRows' hNb' hDue'
    refine ⟨at_, afterT, [.clockTick t] ++ es, htake, ?_, ?_, ?_, ?_⟩
    · simpa only [L, L0, List.append_assoc] using relAfter
    · intro ev0 hev0 at0 t0
      rcases List.mem_append.mp hev0 with hc | he
      · exact atC ev0 hc at0 t0
      · rw [← hnow1_t]; exact hAt' ev0 he at0 t0
    · intro hrec_ok
      have h1 := onC hrec_ok
      rw [hnow1_t] at hOT'
      simpa only [L, L0, List.append_assoc] using hOT' h1
    · refine ⟨cs', by simpa only [L, L0, List.append_assoc] using hR',
        by simpa only [L, L0, List.append_assoc] using rowsAfter,
        by simpa only [L, L0, List.append_assoc] using nbAfter,
        by simpa only [L, L0, List.append_assoc] using dueAfter,
        fun hrecBase => ?_⟩
      have hrec1b_of : RecordsInv laws s1b cs :=
        recordsInv_of_now_bump hrecBase ⟨n1, hcount1, hi1, hread1⟩ hle ecount0 hup.other hup.at_row
      exact recordsInv_of_rows (hCarry' hrec1b_of) hobs.2.1 hobs.2.2
  exact ArriveOblOver.mono (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 records) hrecObl

/-- **Carried due open-data arrival (`ArriveOblPlus`):**
handles BOTH `hasFin = false` and `hasFin = true`, BOTH `ce = false` and `ce = true`
(via `take_route` + `fold` for `ce = false` and direct `take_with_ce` for `ce = true`),
ticking the selected row with `peerFin_due_tick_plus`, routing closing ticks through
`arrive_open_tick_closed_plus`, and routing kept ticks through `openData_classified_step_records`
+ `take_general_open_after_kept_tick_{closed,row}`. -/
theorem openData_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (at_ : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (H : TcpTopInvPlus mem laws config key s l h)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hopen : IsOpenDataState row.state)
    (hfin : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (total : PrepareTotal mem laws config key)
    (tickRes : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      TickRecordSoundResidual laws cs at_ row (effNow s now))
    (noUnansweredEce : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      TickHeldDeferred row (effNow s now) → ¬ DeferredDeadlineDue row (effNow s now) →
      NoUnansweredOneSmssEce inc)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ∀ proto' dg' net' bytes' decoded' seg',
        Bl.Upward (.Transport proto dg) = .Upward (.Transport proto' dg') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
        fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
        arrive.seg_of decoded' (Slice.len bytes') = ok seg' →
        ((seg'.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto' dg')))))
    (quietGo : DataQuietGoPlusStep)
    (peerFinGo : PeerFinGoPlusStep)
    (goRecords : OpenGoRowRecords) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let b : Bl := .Upward (.Transport proto dg)
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ce : Bool := dgCeBit dg
  have hce : ce_of net dg = ok ce := ce_of_eq_dgCeBit haddr hnet
  have hunicast_fn : DestinationUnicast b := by
    intro p' d' s' t' n' hb' ha' hn'
    injection hb' with hu; injection hu with hp hd; subst hp; subst hd
    rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
    rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
    exact hunicast
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  obtain ⟨cs0, reads0, rowsPlus0, nb0, due0⟩ := H.witness
  have hrel0 := H.toRel
  have hrows0 := rowsPlus0.1
  have hrec0 := rowsPlus0.2
  have htickRes0 : TickRecordSoundResidual laws cs0 at_ row (effNow s now) :=
    tickRes cs0 reads0 rowsPlus0
  have hnoEce0 : ∀ inc, (cs0 (slotRecordId at_ row)).getLast? = some inc →
      TickHeldDeferred row (effNow s now) → ¬ DeferredDeadlineDue row (effNow s now) →
      NoUnansweredOneSmssEce inc :=
    noUnansweredEce cs0 reads0 rowsPlus0
  -- 1. Unify `ce = true` (direct) and `ce = false` (`take_route` + `fold`) into a single start state.
  let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
  obtain ⟨start, startNow, startRel, startReads, startRowsPlus, startNb, startDue,
      startFind, startSlot, sameOwedStart, effEq, startAt, startOnTime, publicRun⟩ :
      ∃ (start : Tcp M Bf Rn Rw Ow) (startNow : U64),
        TcpTopRel mem laws config key start (l ++ prelude) h ∧
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ prelude)) cs0 ∧
        RowsInvPlus mem laws config key start cs0 (l ++ prelude) ∧
        NotBeforeInv mem laws start cs0 (l ++ prelude) ∧
        DueInv mem laws start cs0 (l ++ prelude) ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some at_) ∧
        SlotSome mem start at_ row ∧
        (start.owed = s.owed ∧ start.owed_len = s.owed_len) ∧
        effNow start startNow = effNow s now ∧
        r.At t prelude ∧
        OnTime r l prelude t t ∧
        (∀ res final, Tcp.take_general mem start net bytes sy ce startNow = ok (res, final) →
          ∃ sf, (tcpTakes mem).arrive s now b = ok (.Done, sf) ∧ TcpObsEq mem sf final) := by
    cases hce_val : ce with
    | true =>
      have hce_true : ce_of net dg = ok true := by rw [← hce_val]; exact hce
      refine ⟨s, now,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using hrel0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using reads0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using rowsPlus0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using nb0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using due0,
        hfind, hslot, ⟨rfl, rfl⟩, rfl,
        by simp [prelude, hce_val, Rfc.At],
        by intro hrec; simp [prelude, hce_val, hrec],
        fun res final htake => ⟨final, ?_, TcpObsEq.refl mem final⟩⟩
      exact takes_arrive_of_take_with_ce mem s final now proto dg haddr hnet hbytes hsy hce_true
        (by simpa only [Tcp.take_with_ce, ↓reduceIte] using htake) hunicast
    | false =>
      have hce_false : ce_of net dg = ok false := by rw [← hce_val]; exact hce
      obtain ⟨base, baseObs, fold⟩ := TcpLayerTopDataTakeFast.take_route hrows0 nb0 hrel0.host_queue
        net bytes sy now decoded hdec
      let effective : U64 := if now > s.clock then now else s.clock
      obtain ⟨clockRel, clockAt, clockOnTime, clockReads, clockRows, clockNb, clockDue⟩ :=
        TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow])
          (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) hrel0 reads0 hrows0 nb0 due0
      have clockRel' := clockRel; rw [List.append_nil] at clockRel'
      have sameRows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
        split <;> rfl
      obtain ⟨baseRel, baseRowsPlus, baseNb, baseDue⟩ :=
        TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus baseObs clockRel' clockReads
          ⟨clockRows, recordsInv_of_rows_eq hrec0 sameRows⟩ clockNb clockDue
      have sameCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
        simpa only [sameRows] using baseObs.2.1
      have sameRow (j : Usize) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
        simpa only [sameRows] using baseObs.2.2 j
      have baseFind : Tcp.find_for mem base net decoded.fields.source_port
          decoded.fields.destination_port = ok (some at_) :=
        TcpLayerTopDataTake.find_for_congr mem s base net _ _ sameCount sameRow _ hfind
      have baseSlot : SlotSome mem base at_ row := by
        simpa only [SlotSome, sameCount, sameRow] using hslot
      have baseOwed : base.owed = s.owed ∧ base.owed_len = s.owed_len := by
        have h1 := congrArg (·.owed) baseObs.1
        have h2 := congrArg (·.owed_len) baseObs.1
        by_cases hgt : now > s.clock <;> simp only [hgt, ↓reduceIte] at h1 h2 <;> exact ⟨h1, h2⟩
      have baseEff : effNow base effective = effNow s now :=
        effNow_route_eq mem s base now effective false (by simp [baseObs, effective])
      refine ⟨base, effective,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseRel,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockReads,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseRowsPlus,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseNb,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseDue,
        baseFind, baseSlot, baseOwed, baseEff,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockAt,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockOnTime,
        fun res final htake => ?_⟩
      obtain ⟨sf, takeFolded, obsSf⟩ := fold res final htake
      exact ⟨sf, takes_arrive_of_take_with_ce mem s sf now proto dg haddr hnet hbytes hsy hce_false
        (by simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using takeFolded) hunicast,
        obsSf⟩
  -- 2. Tick slot `at_` on `(start, startNow)` via `peerFin_due_tick_plus`.
  have hwakeStart : row.timers.wake.val ≤ (effNow start startNow).val ∧
      row.timers.wake.val < seq.FAR.val := by rw [effEq]; exact hdue
  obtain ⟨closed, after1, cT0, events1, cs1, hstep, htick, frame, curSlot, isClosed, stateOf,
      keptPlus, keptReads, keptRowsPlus, keptNb, keptDue, _, _, atTick, onTick⟩ :=
    peerFin_due_tick_plus startNow startRel startReads startRowsPlus startNb startDue startSlot hopen
      hwakeStart (by rw [effEq]; exact htickRes0)
      (fun inc hlast hheld hnd => hnoEce0 inc hlast (by rwa [effEq] at hheld) (by rwa [effEq] at hnd))
      deferred
  let clockEvents1 : List (CallsEv Msg) := if startNow > start.clock then [.clockTick startNow.val] else []
  let fullEvents : List (CallsEv Msg) := prelude ++ (clockEvents1 ++ events1)
  have hnow1_t : (effNow start startNow).val = t := by
    rw [effEq]; exact TcpLayerTopTimersReset.effNow_eq_clock now hrel0.clock_inv
  have keptPlus' : TcpTopInvPlus mem laws config key after1 (l ++ fullEvents) h := by
    simpa only [fullEvents, List.append_assoc] using keptPlus
  have keptReads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ fullEvents)) cs1 := by
    simpa only [fullEvents, List.append_assoc] using keptReads
  have keptRowsPlus' : RowsInvPlus mem laws config key after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptRowsPlus
  have keptNb' : NotBeforeInv mem laws after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptNb
  have keptDue' : DueInv mem laws after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptDue
  have fullAt : r.At (effNow start startNow).val fullEvents := by
    intro ev0 hev0 at0 t0
    rcases List.mem_append.mp hev0 with hpre | htk
    · rw [hnow1_t]; exact startAt ev0 hpre at0 t0
    · exact atTick ev0 htk at0 t0
  have fullOnTime : OnTime r l fullEvents (effNow start startNow).val (effNow start startNow).val := by
    intro hrec_ok
    rw [hnow1_t]
    have h1 := startOnTime hrec_ok
    have h2 := onTick (by rw [← hnow1_t] at h1; exact h1)
    rw [hnow1_t] at h2
    simpa only [fullEvents, List.append_assoc] using h2
  have startObserved : ∃ proto' dg' src' dst' decoded',
      b = .Upward (.Transport proto' dg') ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') ∧
      network_of src' dst' = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') ∧
      syns_of dg' = ok sy ∧ syn_ignored decoded'.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded'.fields.source_port decoded'.fields.destination_port = ok (some at_) ∧
      SlotSome mem start at_ row ∧ ce_of net dg' = ok ce :=
    ⟨proto, dg, src, dst, decoded, rfl, haddr, hnet, hbytes, hdec, hsy, hign, startFind, startSlot, hce⟩
  have startTarget : TargetsRow mem start b at_ row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
      startFind, startSlot, hfin⟩
  cases closed with
  | true =>
    have sFind_fn : ∀ proto' dg' src' dst' decoded',
        b = .Upward (.Transport proto' dg') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
        network_of src' dst' = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
        Tcp.find_for mem s net decoded'.fields.source_port decoded'.fields.destination_port = ok (some at_) := by
      intro p' d' s' t' dec' hb' ha' hn' hd' hdec'
      injection hb' with hu; injection hu with hp hd; subst hp; subst hd
      rw [hdec] at hdec'; injection (ok_inj hdec') with hdd; subst hdd
      exact hfind
    exact arrive_open_tick_closed_plus hrel0 total offerRead hopen hunicast_fn sameOwedStart sFind_fn
      hslot startRel effEq startObserved startTarget publicRun hstep htick frame curSlot
      (isClosed.mp rfl) keptPlus' fullAt fullOnTime
      (fun defDue reached full proto' dg' net' bytes' decoded' seg' hb' hd' hdec' hseg' hnr' =>
        deferredControl defDue reached full proto' dg' net' bytes' decoded' seg' hb' hd' hdec' hseg' hnr')
  | false =>
    -- 3. Kept tick: derive `cT0.now = now1`, `cT0.ends = row.ends`, and `rowTick cT0 now1 = ok cT0`.
    have notClosed : cT0.state ≠ .Closed := fun hc => Bool.false_ne_true (isClosed.mpr hc)
    have curState : cT0.state = row.state := stateOf.resolve_right notClosed
    have hopen1 : IsOpenDataState cT0.state := by rw [curState]; exact hopen
    have h4tA : HasFourTuple row.state := open_data_has_four_tuple hopen
    have h4t1 : HasFourTuple cT0.state := open_data_has_four_tuple hopen1
    let now1 : U64 := effNow start startNow
    have hstepped : stepped start startNow = { start with clock := now1 } := by
      unfold stepped now1 effNow; split_ifs <;> rfl
    have hclk0 : Tcp.step_clock mem start startNow = ok (now1, { start with clock := now1 }) := by
      rw [hstep, hstepped]
    have htick0 : Tcp.tick_row_for_take mem { start with clock := now1 } at_ now1 = ok (false, after1) := by
      rw [← hstepped]; exact htick
    have hfind0 : Tcp.find_for mem { start with clock := now1 } net
        decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
      TcpLayerTopDataTake.find_for_congr mem start _ net _ _ rfl (fun _ => rfl) _ startFind
    have hclk1 : after1.clock = now1 := frame.clock.trans (by rw [hstepped])
    have slotC : SlotSome mem (stepped start startNow) at_ row := by rw [hstepped]; exact startSlot
    obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start startNow).rows at_
    obtain ⟨-, -, -, hrC⟩ := slotC
    rw [hrC] at hreadC; obtain rfl := ok_inj hreadC
    have hwfA := slotWf_of_rowsInv startRowsPlus.1 startSlot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
      _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4tA
    have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
        ≠ .SynReceived := (open_data_state_ne hopen).2.2.2.1
    have hwakeA := startNb.timers_wake_eq at_ row startSlot
    have hleA : row.now.val ≤ now1.val := by
      have h1 : row.now.val ≤ start.clock.val := startRel.clock_inv.row_now_le at_ row startSlot
      have h2 : now1.val = max startNow.val start.clock.val := effNow_val start startNow
      omega
    have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
        ≤ now1.val := by
      show (if now1 > row.now then now1 else row.now).val ≤ now1.val
      by_cases hgt : now1 > row.now
      · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hgt, ↓reduceIte]; exact hleA
    have htwA : row.incarnation.tw_at_far = false :=
      (startNb.time_wait_only at_ row startSlot (open_data_state_ne hopen).2.1).2
    have htw1 : cT0.incarnation.tw_at_far = false :=
      (keptNb'.time_wait_only at_ cT0 curSlot (open_data_state_ne hopen1).2.1).2
    obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
      TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        now1 hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
    have hbl_row : ∀ r' : conn.Conn Bf Rn, backToListen row.state r'.state = false :=
      fun r' => (TcpLayerTopCloseArriveDuePlus.IsCloseOrOpenState.of_open hopen).backToListen_false r'.state
    have ⟨hnow1, hends1, hrowTick1⟩ :
        cT0.now = now1 ∧ cT0.ends = row.ends ∧
        TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 now1 = ok cT0 := by
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
        unfold TickRun
        simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hwakeStart, ↓reduceIte]
        exact htc
      have htickC := tick_row_for_take_spec mem (stepped start startNow) at_ now1 row cT backC hmutC hrun
      rw [hbl_row cT] at htickC; simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start startNow).rows at_ row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows at_ = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) at_ = ok (some cT)
        rw [hrdC]; simp
      obtain ⟨-, -, -, hcur⟩ := curSlot
      rw [hrow1] at hcur; obtain rfl := Option.some.inj (ok_inj hcur)
      have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs startRel.clock_inv startRel.host_queue startRowsPlus.1 startNb startDue startSlot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs keptPlus'.toRel.clock_inv keptPlus'.toRel.host_queue keptRowsPlus'.1 keptNb' keptDue' curSlot) h4t1
      obtain ⟨hnow1', hset1, hka1⟩ := TcpLayerTopDataArriveDueKeep.tick_settles_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        cT now1 premA hopen hstepA hwakeA hwakeStart htc curState
      have hfixed := TcpLayerTopDataArriveDueKeep.tick_fixed_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cT now1 prem1 hopen1 hnow1' hset1 hka1
      exact ⟨hnow1', hendsT, TcpLayerTopDataCloseDueCompose.rowTick_of_tickRun_fixed
        _ _ _ _ cT now1 hnow1' htw1 hfixed⟩
    -- 4. Establish `arrive_row_with` and `arrive_open_general_with` totality on `cT0`.
    obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
    obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
    have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
    have hwf1 := slotWf_of_rowsInv keptRowsPlus'.1 curSlot
    have hsound1 := keptRowsPlus'.1.cold_mask_sound _ _ curSlot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc1, hlast1, hmatch1, _⟩ := (keptRowsPlus'.1.slot_wf at_ cT0 curSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t1
    have hst6 := open_data_state6 (st := cT0.state) hopen1
    have hco1 : TcpLayerTopDataGeneralEnvTrace.CrossingOffers cT0 inc1.agreed inc1.proto :=
      hmatch1.crossing_offers h4t1
    obtain ⟨rs1, env1⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot keptRowsPlus'.1 curSlot hst6 hmatch1
      (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers keptRowsPlus'.1 keptReads'
        curSlot hst6 hlast1 hmatch1 hco1)
    have hsyn_est1 := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows keptRowsPlus'.1 curSlot
    have hcT0_now_eq : ({ cT0 with now := now1 } : conn.Conn Bf Rn) = cT0 := by
      cases cT0; simp only [conn.Conn.now] at hnow1; subst hnow1; rfl
    obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
      decoded.fields.source_port decoded.fields.destination_port
    have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 cT0 after1.key decoded sg bytes net decoded.fields.source_port
      decoded.fields.destination_port ce now1 ends hrowTick1
      (open_data_open_with_state hopen1) hends
    obtain ⟨final, hopen_with, hrun⟩ :=
      arrive_open_with_open_data_reduce_and_total cT0 decoded sg bytes ends ce now1
        hopen1 (by rw [hcT0_now_eq]; exact hwf1) (by rw [hcT0_now_eq]; exact hsound1)
        (by rw [hcT0_now_eq]; exact env1) (by rw [hcT0_now_eq]; exact hsyn_est1)
        (by omega) (by omega)
    rw [hcT0_now_eq] at hopen_with
    have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce now1 =
          ok (.None, final) := by
      rw [hrow_arr]; exact hopen_with
    have hrun_cT0 : arrive.Conn.arrive_open_general_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cT0 sg bytes (runSack cT0 decoded sg (dgCeBit dg))
        (runSackLen cT0 decoded sg (dgCeBit dg))
        (if sackUsed cT0 decoded sg (dgCeBit dg) then dgCeBit dg else false) =
          ok (arrive.Reply.None, final) := by
      simpa only [CloseRun, hcT0_now_eq, ce] using hrun
    -- 5. Run unified classified open-data step on `(after1, cT0)`.
    obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem start net decoded.fields.source_port
      decoded.fields.destination_port at_ row startFind startSlot h4tA
    rw [← hends1] at hdp_eq hsp_eq hnet_m
    obtain ⟨rows_final, es, hcnt_f, hat_f, hother_f, hst_disj, hRel', hAt', hOT', hStep'⟩ :=
      openData_classified_step_records (hasFin := hasFin) now1 b keptPlus'.toRel keptReads'
        keptRowsPlus'.1 keptNb' keptDue' keptRowsPlus'.2 curSlot hopen1 hclk1 hnow1 rfl
        haddr hnet hbytes hdec hseg hsy hign hunicast hdp_eq hsp_eq hnet_m hfin hrun_cT0
        quietGo peerFinGo goRecords
    -- 6. Execute `Tcp.take_general` after kept tick, compose via `publicRun` + `compose_arriveOblPlus_after_events`.
    have ⟨rows_take, htake, hcount_t, hrow_t, hother_t⟩ :
        ∃ rows_take,
          Tcp.take_general mem start net bytes sy ce startNow = ok (.Row at_, { after1 with
            rows := rows_take
            reports_owed := final.reports.pending || after1.reports_owed }) ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_take =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count after1.rows ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_take at_ = ok (some final) ∧
          (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_take j =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows j) := by
      rcases hst_disj with hcl | hlive
      · exact take_general_open_after_kept_tick_closed mem laws start net bytes sy ce startNow now1
          hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr hcl
      · exact take_general_open_after_kept_tick_row mem laws start net bytes sy ce startNow now1
          hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr hlive
    let afterP : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_take
      reports_owed := final.reports.pending || after1.reports_owed }
    let s' : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := final.reports.pending || after1.reports_owed }
    have hobs' : TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount_t.trans hcnt_f.symm, fun j => ?_⟩
      by_cases hj : j = at_
      · subst hj; rw [hrow_t, hat_f]
      · rw [hother_t j hj, hother_f j hj]
    obtain ⟨sf, arrived, obsSf⟩ := publicRun _ afterP htake
    have obsTotal : TcpObsEq mem sf s' :=
      ⟨obsSf.1.trans hobs'.1, obsSf.2.1.trans hobs'.2.1, fun j => (obsSf.2.2 j).trans (hobs'.2.2 j)⟩
    have hplusS' : TcpTopInvPlus mem laws config key s' ((l ++ fullEvents) ++ es)
        (h ++ .below b :: answer .Done) :=
      TcpTopInvPlus.of_step hRel' hStep' keptRowsPlus'.2
    exact compose_arriveOblPlus_after_events now now1 b hnow1_t fullAt fullOnTime
      arrived obsTotal hplusS' hAt' hOT'

end QuietAndDueOpenData

/-! ## Section 5: Minimal residual bundle & drop-in `arrive_openData_plus` -/

section ResidualsAndEntry

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Strictly minimal residual bundle for discharging the `openData` matched-arrival leaf
directly into `ArriveOblPlus` (carrying `TcpTopInvPlus` / `RowsInvPlus` across both quiet
and due arrivals, both `FIN = false` and `FIN = true`, and both `CE = false` and `CE = true`). -/
structure OpenDataArriveResidual (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  total : PrepareTotal mem laws config key
  tickRes : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s i row → IsOpenDataState row.state →
    TickRecordSoundResidual laws cs i row (effNow s now)
  noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s i row → IsOpenDataState row.state →
    (cs (slotRecordId i row)).getLast? = some inc →
    TickHeldDeferred row (effNow s now) → ¬ DeferredDeadlineDue row (effNow s now) →
    NoUnansweredOneSmssEce inc
  deferred : TickDeferredPlusReceipt laws config key
  deferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn},
    TcpTopRel mem laws config key s l h →
    SlotSome mem s i row → IsOpenDataState row.state →
    ClosingDeferredDue row (effNow s now) →
    R2Hit row (effNow s now) →
    s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))
  dataQuietLeaf : DataQuietGoLeafResidual
  peerFinRes : PeerFinGoInputsResidual
  goRecords : OpenGoRowRecords

/-- **Drop-in `openData` matched-arrival leaf over `TcpTopInvPlus`:**
the open-data leaf of `TcpLayerTopRowsInvPlusArrive.recordsPreserved_arrive_of_leaves`. -/
theorem arrive_openData_plus
    (res : OpenDataArriveResidual mem laws config key)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (hslot : SlotSome mem s slot row)
    (hopen : IsOpenDataState row.state) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let hasFin : Bool := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have quietGo : DataQuietGoPlusStep := dataQuietGoPlusStep_of_leaf res.dataQuietLeaf
  have peerFinGo : PeerFinGoPlusStep :=
    TcpLayerTopCloseArriveDuePlus.peerFinGoPlusStep_of_inputsResidual res.peerFinRes
  by_cases hq : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
  · have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind, hslot, rfl⟩
    exact openData_quiet_arrive_plus now (.Upward (.Transport proto dg)) H target hopen hq
      quietGo peerFinGo res.goRecords
  · have hdue0 : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR :=
      Classical.not_not.mp hq
    have hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val := by
      rw [← TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow]
      exact ⟨hdue0.1, hdue0.2⟩
    exact openData_due_arrive_plus now proto dg src dst net bytes decoded sy slot row hasFin
      H haddr hnet hbytes hdec hunicast hsy hign hfind hslot hopen rfl hdue
      res.total
      (fun cs reads rowsP => res.tickRes now H.toRel reads rowsP hslot hopen)
      (fun cs reads rowsP inc hlast hheld hnd =>
        res.noUnansweredEce now H.toRel reads rowsP hslot hopen hlast hheld hnd)
      (fun _ => res.deferred)
      (fun defDue reached full =>
        res.deferredControl now (.Upward (.Transport proto dg)) H.toRel hslot hopen defDue reached full)
      quietGo peerFinGo res.goRecords

end ResidualsAndEntry

/-! ## Axiom checks -/

#print axioms classify_general_plus
#print axioms arrive_process_step_records_of_out
#print axioms rowRecovery_nonProcess_open
#print axioms rowReads_nonProcess_open
#print axioms rowRecords_nonProcess_open
#print axioms arrive_nonProcess_step_records
#print axioms arrive_reset_step_records
#print axioms openData_classified_step_records
#print axioms compose_arriveOblPlus_after_events
#print axioms listen_syn_accept_plus
#print axioms finish_open_after_closing_tick_plus
#print axioms arrive_open_tick_closed_plus
#print axioms openData_quiet_arrive_plus
#print axioms openData_due_arrive_plus
#print axioms arrive_openData_plus

end TcpLayerTopRowsInvPlusArriveOpenData
