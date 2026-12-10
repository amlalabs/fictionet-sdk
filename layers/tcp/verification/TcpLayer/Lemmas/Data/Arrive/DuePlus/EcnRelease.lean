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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.DuePlus.Helpers
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.IdleProbeFar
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
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopDataArriveDuePlus: open-data RowRecords across an ECN release -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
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
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueKeep
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

variable {cookieKey : Option TcpCookieKey}

section OpenDueTickPlus

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowRecords` across `TickEcnRelease` (with `first_handoff = .None`) on an open data row. -/
theorem rowRecords_open_ecn_release
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : SlotInv laws config key cookieKey cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (openRow : IsOpenDataState row.state)
    (hbr : TickEcnRelease row clk)
    (noHandoff : row.retrans.first_handoff = .None)
    (hsynSent : row.send.iss.val < row.send.max.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    [noCookie : NoCookieKey cookieKey] :
    let extended := TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired clk.val))
    RowRecords (runsLaw laws) row1 extended ∧ OrphanDeadlineStep row row1 inc extended := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hft : HasFourTuple row.state := open_four openRow
  have huna : row.send.una = row.send.max := by
    have := (hinv.slot_wf.connected hft)
    have h1 := this.una_le_next; have h2 := this.next_le_max
    have hno := hbr.no_outstanding
    exact UScalar.eq_of_val_eq (by omega)
  have hiss : row.send.iss.val ≤ row.send.una.val :=
    ((hinv.slot_wf.connected hft)).iss_le_una
  have heo : earliestOutstanding inc.agreed inc.proto = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none matched hft hiss huna
  obtain ⟨_, rowI, r2, a', at', _, _, hk, hrel, hack_s, _, _, hrow1⟩ :=
    tick_ecn_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr noHandoff hrun
  obtain ⟨mask, hmaskRun, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowI with
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
  have hr2eq : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI } :=
    ok_inj (hrel.symm.trans hmaskRun)
  have hlimRow : (row1.cold_mask.val &&& conn.COLD_LIMITED.val) =
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) := by
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of _ _ _ _ _ mask hmaskRun
    obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
    rw [hrow1, hr2eq]
    refine h.trans ?_
    rw [hrI]
  have hiwRow : (row1.cold_mask.val &&& conn.COLD_IW.val) =
      (row.cold_mask.val &&& conn.COLD_IW.val) := by
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of _ _ _ _ _ mask hmaskRun
    obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
    rw [hrow1, hr2eq]
    refine h.trans ?_
    rw [hrI]
  obtain ⟨_, _, _, _, _, hdaI, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
  have hdaR2 : TcpEffect.DelayedAck row r2 :=
    match hdaI.trans_same (row' := r2) (by rw [hr2eq]) (by rw [hr2eq]) with
    | .kept (ack_owed := a) (timer := t) => .kept a t
    | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
        (ack_owed := a) (timer := t) => .owedNow e f d a t
  set inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired clk.val))
  have hentries : entries inc'.log = entries inc.log ++ [.timerExpired clk.val] :=
    TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired clk.val)
  have hproto : inc'.proto = inc.proto :=
    TcpLayerTopTimersTickEcnRfc.proto_extendLast_timer inc clk.val
  have hagreed : inc'.agreed = inc.agreed := rfl
  refine ⟨?_, TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_quiet hentries hagreed rfl rfl
    (by rw [hrow1, hr2eq, hrI]) (by rw [hrow1, hr2eq, hrI]) (by rw [hrow1, hr2eq, hrI])
    (by rw [hrow1, hr2eq, hrI])⟩

  have hnow_le : row.now.val ≤ row1.now.val := by
    have hi : row.now.val ≤ clk.val := hinv.row_now_le
    rw [hrow1, hr2eq]; change row.now.val ≤ rowI.now.val
    rw [idleKept_now hk]; exact hi
  have hnotSs1 : row1.state ≠ .SynSent := by
    rw [hrow1, hr2eq]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact isOpenDataState_ne_synSent openRow
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact isOpenDataState_ne_synSent openRow
  have hres1 : row1.incarnation.resend = row.incarnation.resend := by
    rw [hrow1, hr2eq]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hearly1 : row1.early = row.early := by
    rw [hrow1, hr2eq]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hnotSr1 : row1.state ≠ .SynReceived := by
    rw [hrow1, hr2eq]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact isOpenDataState_ne_synReceived openRow
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact isOpenDataState_ne_synReceived openRow
  have mk_of : ∀ (stEq : rowI.state = row.state) (sendEq : rowI.send = row.send)
      (congEq : rowI.congestion = row.congestion) (scEq : rowI.send_cold = row.send_cold)
      (retEq : rowI.retrans = row.retrans) (karnEq : rowI.karn = row.karn)
      (rttEq : rowI.rtt = row.rtt) (lastEq : rowI.incarnation.last_send = row.incarnation.last_send)
      (kaEq : rowI.keep_alive_ms = row.keep_alive_ms) (prEq : rowI.probes_unanswered = row.probes_unanswered)
      (paEq : rowI.probe_answered = row.probe_answered) (agEq : rowI.agreed = row.agreed)
      (ecnEq : rowI.ecn = row.ecn) (chEq : rowI.challenge = row.challenge)
      (enEq : rowI.ends.network = row.ends.network) (skEq : rowI.sacked = row.sacked)
      (rfinEq : rowI.recv.fin = row.recv.fin),
      RowRecords (runsLaw laws) row1 inc' := by
    intro stEq sendEq congEq scEq retEq karnEq rttEq lastEq kaEq prEq paEq agEq ecnEq chEq
      enEq skEq rfinEq
    have hst1 : row1.state = row.state := by rw [hrow1, hr2eq]; exact stEq
    have hsend1 : row1.send = row.send := by rw [hrow1, hr2eq]; exact sendEq
    have hiss1 : row1.send.iss = row.send.iss := congrArg (·.iss) hsend1
    have huna1 : row1.send.una = row.send.una := congrArg (·.una) hsend1
    have hmax1 : row1.send.max = row.send.max := congrArg (·.max) hsend1
    have hcong1 : row1.congestion = row.congestion := by rw [hrow1, hr2eq]; exact congEq
    have hsc1 : row1.send_cold = row.send_cold := by rw [hrow1, hr2eq]; exact scEq
    have hret1 : row1.retrans = row.retrans := by rw [hrow1, hr2eq]; exact retEq
    have hkarn1 : row1.karn = row.karn := by rw [hrow1, hr2eq]; exact karnEq
    have hrtt1 : row1.rtt = row.rtt := by rw [hrow1, hr2eq]; exact rttEq
    have hlast1 : row1.incarnation.last_send = row.incarnation.last_send := by
      rw [hrow1, hr2eq]; exact lastEq
    have hag1 : row1.agreed = row.agreed := by rw [hrow1, hr2eq]; exact agEq
    have hdro : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
      (old.1.handoff_sync hft huna).2 noHandoff
    have hrec1 : RowRecovery row1 inc' :=
      TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [hsend1, huna]))
      { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle (Nat.le_of_eq (by rw [hsend1, huna]))
          (by rw [hret1]; exact noHandoff)
          (by change earliestOutstanding inc'.agreed inc'.proto = none
              rw [hagreed, hproto]; exact heo)
          (by rw [hagreed, hentries, deferredRtoOrigin_snoc_timer]; exact hdro)
        iw_count := by
          iw_same old.1.iw_count [hiwRow, hrow1, hr2eq, hrI]
            (TcpLayerTopRowRecovery.iwLogKept_append_silent hagreed hentries
              (TcpLayerTopRowIwFrames.silent_singleton (TcpLayerTopRowIwFrames.silent_timer _)))
        lt_credit := TcpLayerTopRowIwFrames.ltCredit_of_idle old.1.lt_credit old.1.dup_idle (fun _ => hft)
          huna (by rw [hsc1])
          (TcpLayerTopRowIwFrames.est_of_append_silent hagreed hentries
            (TcpLayerTopRowIwFrames.silent_singleton (TcpLayerTopRowIwFrames.silent_timer _)))
          (fun t e => t (hst1.trans e))
        newreno_sync := fun _ hsyn => by
          rw [hagreed, hentries, newRenoRecoveryEnd_snoc_timer]
          have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
          rw [heo']; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdro]
          rw [huna1, hmax1, congrArg (·.recover) hcong1, congrArg (·.recovery) hcong1]
          exact old.1.newreno_sync hft (by rw [← hiss1, ← hmax1]; exact hsyn)
        limited_sync := fun _ _ _ _ => by
          rw [hagreed, hentries, limitedSent_snoc_timer]; exact Nat.zero_le _
        rto_sync := fun _ hsyn rp hrp => by
          rw [hagreed, hentries, rtoRecoveryPoint_snoc_timer] at hrp
          have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
          rw [heo'] at hrp; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
          rw [huna1, hmax1, congrArg (·.recover) hcong1]
          exact old.1.rto_sync hft (by rw [← hiss1, ← hmax1]; exact hsyn) rp hrp
        handoff_sync := fun _ _ => by
          rw [congrArg (·.first_handoff) hret1, noHandoff]
          refine ⟨(fun h => by cases h), (fun _ => ?_)⟩
          rw [hagreed, hentries, deferredRtoOrigin_snoc_timer]
          exact (old.1.handoff_sync hft huna).2 noHandoff
        syn_resent_timeout := fun hss => absurd hss hnotSs1
        karn_unsampled := karnUnsampled_snoc old.1.karn_unsampled (fun _ => hft)
          (congrArg (·.stamps) hag1) hkarn1 huna1 hmax1 hagreed hentries
          (fun _ _ h => by cases h)
        rto_est_sync := fun _ => by
          rw [hagreed, hentries, rtoAfter_estimate_snoc_timer, hrtt1]
          exact old.1.rto_est_sync hft
        last_send_sync := lastSendLe_of_same old.1.last_send_sync (fun _ => hft) hlast1 (by
          unfold lastTextSendAt
          simp only [show proj (entries inc'.log) = inc.proto from hproto]
          rfl)
        deferred_origin := fun _ => DeferredOriginRowInv.of_none
          (by rw [congrArg (·.first_handoff) hret1]; exact noHandoff)
          (by rw [hrow1, hr2eq])
          (by
            rw [hagreed, hentries]
            exact syn_prefix_sync_snoc_timer inc.agreed _ clk.val (old.1.deferred_origin hft).syn_prefix_sync)
          ((old.1.deferred_origin hft).idle_probe_far.of_send (fun _ => hft) hsend1
            (by rw [hret1]) (by rw [hret1]))
        una_since_far := UnaSinceFar.of_disarmed (by rw [hrow1, hr2eq])
        fast_gate := TcpLayerTopRowRecovery.FastGate.of_idle_row old.1.fast_gate (fun _ => hft)
          (by rw [hst1]) (by rw [hsend1]) (by rw [hsend1]) (by rw [hcong1]) (by rw [hcong1])
          (by rw [hcong1]) (by rw [hag1]) hres1 (by rw [hsc1]) (by rw [hsc1]) (by rw [hsc1])
          (by rw [hsc1])
          (TcpLayerTopRowRecovery.not_fast_of_idle_row old.1 old.2.1.fast_una_le hft hsynSent
            (by rw [huna])) (fun h h0 => h (hlimRow.symm.trans h0))
        dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hagreed, hentries, TcpLayerTopRowRecovery.dupAcks_snoc_timer_zero])
        spec_round := TcpLayerTopRowRecovery.specRound_of_rto (t := clk.val) (es := []) hagreed hentries
          (fun _ impossible => nomatch impossible)
        resent_sync := old.1.resent_sync.timer_idle (fun _ => hft) hiss1 huna1 hmax1
          (congrArg (·.timer_resent_end) hsc1) (congrArg (·.recovery) hcong1)
          (Nat.le_of_eq (by rw [huna])) heo hagreed hentries (fun _ h => by cases h) }
    have hece1 : row1.ecn.ece_owed = row.ecn.ece_owed := by
      rw [hrow1, hr2eq]; exact congrArg (·.ece_owed) ecnEq
    have hka1 : row1.keep_alive_ms = row.keep_alive_ms := by rw [hrow1, hr2eq]; exact kaEq
    have hpr1 : row1.probes_unanswered = row.probes_unanswered := by rw [hrow1, hr2eq]; exact prEq
    have hpa1 : row1.probe_answered = row.probe_answered := by rw [hrow1, hr2eq]; exact paEq
    have hrfin1 : row1.recv.fin = row.recv.fin := by rw [hrow1, hr2eq]; exact rfinEq
    have hchal1 : row1.challenge = row.challenge := by rw [hrow1, hr2eq]; exact chEq
    have hreads1 : RowReads row1 inc' := by
      -- the release moves the delayed-ACK and retransmission timers, `ack_owed` and the ECN timer
      -- hold; the parts below with no equation here are listed as changed
      refine TcpLayerTopRowReads.RowReads.frame old.2.1
        ([.timersAck, .ackOwed, .timersRetransmit, .recvUnack, .recvNext, .recvEdge, .recvIrs,
          .recvColdUrgent, .recvColdFin, .recvColdInvalidAck, .opened, .reopenFromTw, .offerTs, .lastAckSent,
          .sendBuffer] ++ TcpLayerTopRowReads.unreadParts)
        (by parts_by [hnow_le, hst1, hsend1, hcong1, hsc1, hret1, hrtt1, hag1, hka1, hpr1, hpa1, hrfin1,
          hearly1])
        [.isn, .ecnHold, .reducedUntil, .persist] (by xparts_by [hece1, hret1, hchal1, hsc1, hres1])
        (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
        (fun o ho => by
          rcases List.mem_cons.mp ho with rfl | ho
          · exact TcpLayerTopRowReads.RObs.challenge_of_append hagreed _ hentries
          · exact TcpLayerTopRowReads.RObs.kept_of_proto hagreed hproto o ho)
        TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
      reads_rest
      case iss_guard =>
        -- the release clears the hold and puts the marker at the data end
        refine TcpLayerTopRowReads.issGuard_of_marker (by rw [hrow1, hr2eq]; rfl) ?_
          (fun _ _ hm _ => by have h' := congrArg UScalar.val hm; rw [hmax1, hiss1] at h'; omega)
        have hred : row1.ecn.reduced_until = TcpLayerTier1.eceDataEnd rowI.send := by
          rw [hrow1, hr2eq]; rfl
        have hsend1 : row1.send = rowI.send := by rw [hrow1, hr2eq]
        rw [hred, hsend1]
      case syn_sent =>
        exact fun hss => absurd hss hnotSs1
      case unsent_wnd =>
        exact (unsent_of_not (Or.inl hnotSr1)).1
      case awaited_syns =>
        exact awaitedSyns_of_not_synRecv hnotSr1
      case reopened_settled =>
        exact reopenedSettled_of_not_synRecv hnotSr1
      case fin_ack_owed =>
        by_cases hdue : r2.timers.ack.val ≤ clk.val ∧ r2.timers.ack.val < seq.FAR.val
        · rw [ite_eq_left hdue] at hack_s
          exact TcpLayerTopRowReads.finAckOwed_of_owed (by rw [hrow1, hack_s.1])
        · rw [ite_eq_right hdue] at hack_s
          match hdaR2 with
          | .kept (ack_owed := ha) (timer := ht) =>
            exact TcpLayerTopRowReads.finAckOwed_of_same old.2.1.fin_ack_owed hst1 hrfin1
              (by rw [hrow1, hack_s.2]; exact ht)
              (fun ho => by rw [hrow1, hack_s.1]; exact ha.trans ho)
          | .owedNow (ack_owed := ha) .. =>
            exact TcpLayerTopRowReads.finAckOwed_of_owed (by rw [hrow1, hack_s.1]; exact ha)
      case awaited_fresh =>
        exact awaitedFresh_of_not_synRecv hnotSr1
      case closing_no_text =>
        exact closingNoText_of_openData (hst1 ▸ openRow)
      case synack_ack =>
        exact synAckAck_of_step old.2.1.synack_ack hst1
          (fun h => by rw [hagreed, hproto] at h; exact h) hmax1 hiss1
          (fun ho => by
            split at hack_s
            · rw [hrow1, hack_s.1]
            · rw [hrow1, hack_s.1]; exact hdaR2.owed_mono ho) huna1
          (congrArg (·.first_syn_ack) hsc1)
          (fun received => absurd (hst1.trans received) hnotSr1)
      case seat_reads =>
        exact seatReads_of_state ⟨hnotSs1, hnotSr1⟩
      case isn_due_passive =>
        exact isnDuePassive_of_state hnotSr1
      case syn_recv_unheld =>
        exact synRecvUnheld_of_state hnotSr1
      case syn_timers_quiet =>
        exact synTimersQuiet_of_state ⟨hnotSs1, hnotSr1⟩
      case syn_recv_fresh =>
        exact synRecvFresh_of_not_synRecv hnotSr1
      case rto_armed =>
        exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [huna1, hmax1]; exact huna)
      -- SND.UNA = SND.MAX: fast recovery would have SND.UNA <= recover (`fast_una_le`) and
      -- recover + 1 <= SND.MAX (`newreno_sync`), so the row is not in fast recovery
      refine TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast ?_
      intro fast
      rw [hcong1] at fast
      have hle := old.2.1.fast_una_le hft fast
      have hnr := old.1.newreno_sync hft hsynSent
      cases he : newRenoRecoveryEnd inc.agreed (entries inc.log) with
      | none => have := hnr.2 he; omega
      | some e =>
        have hu := congrArg UScalar.val huna
        rcases (hnr.1 e he).2.2 with h | ⟨_, _, hnf⟩
        · omega
        · exact hnf fast
    have hpath1 : RowPathCong row1 inc' :=
      old.2.2.1.of_append (RowPathCong.same_state hst1)
        (by rw [hrow1, hr2eq]; exact enEq) (congrArg (·.path_mss) hsc1)
        (congrArg (·.mss) hcong1) (congrArg (·.stamps) hag1) hentries
        (fun e he _ _ => by
          simp only [List.mem_singleton] at he; subst he
          exact ⟨(by intro h; cases h), (by intro h; cases h)⟩)
    have hsack1 : RowSackCong (runsLaw laws) row1 inc' :=
      rowSackCong_of_una_eq_max (first := TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [hsend1]; have := congrArg UScalar.val huna; omega)) hinv.slot_wf.sack_board huna
        (by rw [hrow1, hr2eq, skEq])
        (fun _ => by
          rw [hagreed, hentries]
          exact TcpLayerTopRowSack.sackedBlocks_timeout _ _ _)
    exact ⟨hrec1, hreads1, hpath1, hsack1⟩
  rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
  · exact mk_of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
      exact mk_of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end OpenDueTickPlus

end TcpLayerTopDataArriveDuePlus
