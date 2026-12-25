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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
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
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeSynRecvDuePlus: RowRecords across an unsent TickEcnRelease -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `RowRecords` across an ECN timer-hold release (`TickEcnRelease` with
`first_handoff = .None`) on an unsent `SYN-RECEIVED` row (`send.max = send.iss`). -/
theorem rowRecords_synRecv_ecn_release
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords deviceMtu (runsLaw laws) row inc)
    (hsr : row.state = .SynReceived)
    (hmaxIss : row.send.max = row.send.iss)
    (hbr : TickEcnRelease row clk)
    (hnoHf : row.retrans.first_handoff = .None)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1) :
    RowRecords deviceMtu (runsLaw laws) row1
      (TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired clk.val))) ∧
      row1.state = .SynReceived := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired clk.val))
  have hag : inc'.agreed = inc.agreed := rfl
  have hent : entries inc'.log = entries inc.log ++ [.timerExpired clk.val] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.timerExpired clk.val)])) =
      entries (inc.carried ++ inc.own) ++ [.timerExpired clk.val]
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]; rfl
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hent]
    unfold proj
    rw [List.filterMap_append]
    simp [Entry.event?]
  obtain ⟨hft, rowI, r2, a', at', pt', wt', hk, hrcm, hack_s, _, _, hrow1⟩ :=
    TcpLayerTopTimersTickEcnShape.tick_ecn_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hnoHf hrun
  obtain ⟨mask, hrcm_spec, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowI with
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
  have hr2 : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI } :=
    ok_inj (hrcm.symm.trans hrcm_spec)
  have hlimRow : (row1.cold_mask.val &&& conn.COLD_LIMITED.val) =
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) := by
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of _ _ _ _ _ mask hrcm_spec
    obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
    rw [hrow1, hr2]
    refine h.trans ?_
    rw [hrI]
  have hle_now : row.now.val ≤ clk.val := hinv.row_now_le
  have hunaEqIss : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have hunaMax : row.send.una = row.send.max := hunaEqIss.trans hmaxIss.symm
  have hest_false : established inc.agreed inc.proto = false :=
    synRecv_established_false matched hsr
  have hstate : row1.state = row.state := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).state
  have hstSr : row1.state = .SynReceived := hstate.trans hsr
  have hsend : row1.send = row.send := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).send
  have hretrans : row1.retrans = row.retrans := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).retrans
  have hcong : row1.congestion = row.congestion := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).congestion
  have hrtt : row1.rtt = row.rtt := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).rtt
  have hkarn : row1.karn = row.karn := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hsendCold : row1.send_cold = row.send_cold := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hagRow : row1.agreed = row.agreed := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hends : row1.ends = row.ends := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).ends
  have hka_ms : row1.keep_alive_ms = row.keep_alive_ms := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hprobes : row1.probes_unanswered = row.probes_unanswered := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hece : row1.ecn.ece_owed = row.ecn.ece_owed := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hchal : row1.challenge = row.challenge := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hres1 : row1.incarnation.resend = row.incarnation.resend := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hpans : row1.probe_answered = row.probe_answered := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hls : row1.incarnation.last_send = row.incarnation.last_send := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hsacked : row1.sacked = row.sacked := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hrecv : row1.recv = row.recv := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hreopen : row1.reopen = row.reopen := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hlas : row1.last_ack_sent = row.last_ack_sent := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hearly : row1.early = row.early := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hset : row1.settings = row.settings := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hnow1 : row1.now = clk := by
    rw [hrow1, hr2]; change rowI.now = clk; exact idleKept_now hk
  have hnow_le : row.now.val ≤ row1.now.val := by rw [hnow1]; exact hle_now
  have hfinAck1 : TcpLayerTopRowReads.FinAckOwed row1 := by
    by_cases hdue_ack : r2.timers.ack.val ≤ clk.val ∧ r2.timers.ack.val < seq.FAR.val
    · rw [ite_eq_left hdue_ack] at hack_s
      exact TcpLayerTopRowReads.finAckOwed_of_owed (by rw [hrow1, hack_s.1])
    · rw [ite_eq_right hdue_ack] at hack_s
      obtain ⟨hrI_owed, hrI_ack⟩ : rowI.ack_owed = row.ack_owed ∧ rowI.timers.ack = row.timers.ack :=
        (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).delayed_ack.kept_of (fun h => by
          rcases h.1 with hs | hs | hs <;> (change row.state = _ at hs; rw [hsr] at hs; cases hs))
      have hr2_ack : r2.timers.ack = row.timers.ack := by rw [hr2]; exact hrI_ack
      have hr2_owed : r2.ack_owed = row.ack_owed := by rw [hr2]; exact hrI_owed
      exact TcpLayerTopRowReads.finAckOwed_of_same old.2.1.fin_ack_owed hstate
        (congrArg (·.fin) hrecv) (by rw [hrow1, hack_s.2, hr2_ack])
        (fun ho => by rw [hrow1, hack_s.1, hr2_owed]; exact ho)
  have hRec1 : RowRecovery row1 inc' :=
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [hsend, hunaMax]))
    { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle (Nat.le_of_eq (by rw [hsend, hunaMax]))
        ((congrArg (·.first_handoff) hretrans).trans hnoHf)
        (by
          change earliestOutstanding inc'.agreed inc'.proto = none
          rw [hag, hproto]
          obtain ⟨hnil, _⟩ := matched.unsent_syn_no_syns hft (congrArg UScalar.val hmaxIss)
          simp [earliestOutstanding,
            TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _ hnil])
        (by rw [hag, hent, deferredRtoOrigin_snoc_timer]
            exact (old.1.handoff_sync hft hunaMax).2 hnoHf)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (by
        rw [hag, hproto]; exact hest_false)
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (by
        rw [hag, hproto]; exact hest_false)
      newreno_sync := fun _ hlt => by
        rw [hsend, hmaxIss] at hlt; exact (Nat.lt_irrefl _ hlt).elim
      limited_sync := fun _ hest => by
        rw [hag, hproto, hest_false] at hest; cases hest
      rto_sync := fun _ hlt => by
        rw [hsend, hmaxIss] at hlt; exact (Nat.lt_irrefl _ hlt).elim
      handoff_sync := fun _ _ => by
        have hhf1 : row1.retrans.first_handoff = .None :=
          (congrArg (·.first_handoff) hretrans).trans hnoHf
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.1.handoff_sync hft hunaMax).2 hnoHf
        have hdef1 : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
          rw [hag, hent, deferredRtoOrigin_snoc_timer, hdef0]
        rw [hhf1]
        exact And.intro (fun h => nomatch h) (fun _ => hdef1)
      syn_resent_timeout := fun hss => by rw [hstSr] at hss; cases hss
      karn_unsampled := TcpLayerTopRowRecovery.karnUnsampled_snoc old.1.karn_unsampled
        (fun _ => hft) (congrArg (·.stamps) hagRow) hkarn (congrArg (·.una) hsend)
        (congrArg (·.max) hsend) hag hent (fun _ _ h => by cases h)
      rto_est_sync := TcpLayerTopRowRecovery.rtoEst_of_same old.1.rto_est_sync
        (fun _ => hft) hrtt
        (by rw [hag, hent, TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc _ _ _ _
              (fun _ _ h => by cases h) (fun _ h => by cases h)])
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_same old.1.last_send_sync
        (fun _ => hft) hls
        (by
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          change ((txs inc'.proto).filter (fun t => !t.seg.data.isEmpty)).getLast?.map (·.t) = _
          rw [hproto]; rfl)
      deferred_origin := fun _ => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_none
        ((congrArg (·.first_handoff) hretrans).trans hnoHf) (by rw [hrow1, hr2])
        (by
          rw [hag, hent]
          exact TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed _ clk.val
            (old.1.deferred_origin hft).syn_prefix_sync)
        ((old.1.deferred_origin hft).idle_probe_far.of_send (fun _ => hft) hsend
          (by rw [hretrans]) (by rw [hretrans]))
      timer_start := .of_idle (Nat.le_of_eq (by rw [hsend, hunaMax]))
        ((congrArg (·.first_handoff) hretrans).trans hnoHf)
      hold_start := old.1.hold_start.release hag hent (by simp)
        (fun f => ⟨hft, fun t => f.2 (hstate.trans t)⟩) (by rw [hrow1, hr2]; rfl)
        fun put => nomatch ((congrArg (·.first_handoff) hretrans).trans hnoHf).symm.trans put
      una_since_far := TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed (by rw [hrow1, hr2])
      fast_gate := old.1.fast_gate.of_same (fun _ => hft) (by rw [hstate]) (by rw [hsend])
        (by rw [hsend]) (by rw [hcong]) (by rw [hcong]) (by rw [hcong]) (by rw [hagRow]) hres1
        (by rw [hsendCold]) (by rw [hsendCold]) (by rw [hsendCold]) (by rw [hsendCold])
        (fun _ _ hest => by rw [hag, hproto, hest_false] at hest; cases hest)
        (fun h h0 => h (hlimRow.symm.trans h0))
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hag, hent, TcpLayerTopRowRecovery.dupAcks_snoc_timer_zero])
      spec_round := TcpLayerTopRowRecovery.specRound_of_rto (t := clk.val) (es := []) hag hent
        (fun _ impossible => nomatch impossible)
      resent_sync := old.1.resent_sync.timer_idle (fun _ => hft) (congrArg (·.iss) hsend)
        (congrArg (·.una) hsend) (congrArg (·.max) hsend) (by rw [hsendCold]) (by rw [hcong])
        (Nat.le_of_eq (by rw [hunaMax]))
        (by
          have hpre := TcpLayerTopTimersTickReturnRun.runPre_of_slotInv hinv hft
          rw [show proj (entries inc.log) = inc.proto from rfl,
            TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched hft (hpre.iss hft) hpre.una
              hpre.diff, ite_eq_right (by rw [hunaMax]; exact Nat.lt_irrefl _)])
        hag hent (fun _ h => by cases h) }
  have hReads1 : RowReads deviceMtu row1 inc' := by
    refine TcpLayerTopRowReads.RowReads.frame old.2.1 ([.timersAck, .timersRetransmit, .ackOwed, .opened, .sendBuffer, .recvColdUrgent, .recvColdFin, .recvColdInvalidAck, .offerTs] ++ TcpLayerTopRowReads.unreadParts)
      (by parts_by [hstate, hsend, hretrans, hcong, hrtt, hsendCold, hagRow, hka_ms, hprobes, hpans, hrecv, hreopen, hlas, hearly])
      ([.isn, .ecnHold, .reducedUntil, .persist])
      (by xparts_by [hretrans, hchal, hsendCold, hece, hres1])
      ([.owed, .bytes, .syns, .ts, .ecnMark, .challenge, .probes, .ourSyn, .peerIrs, .crossingAck, .awaitedLog, .ect, .synHead, .lost])
      (fun o ho => by
        cases o
        case challenge => exact TcpLayerTopRowReads.RObs.challenge_of_append hag _ hent
        case reduction => exact absurd ho (by decide)
        all_goals exact TcpLayerTopRowReads.RObs.kept_of_proto hag hproto _ (by decide))
      [.SynReceived]
      (TcpLayerTopRowReads.state_mem_single hstSr) ?_
    reads_rest
    case fin_ack_owed =>
      exact hfinAck1
    case awaited_fresh =>
      have hold := old.2.1.awaited_fresh
      exact TcpLayerTopRowReads.awaitedFresh_of_same hold hstate
          (congrArg (·.crossing) hsendCold) (congrArg (·.stamps) hagRow)
          (by
            unfold TcpLayerUser.connSynTimestampOffer
            rw [hsendCold, show row1.offer_timestamps = row.offer_timestamps from
              congrArg (·.offer_timestamps) hset])
          hlas (congrArg (·.next) hrecv) (congrArg (·.irs) hrecv)
          (congrArg (·.ts_bytes) hsendCold) (congrArg (·.ts_bytes_at) hsendCold)
          hnow_le (by rw [hproto]) (fun _ => by rw [hproto])
          (by rw [hag, hproto]) (by rw [hproto])
    case synack_ack =>
      exact TcpLayerTopRowReads.synAckAck_of_max (by rw [hsend]; exact hmaxIss)
    case seat_reads =>
      -- An unseated row holds no ECN hold (`SeatReads`), so the release does not reach one.
      have seat := old.2.1.seat_reads
      intro st unseated due
      have hisn1 : row1.isn = row.isn := by
        rw [hrow1, hr2]
        rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
        · rfl
        · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
      rw [hstate] at st
      rw [hsend] at unseated
      rw [hisn1] at due
      have clear := (seat st unseated due).2.2.1
      rw [hbr.timer_held] at clear
      cases clear
    case fast_recover_lt_ru =>
      -- SYN-RECEIVED has no fast recovery (`SynRecvFresh`), and the release keeps the congestion state
      exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
        (by rw [hcong]; exact (old.2.1.syn_recv_fresh hsr).not_fast)
    case iss_guard =>
      -- SYN-RECEIVED at SND.UNA = ISS holds no ECN hold (`IssGuard`): the release does not reach it.
      have clear := (old.2.1.iss_guard (Or.inr (Or.inl hsr)) hunaEqIss).1
      rw [hbr.timer_held] at clear
      cases clear
    case isn_due_passive =>
      have hisn1 : row1.isn = row.isn := by
        rw [hrow1, hr2]
        rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
        · rfl
        · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
      have hop1 : row1.opened = row.opened := by
        rw [hrow1, hr2]
        rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
        · rfl
        · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
      exact TcpLayerTopRowReads.isnDuePassive_of_same old.2.1.isn_due_passive hstate
        (by rw [hsend]) (by rw [hsend]) hisn1 hop1 (by rw [hreopen])
    case syn_recv_unheld =>
      -- a SYN-RECEIVED row holds nothing: no release reaches it
      have c := old.2.1.syn_recv_unheld hsr
      rw [hbr.timer_held] at c
      cases c
    case syn_timers_quiet =>
      -- as above: no release reaches a SYN-RECEIVED row
      have c := old.2.1.syn_recv_unheld hsr
      rw [hbr.timer_held] at c
      cases c
    case syn_recv_fresh =>
      have hold := old.2.1.syn_recv_fresh
      have hisn1 : row1.isn = row.isn := by
        rw [hrow1, hr2]
        rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
        · rfl
        · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
      exact TcpLayerTopRowReads.synRecvFresh_of_kept hold hstate hcong hagRow
          (congrArg (·.prev_loss_end) hsendCold)
          (by
            rw [hrow1, hr2]
            rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
            · rfl
            · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl)
          (by rw [hsend]) (by rw [hsend]) hisn1
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_idle
          (by rw [hsend]; exact Nat.le_of_not_lt hbr.no_outstanding)
  have hPath1 : RowPathCong deviceMtu row1 inc' :=
    old.2.2.1.of_same (RowPathCong.same_state hstate) (congrArg (·.network) hends)
      (congrArg (·.path_mss) hsendCold) (congrArg (·.mss) hcong) (congrArg (·.stamps) hagRow)
      (sm := congrArg (·.send_mss) hagRow) (ss := fun h => by rwa [hstate] at h)
      (fun _ => by rw [hproto])
  have hsacked_empty : row1.sacked.len.val = 0 := by
    rw [hsacked]
    have hruns := hinv.slot_wf.sack_board
    have hsro := TcpLayerSackInv.board_to_sliceRunsOk hruns.len_le hruns.apart hruns.within
    by_cases hpos : 0 < row.sacked.len.val
    · obtain ⟨hlo, hlt, hhi⟩ := hsro.bounds 0 hpos
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hlo) (Nat.lt_of_lt_of_le hlt hhi))
        (by rw [hunaMax]; exact Nat.lt_irrefl _)
    · omega
  have hSack1 : RowSackCong (runsLaw laws) row1 inc' :=
    RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [hsend]; have := congrArg UScalar.val hunaMax; omega)) hsacked_empty
      (fun _ => by
        rw [hag, hent]
        exact TcpLayerTopRowSack.sackedBlocks_timeout _ _ _)
      (fun _ => by
        have c := old.2.1.syn_recv_unheld hsr
        rw [hbr.timer_held] at c
        cases c)
  exact ⟨⟨hRec1, hReads1, hPath1, hSack1⟩, hstSr⟩

#print axioms rowRecords_synRecv_ecn_release

end TcpLayerTopHandshakeSynRecvDuePlus
