import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Sack.First.Emit
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Sent
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.UnsentResetRel
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.RowUnsent.Cond.SentCorePreservedUnsentAfterSent
import TcpLayer.Lemmas.Timers.Send.Endpoint.EndpointTraceUntimedAndNoPendingSnocSent
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Step.Timers.RowUnsent.Cond.ChangedDueUnsentOfEmit
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Lemmas.PathRetry.EmitRow
import TcpLayer.Lemmas.Emit.Send.WireLen
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Flags
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.SmallLimit
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Lowered
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.Run

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows rowsInv_after)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue notBefore_after due_after)
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv RowsInvPlus TcpTopInvPlus
  ArriveOblPlus)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersSendEndpoint (endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitSentTag emitCallsEvs
  prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil emit_ports_from_pair
  rowMatchesInc_after_emit)
open TcpLayerTopTimersRowEmitResidual (rowEmitStep_of_minimal)
open TcpLayerTopTimersRowUnsentCond (rowMatchesInc_unsent_of_emit
  changedRows_unsent_of_emit changedNotBefore_unsent_of_emit changedDue_unsent_of_emit
  recordsInv_after_unsent)
open TcpLayerTopRowsInvPlusPrepare (TimerProgressPlus TimerRowUnsentPlus RowEmitPlusResidual RowEmitPlusStepResidual
  TickDeferredReceiptPlus SelectedTickReceiptPlus IdleRestartReceiptPlus
  DueOfferReceiptPlus unblocked_step_plus prepare_owed_reset_step_plus
  prepare_records_of_offers_at_prior_plus offer_row_records_at_prior_plus
  dueOfferPlus_of_plus_inputs timerResetColdFallback_plus timer_row_emit_plus
  timerRowDeferred_plus prepare_none_continuations_plus sent_preserves_path_and_cmss
  progress_step_of_prepare_step_plus idleRestartReceiptPlus
  heldFuturePlus offerRowPlusInputs_of_residual)
open TcpLayerTopHandshakeArriveBase (netSwap netOf decodeErrorOf)
open TcpLayerTopAssembly
open TcpLayerTopPhases
open TcpLayerTopCloseArriveDuePlus (TickDeferredPlusReceipt)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false


/-! # The plain step of `Layer.unsent` on a chosen row

`Layer.unsent` on `Prepared.Row at_` with a refusal `f` taken as a lost
segment (`unsent_chosen`): the row is written back as `Conn::sent` and the
refusal after it leave it, the turn moves on and nothing stays chosen. The
segment is logged as sent, lost on the way (`unsentSeg`).

`plain_unsent_core` gives every invariant of the state after the step but the
calls kept (`PlainOut`), for any row table that reads as the prepare's but at
the chosen slot and any next turn below the row count, against a reading `cs`
of the log before it. The calls kept and `OnTime` depend on the refusal and
are assembled in `PlainStep`. -/

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The invariants after the plain step, but the calls kept. -/
structure PlainOut (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg)) (L : List (CallsEv Msg))
    (ev : CallsEv Msg) (t : Nat) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc inc2 : Inc Msg) (tx : Tx) : Prop where
  reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
    (toHostLog (L ++ [ev])) cs' (tcpCookieTags cookieKey)
  rows : RowsInv mem laws config key cookieKey s'' cs' (L ++ [ev])
  records : RecordsInv laws s'' cs'
  notBefore : NotBeforeInv mem laws s'' cs' (L ++ [ev])
  due : DueInv mem laws s'' cs' (L ++ [ev])
  clock : ClockInv mem laws config.receive_bytes key cookieKey s'' (L ++ [ev])
  queue : HostQueueInv mem laws s'' (L ++ [ev])
  step : SlotStep mem laws s' s'' cs cs' L [ev] t at_ row row' init inc inc2
  matched : RowMatchesInc (bufLaw laws) (runsLaw laws) (L ++ [ev]) (slotRecordId at_ row) row' inc2
  owns : ActiveRowOwns mem laws s'' (L ++ [ev]) (slotRecordId at_ row) inc2
  proto : inc2.proto = inc.proto ++ [.sent tx]
  core : SentCorePreserved row row'
  live : row.state ≠ .Closed
  live' : row'.state ≠ .Closed
  pathMss : row'.send_cold.path_mss = row.send_cold.path_mss
  congMss : row'.congestion.mss = row.congestion.mss

/-- The plain step of `Layer.unsent` on a chosen row, but the calls kept, from
the facts a prepare that chose the row gives (`RowOriginSpec`). -/
theorem plain_unsent_core_of
    {s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (origin : TcpLayerTopTimersRowEmit.RowOriginSpec mem key s' now hd at_)
    (hprep : ∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
      (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s'))
    (twLive : ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.DeferredTwLive s'.clock c)
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey s' (l ++ es) h)
    (f : Nr) (row : conn.Conn Bf Rn) (hslot : SlotSome mem s' at_ row)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (backCount : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (backRow : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (turn' : Usize)
    (turnBound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n →
      0 < n.val → turn'.val < n.val)
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRowsP : RowsInvPlus mem laws config key cookieKey s' cs (l ++ es))
    (hNB : NotBeforeInv mem laws s' cs (l ++ es)) (hDue : DueInv mem laws s' cs (l ++ es))
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc]) :
    ∃ (after : conn.Conn Bf Rn) (tx : Tx) (more : SendMore),
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok after ∧
      tx.t = s'.clock.val ∧
      List.Forall₂ tcpReading.down (downs ([.down (.request hd.requested), .unsent f] : List LayerEv))
        ([CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpRefusalOf f)].flatMap
          (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).down) ∧
      PlainOut mem laws config key cookieKey s'
        { s' with
          rows := back (some (TcpLayerTopTimersBurst.unsentAfterSent
            (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after)),
          turn := turn', prepared := .Nothing }
        cs (TcpLayerTopTimersTickReads.csAppend cs (slotRecordId at_ row) init inc
          [.entry (.sent tx more)])
        (l ++ es) (CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpRefusalOf f))
        s'.clock.val at_ row
        (TcpLayerTopTimersBurst.unsentAfterSent (TcpLayerTopTimersBurst.planOccupies s'.built.plan)
          after)
        init inc (Inc.appendOwn inc [.entry (.sent tx more)]) tx := by
  let res : RowEmitPlusResidual mem laws config key cookieKey := rowEmitPlusResidual_of_minimal
  have rel' := H'.toRel
  obtain ⟨row0, hslot0, ready0, hfinOk0, hspan0, _, heff_eq, hrow_now0,
    tos, _, hsend, htos_div, _⟩ :=
    id origin
  let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0 : out0.length = hd.len.val := by
    show out0.val.length = hd.len.val
    simp [out0]
  obtain ⟨s_emit, out', row1, after, _, hout'_len, hslot1, hslot_emit, hcnt_emit, hother_emit,
    hwr, hsent, hcore_after, hs_emit_clk, _, _, _, _, _, _, hs_emit_ro, hs_emit_ao, _, _, _⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_exec_spec_of now hd at_ out0 origin selected rel' hout0
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr1_at⟩ := hslot1
  have ⟨cnt, hcnt, hat_lt, hr_at⟩ := hslot
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  have hrow1_eq : row1 = row := Option.some.inj (ok_inj (hr1_at.symm.trans hr_at))
  subst row0
  subst row1
  let row' : conn.Conn Bf Rn :=
    TcpLayerTopTimersBurst.unsentAfterSent (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back (some row'), turn := turn', prepared := .Nothing }
  have hcnt_t_back : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some row')) =
      ok cnt := (backCount _).trans hcnt
  have hr''_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows at_ = ok (some row') := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row')) at_ = ok (some row')
    rw [backRow]; simp
  have hslot'' : SlotSome mem s'' at_ row' := ⟨cnt, hcnt_t_back, hat_lt, hr''_at⟩
  have hcnt_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows :=
    hcnt_t_back.trans hcnt.symm
  have hother_eq : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j := by
    intro j hj
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row')) j = _
    rw [backRow]; simp [hj]
  have hs''_turn : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok n →
      0 < n.val → s''.turn.val < n.val := by
    intro n hn hpos
    rw [hcnt_eq] at hn
    exact turnBound n hn hpos
  have hcore : SentCorePreserved row row' :=
    TcpLayerTopTimersRowUnsentCond.sentCorePreserved_unsentAfterSent hcore_after
  have hRows := hRowsP.1
  set nm := slotRecordId at_ row
  have hwf_ft := (hRows.slot_wf at_ row hslot).connected ready0.live
  obtain ⟨inc0, hlast0, hrm0, _⟩ := hwf_ft.matched
  have hlast_inc : (cs nm).getLast? = some inc := by rw [hcs_nm]; simp
  obtain rfl : inc = inc0 := Option.some.inj (hlast_inc.symm.trans hlast0)
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq ready0.live
  obtain ⟨seg, hencs, _, hseq, hack, hdlen, hsyn, hfin, _⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_wire_spec_of now hd at_ row inc.pair out0 out' origin rel' hslot
      hpair_eq hout'_len hwr
  have hstepP := res.step hR hRowsP hNB hDue hslot hslot_emit hcnt_emit hother_emit
    hs_emit_clk hs_emit_ro hs_emit_ao ready0 hfinOk0 hspan0 hrow_now0 hwr hsent hcore_after
    hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin ⟨h, rel'⟩ hprep selected
    twLive
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
      row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcPort, hdstPort, hrst_bit, _⟩ :=
    emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out0 out' seg inc.pair ready0 hspan0 hbuf hpair_eq hwr hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hstepP.no_rst_bit
  set t := s'.clock.val
  set more := rowSendMore row inc.pair
  let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := loc
      isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
  let ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair tx more (tcpRefusalOf f)
  set sfx : List (Ev Msg) := [.entry (.sent tx more)]
  set inc2 := Inc.appendOwn inc sfx
  set cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
  have hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ emitCallsEvs nm inc.pair t tx more emitAuxNil) nm after inc2 :=
    rowMatchesInc_after_emit hRows hslot hrm0 hcore_after hstepP.touched_holds
  obtain ⟨hCR_e, hCNB_e, hCDue_e⟩ := hstepP.post_slot hrm_emit
  have hrec_id_after : slotRecordId at_ after = nm := by
    simp only [nm, slotRecordId, hcore_after.generation_eq]
  have hft_after : HasFourTuple after.state := hcore_after.hasFourTuple_iff.mpr ready0.live
  have hgl_after : (cs' (slotRecordId at_ after)).getLast? = some inc2 := by
    rw [hrec_id_after]
    simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany, inc2]
    cases inc; rfl
  have hrm_emit' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2 := by
    simpa only [hrec_id_after] using hrm_emit
  have sendBounds : after.send.una.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val := by
    have unaNext := (hCR_e.slot_wf.connected hft_after).una_le_next
    have nextMax := (hCR_e.slot_wf.connected hft_after).next_le_max
    exact ⟨unaNext, nextMax⟩
  -- a refused segment that occupied sequence space left SND.NXT past ISS
  have cursorPast : TcpLayerTopTimersBurst.planOccupies s'.built.plan = true →
      after.state ≠ .TimeWait → after.send.next ≠ after.send.iss := by
    intro occupies _ atIss
    obtain ⟨end1, cur⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ _ _ _ _ hsent
    have hz : (0#u64 : U64).val = 0 := rfl
    have occupied : 0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
      unfold TcpLayerTopTimersBurst.planOccupies at occupies
      rcases Bool.or_eq_true_iff.mp occupies with text | flags
      · have positive : (0#u64 : U64).val < s'.built.plan.text.val := of_decide_eq_true text
        exact Or.inl (by omega)
      · exact Or.inr (bne_iff_ne.mp flags)
    have moved := cur.end_ne.mpr occupied
    have endVal := cur.end_val
    have nextVal := cur.next_val
    rw [ite_eq_right moved] at nextVal
    have issEq : after.incarnation.send.iss.val = row.incarnation.send.iss.val :=
      congrArg UScalar.val hcore_after.send_iss_eq
    have atIss' : after.incarnation.send.next.val = after.incarnation.send.iss.val :=
      congrArg UScalar.val atIss
    rcases ready0.plan_facts.seq_ge_una_or_ka with lower | ⟨_, noText, noFlags, _, _⟩
    · have differs : end1.val ≠ s'.built.plan.seq.val := fun same => moved (UScalar.eq_of_val_eq same)
      omega
    · rcases occupied with text | flags
      · rw [noText] at text
        omega
      · exact flags noFlags
  have hrm_unsent' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ [CallsEv.unsentSeg (slotRecordId at_ after) inc.pair tx more (tcpRefusalOf f)])
      (slotRecordId at_ after) row' inc2 :=
    rowMatchesInc_unsent_of_emit hrm_emit' sendBounds cursorPast
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) ((l ++ es) ++ [ev]) nm row' inc2 := by
    simpa only [hrec_id_after] using hrm_unsent'
  have hC_rows : ChangedRows mem laws config key cookieKey s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCR_e' : ChangedRows mem laws config key cookieKey s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCR_e
    have h := changedRows_unsent_of_emit (_old := row) hslot_emit hslot'' hft_after hgl_after
      hrm_emit' hrm_unsent' hCR_e'
    simpa only [hrec_id_after] using h
  have hC_nb : ChangedNotBefore mem laws s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCNB_e' : ChangedNotBefore mem laws s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCNB_e
    have h := changedNotBefore_unsent_of_emit (occ := TcpLayerTopTimersBurst.planOccupies s'.built.plan)
      (s'' := s'') (refusal := tcpRefusalOf f)
      (_old := row) hslot_emit hs_emit_clk.symm
      hft_after hgl_after hrm_emit' hCNB_e'
    simpa only [hrec_id_after] using h
  have hC_due : ChangedDue mem laws s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCR_e' : ChangedRows mem laws config key cookieKey s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCR_e
    have hCDue_e' : ChangedDue mem laws s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCDue_e
    have h := changedDue_unsent_of_emit (occ := TcpLayerTopTimersBurst.planOccupies s'.built.plan)
      (s'' := s'') (refusal := tcpRefusalOf f)
      (_old := row) hslot_emit hs_emit_clk.symm
      hft_after hgl_after hrm_emit' hCR_e' hCDue_e' cursorPast
    simpa only [hrec_id_after] using h
  have hci := rel'.clock_inv
  have hq := rel'.host_queue
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet_eq : net0 = rowNet row.ends.network := by
    rw [← hpair_eq] at hnet0
    cases hn : row.ends.network <;> simp [endsToPair, network, rowNet, hn] at hnet0 ⊢ <;>
      exact hnet0.symm
  subst net0
  have hent_time : ∀ y ∈ entries inc.log, y.time ≤ t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le hrm0.in_names inc hinc_mem
  obtain ⟨htr_sent, _⟩ := endpointTraceUntimed_and_noPending_snoc_sent
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened tx more htr0 hrm0.no_pending_obl hent_time
    (fun hr => by rw [hno_rst] at hr; cases hr) hrm0.not_ended hrm0.no_abort_call
    hstepP.valid_sent hstepP.sent_obl
    (fun hsyn hno => hstepP.syn_ack_ts hsyn (by
      change (ourSyns (proj (entries inc.log))).any (·.isInitialSyn) = false
      simpa using hno))
    (by
      have read := hR.1 nm hrm0.in_names
      rw [hcs_nm] at read
      exact TcpLayerTopTimersRowEmit.openedActively_of_initial_send hrm0 ready0.live read
        (show (init ++ [inc])[init.length]? = some inc by simp) hstepP.valid_sent)
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es)) cs nm inc)
      (hostHandedOff (toHostLog (l ++ es)) cs nm inc) := by
    refine ⟨rowNet row.ends.network, hnet0, fun ev0 hev0 => ?_, ?_⟩
    · have hown_eq : inc2.own = inc.own ++ sfx := by cases inc; rfl
      rw [hown_eq, List.mem_append] at hev0
      rcases hev0 with h1 | h2
      · exact hown0 ev0 h1
      · obtain rfl := List.mem_singleton.mp h2; trivial
    · rw [appendOwn_entries]
      exact htr_sent.cookie_eq (by cookie_flag)
  -- the refused segment's record is no hand-off: the readings of the record carry over
  -- (`incOk_extendOwn_no_receive`), as in `timer_row_emit`
  have hproto_ext : inc2.proto = inc.proto ++ [Event.sent tx] := by
    rw [appendOwn_proto]; rfl
  have ordinaryTags : ∀ x ∈ [emitSentTag inc.pair tx more], ∀ u,
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro x hx u
    obtain rfl := List.mem_singleton.mp hx
    intro h; cases h
  have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog [ev] →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    change HostEv.conn n x ∈ [HostEv.conn nm (emitSentTag inc.pair tx more)] at member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
    intro h; cases h
  have updated : cs' nm = init ++ [inc2] := by
    simp [cs', TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany, inc2]
    cases inc; rfl
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog (l ++ es)).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog (l ++ es)).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases named : n = nm
    · subst n
      rw [updated, hcs_nm]
      have ht := congrArg List.length (hR.1 nm hrm0.in_names).ownEvents
      rw [hcs_nm] at ht
      have tot : (subLog nm (toHostLog (l ++ es))).length =
          TcpLayerTopRecoverable.total init + inc.own.length := by
        simpa [TcpLayerTopRecoverable.total] using ht
      apply TcpLayerTopTimersTickReads.current_key_extendMany inc sfx init
      rw [← tot]
      exact TcpLayerTopRecoverable.subLog_take_length_le nm _ i
    · simp [cs', TcpLayerTopTimersTickReads.csAppend, named]
  have contextual : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es) ++ toHostLog [ev]) cs' nm inc2)
      (hostHandedOff (toHostLog (l ++ es) ++ toHostLog [ev]) cs' nm inc2) := by
    refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := sfx) hcs_nm updated
      (hR.1 nm hrm0.in_names) rfl rfl rfl rfl (by cases inc; rfl) ?_
      hRows.handOffs_complete ?_ currentFrame hinc2_ok
    · intro r m member
      simp [sfx, entries] at member
    · intro j donor x time y outside atIndex closes next
      rw [List.getElem?_append_right outside] at atIndex
      exact (ordinary donor x time (List.mem_of_getElem? atIndex) closes).elim
  have liveBefore : row.state ≠ .Closed := by
    intro closed
    have h : HasFourTuple row.state := ready0.live
    rw [closed] at h
    exact h
  have issChange : TcpLayerTopRecoverable.HandoffIssChange (toHostLog (l ++ es)) cs nm inc inc2 := by
    intro i donor x time previous previousLog y close closed before paired selected iss after different
    have oldMissing : (sndState inc.agreed inc.proto).iss = none := by
      cases oldIssued : (sndState inc.agreed inc.proto).iss with
      | none => rfl
      | some oldIss =>
        exfalso
        have stable : (sndState inc.agreed (inc.proto ++ [Event.sent tx])).iss = some oldIss :=
          TcpProtoSpec.SendStream.iss_stays _ _ oldIssued
        rw [show inc2.agreed = inc.agreed from rfl, hproto_ext, stable] at after
        exact different (oldIssued.trans after)
    have active : ActiveRowInc mem laws s' cs (l ++ es) at_ row inc :=
      ⟨hslot, liveBefore, by rw [hcs_nm]; simp, hrm0⟩
    obtain ⟨oldDonor, oldLog, donorRead, fromTw, floorEq⟩ :=
      hRows.handoff_isn_floor i donor x time at_ row inc y active close closed
        (List.getElem?_eq_some_iff.mp paired).1 paired selected oldMissing
    rw [before] at donorRead
    obtain ⟨rfl, rfl⟩ := Option.some.inj donorRead
    obtain ⟨state, _, seat⟩ := hRows.reopen_saved_sync at_ row inc active fromTw
    have above : lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat row.send.iss.val) = true := by
      rcases seat with ⟨due, max⟩ | lt
      · exact (ready0.syn_seated ⟨due, Or.inr state, max⟩).elim
      · exact lt
    have newFour := hcore.hasFourTuple_iff.mpr ready0.live
    have bounds := hC_rows.slot_wf.connected newFour
    have outstanding : row'.send.iss.val < row'.send.max.val := by
      by_contra! no
      have equal : row'.send.max.val = row'.send.iss.val := by
        have a := bounds.iss_le_una
        have b := bounds.una_le_next
        have c := bounds.next_le_max
        omega
      have nil := (hrm'.unsent_syn_no_syns newFour equal).1
      have none := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc2.agreed) _ nil
      rw [after] at none; cases none
    have newIss := (hrm'.snd_sync newFour outstanding).1
    rw [after, show row'.send.iss = row.send.iss from hcore.send_iss_eq] at newIss
    unfold ReopenIsnOk
    rw [← floorEq, Option.some.inj newIss]
    exact above
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append]
    change HostReads _ _ _ _ (toHostLog (l ++ es) ++ [.conn nm (emitSentTag inc.pair tx more)]) cs' (tcpCookieTags cookieKey)
    have hext_eq :
        TcpLayerTopTimersTickReads.extendMany inc ([emitSentTag inc.pair tx more].map (·.ev)) =
          inc2 := by
      cases inc; rfl
    have htag_ok : TagOk inc.pair (emitSentTag inc.pair tx more) := by
      unfold TagOk Fits
      refine ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl, fun lp rp la h0 => ?_,
        by simp [emitSentTag, Ev.openCall, OpensOk]⟩
      simp only [emitSentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      exact ⟨hsrcPort, hdstPort, rfl⟩
    have hhr := TcpLayerTopTimersTickReads.hostReads_append_entries hR hrm0.in_names hcs_nm
      [emitSentTag inc.pair tx more] hci.host_time_le
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact htag_ok)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; simp [EvOk, emitSentTag])
      (fun hend => by rw [hext_eq, hrm'.not_ended] at hend; cases hend)
      (by
        intro ys _ _ p hp
        have hlen_ys : TcpLayerTopRecoverable.total init + inc.own.length + ys.length =
            TcpLayerTopRecoverable.total init +
              (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).own.length := by
          rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, Nat.add_assoc]
        rw [hlen_ys] at hp
        unfold stateOf at hp
        rw [TcpLayerTopRecoverable.current_last
          (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))) init] at hp
        dsimp only at hp
        have hpair_ext :
            (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).pair = inc.pair := by
          cases inc; rfl
        have hp_eq : p = inc.pair := by
          split at hp
          · simp at hp
          · split at hp
            · split at hp
              · split at hp <;> simp at hp
              · split at hp
                · rw [← hpair_ext]; simpa using hp
                · simp at hp
            · rw [← hpair_ext]; simpa using hp
        subst p
        unfold stateOf
        rw [TcpLayerTopRecoverable.current_last inc init]
        dsimp only
        have hlog_id : inc.carried ++ inc.own = inc.log := rfl
        have hpr_id : proj (entries (inc.carried ++ inc.own)) = inc.proto := rfl
        rw [hpr_id, hrm0.not_ended]
        by_cases hph : phase inc.agreed inc.proto = .start
        · have hst_ss : row.state = .SynSent := by
            have h1 : rowPhase row = .start := hrm0.phase_eq.symm.trans hph
            unfold rowPhase at h1
            have hft0 := ready0.live
            cases hst0 : row.state with
            | SynSent => rfl
            | Closed => simp [HasFourTuple, hst0] at hft0
            | Listen => simp [HasFourTuple, hst0] at hft0
            | _ => rw [hst0] at h1; simp at h1
          have hnl : listens inc.log = false := (hrm0.live_sync ready0.live).2 hst_ss
          have hlive_c := (hrm0.live_sync ready0.live).1
          have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
          have hany : (entries inc.log).any Entry.openCall = true := by
            unfold connectionLive at hlive_c
            simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive_c
            exact hlive_c.1
          have hao : activeOpen inc.log = true := by
            unfold activeOpen
            unfold listens at hnl
            generalize entries inc.log = tr at hany hnl ⊢
            unfold lastCall at hnl ⊢
            induction tr using List.reverseRecOn with
            | nil => simp at hany
            | append_singleton tr e ih =>
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.filterMap_cons] at hnl ⊢
              cases e with
              | user _ c =>
                cases c with
                | openActive _ _ _ => rfl
                | openPassive _ => simp at hnl
                | _ =>
                  simp only [List.any_append, List.any_cons, List.any_nil,
                    Entry.openCall, Bool.or_false] at hany
                  exact ih hany hnl
              | _ =>
                simp only [List.any_append, List.any_cons, List.any_nil,
                  Entry.openCall, Bool.or_false] at hany
                exact ih hany hnl
          rw [hlog_id]
          simp [hph, hnl, hao]
        · simp [hph])
      hRows.handOffs_complete ordinaryTags
      (by rw [hext_eq]; exact issChange)
      (by rw [hext_eq]; exact contextual)
      (by rw [hext_eq]; exact hstepP.reopens_ok)
    simpa [emitSentTag] using hhr
  have hStep : SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] t at_ row row' init inc inc2 :=
    { slot := hslot
      at_row := hr''_at
      count := hcnt_eq
      other := hother_eq
      generation_eq := hcore.generation_eq
      cs_nm := hcs_nm
      cs'_nm := by
        simp [cs', nm, TcpLayerTopTimersTickReads.csAppend,
          TcpLayerTopTimersTickReads.extendMany, inc2]
        cases inc; rfl
      cs'_other := fun n hn => by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm0
      quiet := fun h0 hh0 => by
        obtain rfl := List.mem_singleton.mp hh0
        exact ⟨emitSentTag inc.pair tx more, rfl, rfl, rfl⟩
      clk_le := le_refl _
      reports_owed := fun hr => hr }
  have hev_time : ∀ e ∈ ([ev] : List (CallsEv Msg)), e.time = some t := fun e he => by
    obtain rfl := List.mem_singleton.mp he; rfl
  have hnd' : NonDecreasing ((l ++ es) ++ [ev]) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hev_time
  have hlat' : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest ((l ++ es) ++ [ev]) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hev_time
  have hClk'' : ClockInv mem laws config.receive_bytes key cookieKey s'' ((l ++ es) ++ [ev]) := by
    refine hci.frame [.log, .clock, .turn, .count, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => exact hci.clock_lt_far
      case non_decreasing => exact hnd'
      case clock_eq => exact hlat'.symm
      case host_time_le =>
        intro e he ta hta
        rw [toHostLog_append, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain rfl := List.mem_singleton.mp he
          simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
          rw [← hta]
      case turn_bound => exact hs''_turn
      case row_now_le =>
        intro j r0 hs0
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.now_eq]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old
      case row_ecn_hold_clock =>
        intro j r0 hs0
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          intro _ live held far
          have liveBefore : row.state ≠ .TimeWait := by
            intro tw
            change row.incarnation.state = .TimeWait at tw
            rcases hcore.state_step with same | ⟨oldState, _⟩ | ⟨oldState, _⟩ | ⟨oldState, _⟩
            · exact live (same.trans tw)
            · rw [tw] at oldState; cases oldState
            · rw [tw] at oldState; cases oldState
            · rw [tw] at oldState; cases oldState
          have heldBefore : row.ecn.timer_hold = true := hcore.ecn_hold_eq.symm.trans held
          obtain ⟨_, _, timer, _, _⟩ := TcpLayerTopTimersBurstSent.sent_retransmit_timer
            _ _ _ _ s'.clock row after s'.built ready0.rto_ge hsent
          rcases timer with retained | allocated
          · exact hci.row_ecn_hold_clock at_ row hslot ready0.live liveBefore heldBefore
              (retained.symm.trans far)
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cap, _⟩ :=
              (hRows.slot_wf at_ row hslot).connected ready0.live
            change after.timers.retransmit.val =
              min (s'.clock.val + min row.rtt.rto.val seq.FAR.val) U64.max at allocated
            change after.timers.retransmit = seq.FAR at far
            rw [far] at allocated
            have hclk : s'.clock.val ≤ s''.clock.val := hStep.clk_le
            have hfar : seq.FAR.val = U64.max := by
              simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
            apply TcpLayerTopInv.rto_clock_near_max cap
            omega
        · exact hci.row_ecn_hold_clock j r0 previous
      case row_fresh_isn =>
        intro j r0 hs0
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ s'.clock row after
            s'.built hsent
          have issMax : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := by
            have a := ((hRows.slot_wf at_ row hslot).connected ready0.live).iss_le_una
            have b := ((hRows.slot_wf at_ row hslot).connected ready0.live).una_le_next
            have c := ((hRows.slot_wf at_ row hslot).connected ready0.live).next_le_max
            change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at a
            change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at b
            change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at c
            omega
          have maxLe : row.incarnation.send.max.val ≤ after.incarnation.send.max.val := by
            rw [cursor.max_val]; exact Nat.le_max_right _ _
          exact TcpLayerTopTimersRowEmit.SentCorePreserved.freshIsnClock hcore maxLe issMax
            (hci.row_fresh_isn at_ row hslot) (Nat.le_refl _)
        · exact hci.row_fresh_isn j r0 previous
  have hPairs : ChangedPairs mem s'' at_ row' :=
    changedPairs_of_fourTuple hStep hRows hcore ready0.live
  have retainedReopen : row'.state ≠ .Closed → row'.reopen.from_tw = true →
      row'.reopen.from_tw = row.reopen.from_tw := by
    intro live fromTw
    have active : ActiveRowInc mem laws s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 :=
      ⟨hslot'', live, by rw [recordId_eq hStep, updated]; simp,
        by rw [recordId_eq hStep]; exact hrm'⟩
    exact hcore.fresh_back (Or.inr (hC_rows.reopen_saved_sync active fromTw).1)
  have missingIssReopen : row'.state ≠ .Closed → (sndState inc2.agreed inc2.proto).iss = none →
      row'.reopen = row.reopen := by
    intro live missing
    obtain ⟨_, _, _, trace⟩ := hinc2_ok
    have absent : TcpProtoSpec.SendStream.NoIss inc2.agreed inc2.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace.events_ok missing
    have phaseNot : phase inc2.agreed inc2.proto ≠ .synchronized := by
      intro sync
      unfold phase established at sync
      simp only [absent.synAcked, absent.fin, absent.syns, Option.isSome_none,
        Bool.and_false, Bool.or_false, List.isEmpty_nil] at sync
      split at sync <;> simp_all
      split at sync <;> contradiction
    have four : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr ready0.live
    have fresh : row'.state = .SynSent ∨ row'.state = .SynReceived := by
      rw [hrm'.phase_eq] at phaseNot
      cases st : row'.state <;> simp [rowPhase, st, HasFourTuple] at phaseNot four ⊢
    have flagEq : row'.reopen.from_tw = row.reopen.from_tw := hcore.fresh_back fresh
    have floorEq : row'.reopen.prev_max = row.reopen.prev_max := hcore.reopen_prev_max_eq
    cases a : row'.reopen
    cases b : row.reopen
    rw [a, b] at flagEq floorEq
    cases flagEq
    cases floorEq
    rfl
  have hRows'' : RowsInv mem laws config key cookieKey s'' cs' ((l ++ es) ++ [ev]) :=
    TcpLayerTopFrameHostRows.rowsInv_after_handoff hStep hR hRows hR' hClk'' hC_rows hPairs
      liveBefore retainedReopen missingIssReopen ordinary
  have hNB'' : NotBeforeInv mem laws s'' cs' ((l ++ es) ++ [ev]) :=
    notBefore_after hStep hRows hNB hC_nb
  have hDue'' : DueInv mem laws s'' cs' ((l ++ es) ++ [ev]) :=
    due_after hStep hRows hDue hC_due
  obtain ⟨hpm_eq, hcm_eq, _⟩ := sent_preserves_path_and_cmss
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row after s'.built s'.clock (hRows.cold_mask_sound at_ row hslot) hsent
  obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ _ _ _ _ hsent
  have hRec'' : RecordsInv laws s'' cs' :=
    recordsInv_after_unsent rfl hStep hrm' hRowsP.2 hcore_after hpm_eq hcm_eq
      hstepP.recovery_after hstepP.reads_after
      (by
        show row.incarnation.send.max.val ≤ after.incarnation.send.max.val
        rw [cursor.max_val]
        exact Nat.le_max_right _ _)
      (TcpLayerTopRowSackFirstEmit.sent_first_facts _ _ _ _ s'.clock row after s'.built seg
        inc.agreed _ hsent ready0.rto_ge ready0.plan_facts.seq_le_max hcm_eq hdlen hsyn hfin)
      (fun hocc _ hf => by
        obtain ⟨_, _, hflags, htext⟩ := TcpLayerTopTimersBurstSent.sent_first_kept _ _ _ _
          s'.clock row after s'.built hsent ready0.rto_ge hf
        have h0 : TcpLayerTopTimersBurst.planOccupies s'.built.plan = false := by
          unfold TcpLayerTopTimersBurst.planOccupies
          rw [hflags, htext]
          rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]
          decide
        rw [h0] at hocc
        cases hocc)
      (fun old =>
        have bounds := hCR_e.slot_wf.connected hft_after
        TcpLayerPathRetry.RowRetry.after_emit_row hRows hslot hrm0
          (by
            obtain ⟨_, reads, _, _⟩ := (hRowsP.2 at_ row hslot).last inc hlast_inc
            exact reads)
          (by
            obtain ⟨s0, now0, prep0⟩ := hprep
            exact (TcpLayerTopTimersRowEmitResidual.prepare_row_plan_facts laws now0 hd at_ row prep0
              selected hslot).1)
          ready0 hfinOk0 hspan0 hsent
          hrm_emit hft_after bounds.iss_le_una (TcpLayerTopInv.span_of_room bounds.send_room)
          hno_rst hseq hdlen hsyn hfin
          (TcpLayerTopEmitSendWireLen.emit_len_eq _ _ _ _ (bufLaw laws) row s'.built hd.len out0 out'
            ready0 (hRows.slot_wf at_ row hslot).send_ring hspan0 hwr)
          old)
  obtain ⟨ost, host0, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState ((l ++ es) ++ [ev]) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    rfl
  obtain ⟨prs, hprs0, hprs_nd, hp2, hp3⟩ := hq.pending_reports_match
  have hprs' : pendingReports ((l ++ es) ++ [ev]) = some prs := by
    unfold pendingReports at hprs0 ⊢
    rw [pendingReportsFrom_append, hprs0]
    rfl
  have hlive' : row'.state ≠ .Closed := (hcore.ne_closed_listen ready0.live).1
  have hlive0 : row.state ≠ .Closed := by
    intro hc; have hf : HasFourTuple row.state := ready0.live; rw [hc] at hf; exact hf
  have hQ'' : HostQueueInv mem laws s'' ((l ++ es) ++ [ev]) :=
    { owed_match := by
        refine ⟨ost, host', hq1, hq2, hq3, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs0, hidr, hrs, hm⟩ := hq4 n entry hmem
          rcases slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
          · subst j; subst r0
            exact ⟨at_, row', ends, sq, tos0, hop0, tp, tv, te, hslot'',
              (recordId_eq hStep).trans hidr, hcore.reset_eq.trans hrs, hm⟩
          · exact ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs_new, hidr, hrs, hm⟩
        · intro j r0 ends sq tos0 hop0 tp tv te hs0 hrs
          rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            rw [recordId_eq hStep]
            exact hq5 at_ row ends sq tos0 hop0 tp tv te hslot (hcore.reset_eq.symm.trans hrs)
          · exact hq5 j r0 ends sq tos0 hop0 tp tv te hs_old hrs
      deferred_rows_sync := fun ⟨j, r0, hs0, hst0, hbit⟩ => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hq.deferred_rows_sync ⟨at_, row, hslot, hlive0, hbit⟩
        · exact hq.deferred_rows_sync ⟨j, r0, hs_old, hst0, hbit⟩
      deferred_row_logged := fun j r0 hs0 hst0 hbit => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [recordId_eq hStep]
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact List.mem_append_left _ (hq.deferred_row_logged at_ row hslot hlive0 hbit)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r0 hs_old hst0 hbit)
      deferred_tw_live := fun j r0 hs0 hst0 hbit => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hcore.deferredTwLive (hq.deferred_tw_live at_ row hslot hlive0 hbit)
        · deferred_tw (hq.deferred_tw_live j r0 hs_old hst0 hbit)
      deferred_owed_imp := hq.deferred_owed_imp
      deferred_mask_bits := hq.deferred_mask_bits
      deferred_at_far := hq.deferred_at_far
      reports_owed_sound := fun hro0 j r0 hs0 => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.reports_eq]; exact hq.reports_owed_sound hro0 at_ row hslot
        · exact hq.reports_owed_sound hro0 j r0 hs_old
      advice_owed_sound := fun hao0 j r0 hs0 => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          have hna : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed :=
            hcore.neg_advice_eq
          rw [hna]
          exact hq.advice_owed_sound hao0 at_ row hslot
        · exact hq.advice_owed_sound hao0 j r0 hs_old
      pending_reports_match := by
        refine ⟨prs, hprs', hprs_nd, fun j r0 hs0 => ?_, fun n rp => ?_⟩
        · rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            unfold rowPendingReports; rw [hcore.reports_eq]
            exact hp2 at_ row hslot
          · exact hp2 j r0 hs_old
        · rw [hp3 n rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
            · subst j; subst r0
              exact ⟨at_, row', hslot'', (recordId_eq hStep).trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_new, hidr, hr⟩
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
            · subst j; subst r0
              exact ⟨at_, row, hslot, (recordId_eq hStep).symm.trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [← hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_old, hidr, hr⟩ }
  have hproto_ext : inc2.proto = inc.proto ++ [.sent tx] :=
    (appendOwn_proto inc [.entry (.sent tx more)]).trans rfl
  have howned : ActiveRowOwns mem laws s'' ((l ++ es) ++ [ev]) nm inc2 :=
    ⟨at_, row', hslot'', hlive', recordId_eq hStep, hrm'⟩
  have downOk : List.Forall₂ tcpReading.down
      (downs ([.down (.request hd.requested), .unsent f] : List LayerEv))
      ([ev].flatMap (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).down) := by
    simp only [downs, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asDown,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      tcpHostForm, HostCalls.form, CallsEv.down, ev]
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    have hbh := build_header_and_len _ _ _ _ row s'.built.plan s'.built
      ready0.cold_tx_sound ready0.tx_ok ready0.built_ok
    have hcast_le : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val ≤
        s'.built.plan.text.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
    have hlen_le4 : hd.len.val ≤ 4294967295 := by
      have := ready0.len_eq; have := hbh.1; have := hbh.2.2.1; omega
    obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
      TcpLayerTopTimersReset.send_of_owed_fields
        ⟨row.ends, 0#u32, 0#u32, 0#u8, 0#u16, tos, row.settings.hop_limit, false, 0#u32, 0#u32⟩
        hd.len hlen_le4 hd.requested hsend
    simp only [tcpReading]
    refine ⟨?_, ?_, hrq_proto, ?_, ?_, ?_, rfl, ?_⟩
    · rw [hrq_src, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
    · rw [hrq_dst, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
    · exact hrq_df
    · rw [hrq_tos, htos_div]; rfl
    · intro v hv
      have hv' : row.settings.hop_limit = some v := hrq_hop.symm.trans hv
      simp only [more, rowSendMore, hv']
    · rw [hrq_pay, ← hout'_len]; simp [tx, tcpOcts]
  exact ⟨after, tx, more, hsent, rfl, downOk,
    { reads := hR', rows := hRows'', records := hRec'', notBefore := hNB'', due := hDue''
      clock := hClk'', queue := hQ'', step := hStep, matched := hrm', owns := howned
      proto := hproto_ext, core := hcore, live := hlive0, live' := hlive'
      pathMss := hpm_eq, congMss := hcm_eq }⟩

/-- The plain step of `Layer.unsent` on a chosen row, but the calls kept. -/
theorem plain_unsent_core
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey s' (l ++ es) h)
    (f : Nr) (row : conn.Conn Bf Rn) (hslot : SlotSome mem s' at_ row)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (backCount : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (backRow : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (turn' : Usize)
    (turnBound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n →
      0 < n.val → turn'.val < n.val)
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRowsP : RowsInvPlus mem laws config key cookieKey s' cs (l ++ es))
    (hNB : NotBeforeInv mem laws s' cs (l ++ es)) (hDue : DueInv mem laws s' cs (l ++ es))
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc]) :
    ∃ (after : conn.Conn Bf Rn) (tx : Tx) (more : SendMore),
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok after ∧
      tx.t = s'.clock.val ∧
      List.Forall₂ tcpReading.down (downs ([.down (.request hd.requested), .unsent f] : List LayerEv))
        ([CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpRefusalOf f)].flatMap
          (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).down) ∧
      PlainOut mem laws config key cookieKey s'
        { s' with
          rows := back (some (TcpLayerTopTimersBurst.unsentAfterSent
            (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after)),
          turn := turn', prepared := .Nothing }
        cs (TcpLayerTopTimersTickReads.csAppend cs (slotRecordId at_ row) init inc
          [.entry (.sent tx more)])
        (l ++ es) (CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpRefusalOf f))
        s'.clock.val at_ row
        (TcpLayerTopTimersBurst.unsentAfterSent (TcpLayerTopTimersBurst.planOccupies s'.built.plan)
          after)
        init inc (Inc.appendOwn inc [.entry (.sent tx more)]) tx := by
  have rel := H.toRel
  exact plain_unsent_core_of now hd at_
    (TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel prep selected H'.toRel)
    ⟨s, now, prep⟩ (TcpLayerTopTimersRowTwLive.prepare_row_tw_live rel prep selected).2 selected H' f row
    hslot back backCount backRow turn' turnBound cs hR hRowsP hNB hDue init inc hcs_nm

end TcpLayerTopAssemblyDischarges
