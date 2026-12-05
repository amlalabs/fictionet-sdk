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
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Blocked
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Step
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Shape
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Frame.Re.RelOfSlotReincarnateWithRecords
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Events
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Rel.TickReturnListenRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Out.TickRowOutReturnTwWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnate
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Shared.HostReadsSnocReincarnate
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Take
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopTimersTickDeferredReceipt: the return-to-LISTEN branch -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail tick_ack_cases)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)
open TcpLayerTopTimersTickCloseRel (closeEntries closeEntries_close proj_closeEntries
  tick_close_rel_with_timing)
open TcpLayerTopTimersTickCloseSlot (slotInv_closed)
open TcpLayerTopTimersTickCloseRow (tick_premises bumped_le coldTx_close_row coldRx_close_row
  ringWf_cleared runsInv_cleared)
open TcpLayerTopTimersTickCloseR2Row (idle_kept_shape coldMaskSound_r2_cleared
  coldMaskSound_clearLimitedTransmit tick_tail_closed)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due idleKept_more)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped
  marked_restore_saved)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs)
open TcpLayerTopTimersTickReturnListenClose (closedOf)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopTimersTickReturnTwSlot (twOf twOf_of_marked)
open TcpLayerTopTimersTickReturnTwClose (saved_restore_of_slot saved_ends_of_slot)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row ended_of_nextStart_listen)
open TcpLayerTopTimersTickEcnRfc (ecn_release_deadlines)
open TcpLayerTopTimersTickRtoOk (TickRowRecordsAfter TickRowRecords TickDeferredDue TickHeldDeferred
  DeferredDeadlineDue backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
  karn_sync_backoff reopenBody_backoff)
open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due backToListen_same
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)
open TcpLayerTopTimersTickReturnOut (tick_frame_of_run)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entryTimes incOk_resumedNext)
open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot (incReopens_last_pair)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopHandshakeSynRecvSettle (ListenConflict settle_listen_keep_spec
  settle_listen_close_spec)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv SavedEst ReopenKept)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

section UnifiedBranches
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Helper: `RowMatchesInc` of `listenOf ready rs cm` equals `listenOf rowI rs cm` since
`Listen` has no four-tuple (so `.ecnState` and `.timersRetransmit` are vacuous). -/
private theorem rmi_listenOf_ready
    {l' : List (CallsEv Msg)} {nm : Nat} {row rowI ready : conn.Conn Bf Rn}
    {now : U64} {rs : conn.ReopenState} {cm : U8} {d : Inc Msg}
    (hready : DeferredReady row rowI ready now)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (listenOf rowI rs cm) d) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (listenOf ready rs cm) d := by
  rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩
  · exact hm
  · refine rowMatchesInc_row_step hm [.ecnState] ?_ ?_
    · intro part hnot
      cases part <;>
        first
        | exact False.elim (hnot (by decide))
        | simp only [Part.Same, listenOf, listenRow, clearLimitedTransmit, TcpLayerTier1.releasedEcn,
            TcpLayerUser.connSynTimestampOffer, and_self, le_refl]
    frame_rest
    case ecn_sync => exact fun h => False.elim h

/-- Branch B (R2 return to `LISTEN`): handles a passive `SYN-RECEIVED` row with a
waiting deferred SYN-ACK whose R2 timer expires (both kept in `LISTEN` and closed on
overlap conflict by `settle_listen`). -/
theorem deferred_return_listen_branch
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnotw : ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true))
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hafter : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (hr2 : RtoR2Hit row now)
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
    DeferredR2Installed mem s' at_ row now closed := by
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h0; cases h0
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hr2Ready : R2Hit ready now := (r2Hit_ready_iff hready).mpr hr2
  have hr1Ready : R1Hit ready now := r1Hit_of_r2Hit hr2Ready
  have rr := readyRowFields_of hready
  obtain ⟨_, hlistenSpec, _⟩ := hR2 hr2Ready
  have hla := hlistenSpec ⟨rr.state.trans hst, by rw [rr.reopen]; exact hnotw, rr.opened.trans hop⟩
  rw [ite_conn_left _ _ ?hr1] at hla
  case hr1 => exact hr1Ready
  obtain ⟨rs, hla', hrs1, hrs2⟩ := TcpLayerTopHandshakeSynRecvClassifyAck.listen_again_row_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
  rw [hla] at hla'
  have hrowRtoEq : rowRto = listenOf ready rs
      (if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
       else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX) := ok_inj hla'
  rw [hrowRtoEq] at hafter hack hpers hw
  clear hR2 hlistenSpec hla
  have htail := tick_tail_stopped (row2 := listenOf ready rs
      (if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
       else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX))
    TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.1
    TcpLayerTopTimersTickCloseSlot.timers_none.2.1
    (by
      change conn.Timers.NONE.wake.val = min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val (min conn.Timers.NONE.time_wait.val
          (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val)))
      simp only [TcpLayerTopTimersTickCloseSlot.timers_none.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.2.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.2, Nat.min_self])
    hack hpers hw
  rw [htail] at hafter
  subst row1
  set opened := clearLimitedTransmit ready
  set cm : U8 := if ready.retrans.r1_advised then opened.cold_mask else opened.cold_mask ||| conn.COLD_RX
  set R : conn.Conn Bf Rn := listenOf ready rs cm
  have hcold : ColdMaskSound R :=
    coldMaskSound_r2_cleared (row := opened) (coldMaskSound_clearLimitedTransmit ready hready.cold_sound)
      (~~~conn.COLD_DEFERRED)
      (by unfold conn.COLD_DEFERRED conn.COLD_TX; decide)
      (by unfold conn.COLD_DEFERRED conn.COLD_RX; decide) rfl
      (fun ht => TcpLayerTopTimersTickReturnListenRel.coldTx_listen (row := opened) ht
        rfl rfl rfl rfl rfl rfl rfl (Nat.zero_le _) rfl)
      (fun ha hr => coldRx_close_row (row := opened) hr rfl rfl (Nat.le_refl _) hrs1
        (by rw [ha]; rfl) rfl rfl rfl rfl)
  set nm := slotRecordId at_ row
  set p := endsToPair row.ends
  set t := now.val
  set fresh := r1Fresh row
  have hfreshReady : r1Fresh ready = fresh := by
    unfold r1Fresh; rw [rr.retrans, rr.settings]; rfl
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = t := by
    dsimp only [t]; rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := by
    dsimp only [t]; rw [← hnow]; exact hci.host_time_le
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
  have hF := hS.slot_wf.connected
  obtain ⟨_, hiss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b21, hus, _, _, _, _,
    _, _, hps, inc, hlast, hm, _⟩ := hF hft
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hmem : inc ∈ cs nm := by rw [hcs]; simp
  obtain ⟨net, hnet, _, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  obtain ⟨hrec, horig⟩ := hinputs at_ row hslot inc hlast
  have htwFalse : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw with
    | false => rfl
    | true =>
      obtain ⟨_, _, saved, _, _, found, _, _⟩ := hS.reopen_saved_sync inc
        ⟨ne_closed_of_ft hft, hlast, hm⟩ hf
      exact absurd ⟨hf, by rw [found]; rfl⟩ hnotw
  have hlc := hm.syn_recv_listen_carried hst hop htwFalse
  dsimp only at hlc
  obtain ⟨hnreop, hlistens, _, hprojlc, haw_l, _, _⟩ := hlc
  have hph : phase inc.agreed inc.proto ≠ .start := by rw [hm.phase_eq]; simp [rowPhase, hst]
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  obtain ⟨o, ho, _, clock, _, _⟩ := horig.origin_shape hft huna hdef
  obtain ⟨hoseq, hprobeSome, hr2Shape⟩ :=
    deferred_r2_meta_helpers hm hft hntw hiss huna hdef horig htr0 ho hr2 armed
  have hcond := deferred_r2ToListen_cond hm hst ((hm.syn_recv_passive hst).2 (Or.inl hop))
    hiss huna hdef hS.retrans_limits_wf hrec horig htr0 (clock ▸ TcpLayerTopTimersRtoRfc.deferred_origin_time_le htimes o ho)
    (hps.imp id (fun h0 => h0.trans hle)) hret hr2 armed
  have hsplit : entries inc.log ++ retAll t fresh =
      entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen := by
    unfold retAll retEntries timerCloseEntries
    cases fresh <;> simp [List.append_assoc]
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen)) := by
    rw [← hsplit, TcpLayerTopDataRfc.proj_append, proj_retAll]
    refine validTraceUntimed_snoc_closed _ _ _ _ _ inc.proto _ .toListenTimeout htr0.2.2.2.2.1
      (fun ev hev => by
        obtain ⟨y, hy, hyt⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries inc.log) ev hev
        rw [← hyt]; exact htimes y hy)
      hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
      (fun hla _ => by have := (hm.state_sync hft).2.2.1; rw [hst] at this; rw [this] at hla; cases hla)
      (fun htw _ => by have := (hm.state_sync hft).1; rw [hst] at this; rw [this] at htw; cases htw)
      ⟨by rw [hm.phase_eq]; simp [rowPhase, hst], (hm.syn_recv_passive hst).2 (Or.inl hop)⟩
  obtain ⟨htr', hno', hret', hact'⟩ := by
    have hr := deferred_r2_prefix_and_close_rfc _ _ _ _ _ _ (entries inc.log)
      inc.start.isReopened t fresh .r2ToListen (Or.inr rfl) o heo ho hprobeSome hr2Shape
      htr0 hm.no_pending_obl htimes hm.no_abort_call hvalid hcond
      (fun _ => by rw [hoseq]; exact deferred_r1_of_r2 hm hft hntw hiss huna hdef hrec horig htr0 hr2)
    simpa only [← hsplit] using hr
  obtain ⟨hokE, hclE, hfE⟩ := TcpLayerTopTimersTickReturnEnded.ended_record (config := config)
    (p := p) hR hnm hcs (hRows.reopen_no_syn_data _ hnm) (hRows.listen_start_clean _ hnm)
    (hRows.all_syns_ws _ hnm inc hmem) hm.not_ended hlat hhost_t (retAll_close t fresh)
    (proj_retEntries t fresh) hnet htr' hno' hret' hact'
    (fun _ => TcpLayerTopTimersTickReturnListenLog.startClean_endInc inc t fresh hph hprojlc)
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now R := by
    unfold TickRun; rw [ite_eq_left (Or.inl hwake), output_tick_bumped]; exact hrun
  have hframe := tick_frame_of_run (laws := laws) hslot hmut hTR htick
  rw [tick_row_for_take_spec mem s at_ now row R back hmut hTR] at htick
  have hbtl : backToListen row.state R.state = true := by rw [hst]; rfl
  simp only [hbtl, ↓reduceIte] at htick
  have hup0 := slotUpdate_raise (laws := laws) (row1 := R) hmut
  have hslot0 : SlotSome mem { s with rows := back (some R) } at_ R :=
    (slot_cases hup0 hslot at_ R).2 (Or.inl ⟨rfl, rfl⟩)
  have hR_lp : R.ends.local_port = row.ends.local_port := congrArg (·.local_port) rr.ends
  have hR_bound : R.bound = row.bound := rr.bound
  have hR_gen : R.generation = row.generation := rr.generation
  have hR_ends : R.ends = row.ends := rr.ends
  have hR_reset : R.reset = row.reset := rr.reset
  have hE := retAll_close t fresh
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
  obtain ⟨prs0, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
  have hrpr : ∀ x, x ∈ rowPendingReports R ↔
      x ∈ rowPendingReports row ∨ (fresh = true ∧ x = .excessiveRetransmission) := by
    have := TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 (A := ready) (B := R) rfl
    rw [hfreshReady] at this
    have hrpEq : rowPendingReports ready = rowPendingReports row := by
      unfold rowPendingReports; rw [rr.reports]
    rwa [hrpEq] at this
  have hpend : R.reports.pending = true ↔ rowPendingReports R ≠ [] :=
    TcpLayerTopTimersTickReturnEvents.pending_r1 (A := ready) (B := R) rfl
      (by simpa only [rowPendingReports, rr.reports] using hp2 at_ row hslot)
  by_cases hconf : ListenConflict mem { s with rows := back (some R) } at_ R.ends.local_port R.bound
  · obtain ⟨rs2, row2, _, hcl, hrow2, _, _, hrs2a, hrs2b⟩ := TcpLayerTopTimersTickRow.close_row_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst R
    obtain ⟨back2, hmut2, hsettle⟩ := settle_listen_close_spec laws _ at_ R row2 hslot0 hconf hcl
    rw [hsettle, bind_ok] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hconfS : ListenConflict mem s at_ row.ends.local_port row.bound := by
      obtain ⟨j, r2, hj, hslot2, hst2, hp2', hov⟩ := hconf
      rw [hR_lp] at hp2'
      rw [hR_bound] at hov
      have hslot2S : SlotSome mem s j r2 := by
        rcases (slot_cases hup0 hslot j r2).mp hslot2 with ⟨rfl, _⟩ | ⟨_, hs⟩
        · exact (hj rfl).elim
        · exact hs
      exact ⟨j, r2, hj, hslot2S, hst2, hp2', hov⟩
    obtain ⟨hcnt2, hread2⟩ := laws.rows.2.1 _ at_ R back2 hmut2 row2
    have hup : SlotUpdate mem s (raiseFlags R { s with rows := back2 (some row2) }) at_ row2 :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
        deferred_mask := rfl, deferred_at := rfl,
        count := hcnt2.trans hup0.count,
        other := fun j hj => by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some row2)) j = _
          rw [hread2 j]; simp only [hj, ↓reduceIte]; exact hup0.other j hj
        at_row := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some row2)) at_ = _
          rw [hread2 at_]; simp }
    have hslot' : SlotSome mem (raiseFlags R { s with rows := back2 (some row2) }) at_ row2 :=
      (slot_cases hup hslot at_ row2).2 (Or.inl ⟨rfl, rfl⟩)
    have hrow2Closed : row2.state = .Closed := by rw [hrow2]
    have hrow2Rep : row2.reports = R.reports := by rw [hrow2]
    have hrow2Cold : ColdMaskSound row2 :=
      TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed (row0 := R) (row1 := row2) (by rw [hrow2])
        (fun hc => hcold.1 (TcpLayerTopTimersTickCloseRow.coldTx_close_row (row := R) (row1 := row2)
          hc (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2])
          (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2])))
        (fun hc => hcold.2 (TcpLayerTopTimersTickCloseRow.coldRx_close_row (row := R) (row1 := row2)
          hc (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]; exact hrs2a)
          (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2])))
    have hblocked := TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict hR hRows hconfS haw_l
    have hre0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc]) := by
      have h0 := (hR.1 nm hnm).2.2.2.1; rw [hcs] at h0; exact h0
    have hre := TcpLayerTopHandshakeSynRecvCloseStep.incReopens_snoc_end inc
      (endInc inc (retEntries t fresh) t) pre hre0 (hm.syn_recv_not_resumed hst) rfl hnreop
    have hR' := TcpLayerTopTimersTickReads.hostReads_append_tick
      hR hnm hcs (hm.pair_eq hft) (retAll t fresh) hhost_t (fun e he => closeEntry_time (hE e he))
      (fun e he => by
        rw [retAll, List.mem_append, List.mem_singleton] at he
        rcases he with earlier | rfl
        · exact TcpLayerTopTimersTickReturnEnded.retEntries_quiet t fresh e earlier
        · trivial)
      (fun _ => Or.inr ⟨by
          show nextStart (endInc inc (retEntries t fresh) t).toConn = .listen
          rw [TcpLayerTopTimersTickReturnReads.endInc_eq]
          exact TcpLayerTopTimersTickShared.nextStart_toListenTimeout_listen
            (c := TcpLayerTopTimersTickReads.extendMany inc ((retEntries t fresh).map Ev.entry)) hnreop,
        by simp [retAll], hblocked⟩)
      hokE hre
    have hslotClosed : ∀ (cs1 : Nat → List (Inc Msg)) (l1 : List (CallsEv Msg)),
        SlotInv laws config key cs1 l1 s.clock (R.reports.pending || s.reports_owed)
          (R.retrans.negative_advice_owed || s.advice_owed) at_ row2 := fun cs1 l1 => by
      have hnow2 : row2.now.val ≤ s.clock.val := by
        rw [hrow2]; change ready.now.val ≤ s.clock.val; rw [rr.now, hnow]
      exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count
        (row0 := row) (row1 := row2) hS hft hrow2Closed hnow2
        (fun h0 => by rw [hrow2Rep]; exact (Bool.or_eq_false_iff.1 h0).1)
        (fun h0 => by
          have : row2.retrans.negative_advice_owed = R.retrans.negative_advice_owed := by rw [hrow2]
          rw [this]; exact (Bool.or_eq_false_iff.1 h0).1)
        hrow2Cold
        (by rw [hrow2]; exact congrArg (·.storage) rr.recv_buffer)
        (by rw [hrow2]; exact congrArg (·.storage) rr.send_buffer)
        (by rw [hrow2]; exact congrArg (·.rows) rr.early)
        (by rw [hrow2]; exact congrArg (·.rows) rr.sacked)
        (by rw [hrow2]; change RingWf (bufLaw laws) { ready.recv_buffer with start := 0#usize, len := 0#usize }; rw [rr.recv_buffer]; exact ringWf_cleared hS.slot_wf.recv_ring)
        (by rw [hrow2]; change RingWf (bufLaw laws) { ready.send_buffer with start := 0#usize, len := 0#usize }; rw [rr.send_buffer]; exact ringWf_cleared hS.slot_wf.send_ring)
        (by rw [hrow2]; unfold TcpLayerSackInv.SackBoardInv; dsimp only [R, listenOf, listenRow, clearLimitedTransmit]; rw [rr.sacked, rr.send]; exact hS.slot_wf.sack_board)
        (by rw [hrow2]; exact runsInv_cleared _ _ _ _)
        (by rw [hrow2]; exact congrArg (·.edge) rr.recv)
        (by rw [hrow2]; exact congrArg (·.next) rr.recv)
        (by rw [hrow2]; exact rr.ack_delay_ms)
        (by rw [hrow2]; exact Nat.zero_le _)
        (by rw [hrow2]; exact rr.keep_alive_ms)
        (by rw [hrow2]; exact rr.user_timeout_ms)
        (by rw [hrow2]; exact rr.idle)
        (by rw [hrow2]; exact congrArg (·.r2_syn_ms) rr.retrans)
        (by rw [hrow2]; exact rr.rtt_config)
        (by rw [hrow2]; rfl) (by rw [hrow2])
        (by rw [hrow2]; exact (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1)
        (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2])
    let suffix := retEvs at_ row now fresh
    have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (hdtw := fun _ _ hne _ => absurd hrow2Closed hne)
      (recordsFit := fun cs1 =>
        ClockInv mem laws config.receive_bytes key (raiseFlags R { s with rows := back2 (some row2) })
          (l ++ suffix) →
        HostQueueInv mem laws (raiseFlags R { s with rows := back2 (some row2) }) (l ++ suffix) →
        RowsInv mem laws config key (raiseFlags R { s with rows := back2 (some row2) }) cs1 (l ++ suffix) →
        OnTime (tcpHostForm config.receive_bytes key) l suffix now.val now.val)
      hRel hslot hup raiseFlags_ro raiseFlags_ao
      (by rw [hrow2]; exact hR_gen) (by rw [hrow2]; exact hR_ends)
      (by rw [hrow2]; exact hR_bound) (by rw [hrow2]; exact hR_reset)
      (ne_closed_of_ft hft) (Or.inr hrow2Closed) (fun h0 => absurd hrow2Closed h0)
      hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close hE) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared_of_close hE) hxopen
      (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
      (TcpLayerTopTimersTickReturnEvents.retEvs_prs (by simpa only [rowPendingReports, hrow2Rep] using hrpr))
      (by simpa only [rowPendingReports, hrow2Rep] using hpend)
      hR hRows oldNotBefore oldDue (by
        intro _
        refine ⟨TcpLayerTopTimersTickReads.csAppend cs nm pre inc ((retAll t fresh).map Ev.entry),
          endInc inc (retEntries t fresh) t,
          (by rw [toHostLog_append, hhost]; exact hR'),
          (fun n hn => by simp only [TcpLayerTopTimersTickReads.csAppend]; exact ite_eq_right hn),
          (fun c hc => ?_),
          hfE.1, hfE.2.1, hfE.2.2,
          (by rw [hup.clock]; exact hslotClosed _ _),
          (fun _ => hclE),
          (fun h0 => absurd hrow2Closed h0), ?_⟩
        · have hc' : c ∈ pre ++ [TcpLayerTopTimersTickReads.extendMany inc ((retAll t fresh).map Ev.entry)] := by
            simpa [TcpLayerTopTimersTickReads.csAppend, nm] using hc
          simp only [List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hc | rfl
          · left; rw [hcs, List.dropLast_concat]; exact hc
          · right
            rw [TcpLayerTopTimersTickReturnReads.endInc_eq]
            simp [retAll, TcpLayerTopTimersTickReads.extendMany, TcpLayerTopRecoverable.extendLast,
              List.append_assoc]
        · intro hclk' hq' hrows'
          have hact0 : ActiveRowInc mem laws s cs l at_ row inc := ⟨hslot, ne_closed_of_ft hft, hlast, hm⟩
          have hnames : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
            intro n hn
            rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
            rcases hn with hn | hn
            · exact hn
            · rw [TcpLayerTopTimersTickFrameLog.names_conns hn]; exact hnm
          have hback : ∀ j r' c, ActiveRowInc mem laws
              (raiseFlags R { s with rows := back2 (some row2) })
              (TcpLayerTopTimersTickReads.csAppend cs nm pre inc ((retAll t fresh).map Ev.entry))
              (l ++ suffix) j r' c →
              j ≠ at_ ∧ slotRecordId j r' ≠ nm ∧ ActiveRowInc mem laws s cs l j r' c := by
            intro j r' c ha
            rcases (slot_cases hup hslot j r').1 ha.1 with ⟨rfl, rfl⟩ | ⟨hj, hs⟩
            · exact False.elim (ha.2.1 hrow2Closed)
            · have hid : slotRecordId j r' ≠ nm := fun heq =>
                hj (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
              have hlast' : (cs (slotRecordId j r')).getLast? = some c := by
                simpa only [TcpLayerTopTimersTickReads.csAppend, ite_eq_right hid] using ha.2.2.1
              exact ⟨hj, hid, hs, ha.2.1, hlast',
                TcpLayerTopTimersTickNow.rmi_last_of_slot
                  (slotInv_of_invs hci hRel.host_queue hRows oldNotBefore oldDue hs) ha.2.1 hlast'⟩
          exact (TcpLayerTopTimersTickCloseLog.onTime_of_closeEvs
            (inc' := TcpLayerTopTimersTickReads.extendMany inc ((retAll t fresh).map Ev.entry))
            (pre := pre) hci hR hRows hclk' hq' (by rw [toHostLog_append, hhost]; exact hR') hrows'
            (by rw [hnow]) (by rw [hup.clock, hnow]) hact0 hcs
            (by simp only [TcpLayerTopTimersTickReads.csAppend, nm, ↓reduceIte])
            (fun n hn => by simp only [TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn)
            hnames rfl (fun j r' c ha => Or.inr (hback j r' c ha)) rfl hE (proj_retAll t fresh)
            (by rw [TcpLayerTopTimersTickReads.proto_extendMany,
              TcpLayerTopTimersTickCloseInc.entries_map_entry])).2)
    obtain ⟨hRelPost, cs', hR', hRows', hnb', hdue', hother, hfit⟩ := framed
    have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
    have hownEs : ∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e :=
      fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
    have htimed := hfit hRelPost.clock_inv hRelPost.host_queue hRows'
    have keep := keep_pair_of_gone (closed := true) hslot
      ⟨suffix, hRelPost, hatNow, hownEs, hframe, fun hn _ => (hn hwake).elim,
        row2, hslot', ⟨fun _ => hrow2Closed, fun _ => rfl⟩, Or.inr (Or.inl hrow2Closed)⟩
      ⟨suffix, hRelPost, hatNow, hownEs, cs', hR', hRows', hnb', hdue', hother, htimed⟩
      (fun r hr => by rw [slot_eq hr hslot', hrow2Closed]; exact id)
    exact ⟨keep.1, keep.2, .closed hslot' hrow2Closed⟩
  · rw [settle_listen_keep_spec laws _ at_ R hslot0 hconf, bind_ok] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 → r2.state = .Listen →
        row.ends.local_port = r2.ends.local_port →
        bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false := by
      intro j r2 hj hslot2 hst2 hp2'
      by_contra hnot
      apply hconf
      rw [hR_lp, hR_bound]
      refine ⟨j, r2, hj, (slot_cases hup0 hslot j r2).2 (Or.inr ⟨hj, hslot2⟩), hst2, hp2'.symm, ?_⟩
      obtain ⟨b, hb⟩ := TcpLayerTopHandshakeSynRecvSettle.bounds_overlap_ok row.bound r2.bound
      cases b with
      | true => exact (TcpLayerTopHandshakeSynRecvSettle.bounds_overlap_symm row.bound r2.bound).symm.trans hb
      | false =>
        exfalso
        exact hnot ⟨hb, (TcpLayerTopHandshakeSynRecvSettle.bounds_overlap_symm row.bound r2.bound).symm.trans hb⟩
    have hv0 := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _ htr0.2.2.2.2.1
    have hloc := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hm hst hop htwFalse net
      (entries inc.log) (List.Sublist.refl _) (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace htr0)
    have hokN := TcpLayerTopTimersTickReturnListenLog.incOk_listenAfter
      (tcpLocalConfigOf config.receive_bytes) key net hm hst hop htwFalse hnet rfl hv0 hloc
    have hfN := TcpLayerTopTimersTickReturnListenLog.incFacts_listenAfter hm hst hop htwFalse
    have hprotoN : (listenAfter inc).proto = [] := by
      show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
      rw [List.append_nil]; exact hprojlc
    have hre0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc]) := by
      have h0 := (hR.1 nm hnm).2.2.2.1; rw [hcs] at h0; exact h0
    have hre := TcpLayerTopHandshakeSynRecvEndNextListenSlot.incReopens_end_next inc
      (endInc inc (retEntries t fresh) t) (listenAfter inc) pre hre0 (hm.syn_recv_not_resumed hst)
      rfl (by simp [listenAfter]) (fun _ _ h0 => absurd h0 hnreop)
    have notBlocked := TcpLayerTopHandshakeSynRecvListenRules.not_blocked_of_rows hR hRows hslot
      hst hlisten haw_l
    have htcb : ∀ q, q ∈ (stateOf (pre ++ [endInc inc (retEntries t fresh) t, listenAfter inc])
        (TcpLayerTopRecoverable.total pre + inc.own.length + (retEntries t fresh).length + 1)
        (awaitsAt nm (toHostLog l))).tcbs →
        q ∈ (stateOf (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length)
          (awaitsAt nm (toHostLog l))).tcbs := by
      intro q hq; exfalso
      unfold stateOf at hq; rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hq
      dsimp only at hq
      have hp0 : proj (entries (listenAfter inc).carried) = [] := hprojlc
      have hl0 : listens (listenAfter inc).carried = true := hlistens
      have he0 : ended ([] : List Event) = false := rfl
      have hph0 : phase (listenAfter inc).agreed [] = .start := rfl
      rw [hp0, he0, hph0, hl0] at hq
      cases haw0 : awaitsAt nm (toHostLog l) <;> simp [haw0] at hq
    have hR' := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate
      (c_new := listenAfter inc) hR hnm hcs (hm.pair_eq hft) (retEntries t fresh) hhost_t
      (retEntries_time t fresh) (retEntries_quiet t fresh) rfl rfl (by rw [hprotoN]; rfl)
      (TcpLayerTopTimersTickReturnListenLog.follows_listenAfter _ inc t fresh hnreop hph)
      (by simp [listenAfter]) (fun _ aw haw hb => notBlocked ⟨aw, haw, hb⟩)
      (fun w hw hb => notBlocked ⟨w, TcpLayerTopTimersTickShared.stateOf_listening_eq hw, hb⟩)
      htcb hokE hokN hre
    have hmI := TcpLayerTopTimersTickCalmIdle.rmi_idle_kept
      (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
      (Nat.le_refl _) (fun _ => Nat.le_trans b21 hle) hready.idle
    have hnames' : nm ∈ names (toHostLog (l ++ retEvs at_ row now fresh)) := by
      rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append]
      exact List.mem_append_left _ hnm
    have hawait' : awaitsAt nm (toHostLog (l ++ retEvs at_ row now fresh)) =
        some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
      rw [toHostLog_append, hhost, awaitsAt_append_conns nm nm _ _ hxopen]; exact haw_l
    have hmRowI := TcpLayerTopTimersTickReturnListenLog.listenRow_r1_match hmI
      (by rw [(idleKept_fields hready.idle).state]; exact hst)
      (by obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; exact hop)
      (by obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; exact htwFalse)
      rs cm hnames' (by
        obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; exact hawait')
      (tcpLocalConfigOf config.receive_bytes) key net rfl hv0
      (by obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; exact hloc)
    have hmR : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ retEvs at_ row now fresh) nm R
        (listenAfter inc) := rmi_listenOf_ready hready hmRowI
    let endedRecord := endInc inc (retEntries t fresh) t
    let records := csEnd cs nm pre endedRecord [listenAfter inc]
    let suffix := retEvs at_ row now fresh
    have hlastN : (records nm).getLast? = some (listenAfter inc) := by simp [records, csEnd]
    have framed := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records
      (cs' := records) (ie := endedRecord) (cn := listenAfter inc)
      (hdtw := fun _ _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb)
      hRel hR hRows oldNotBefore oldDue
      hslot hup0 raiseFlags_ro raiseFlags_ao hR_gen hR_ends hR_bound hR_reset hst (Or.inl rfl)
      (fun _ j r2 hj hslot2 hst2 hp2' => by
        rw [hR_lp] at hp2'; rw [hR_bound]; exact hlisten j r2 hj hslot2 hst2 hp2')
      (fun _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb)
      hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close hE) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared_of_close hE) hxopen
      (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
      (TcpLayerTopTimersTickReturnEvents.retEvs_prs hrpr) hpend (by
        refine ⟨by rw [toHostLog_append, hhost]; exact hR',
          fun n hn => by change (if n = nm then _ else cs n) = cs n; exact ite_eq_right hn,
          fun c hc => ?_, hfE, hfN, ?_, hclE, fun _ => hmR, fun h0 => by cases h0⟩
        · have hc' : c ∈ pre ++ [endedRecord, listenAfter inc] := by
            simpa [records, endedRecord, csEnd, nm] using hc
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with hc | rfl | rfl
          · left; rw [hcs, List.dropLast_concat]; exact hc
          · right; left; rfl
          · right; right; rfl
        · exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow
            (X := { (clearLimitedTransmit ready) with
              incarnation.retrans := { ready.retrans with
                retransmissions := rtoExpiryCount ready, r1_advised := true,
                negative_advice_owed := true },
              reports := r1Reports ready, incarnation.cold_mask := cm }) hS hst ⟨hrs1, hrs2⟩
            rr.generation rr.reset
            ((TcpLayerTopTimersTickReturnRows.r1Reports_close ready).trans
              (congrArg (·.close) rr.reports))
            rr.recv rr.send rr.recv_buffer rr.send_buffer rr.early rr.sacked
            (congrArg (·.r2_syn_ms) rr.retrans)
            rr.ack_delay_ms rr.keep_alive_ms rr.user_timeout_ms rr.idle rr.rtt_config
            (by change ready.now.val ≤ s.clock.val; rw [rr.now, hnow])
            (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
            (fun h0 => by simp [raiseFlags, R, listenOf, listenRow] at h0)
            hcold hlastN hmR)
    have postReads := framed.2.1
    have postRows := framed.2.2.1
    have otherRecords := framed.2.2.2.2.2
    have namesKept : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
      intro n named
      rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
      rcases named with old | added
      · exact old
      · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added; exact hm.in_names
    have temporal : OnTime (tcpHostForm config.receive_bytes key) l suffix t t := by
      intro recoverable
      have clockBound : s.clock.val ≤ t := by rw [hnow]
      obtain ⟨oldDeadlines, _, oldFresh⟩ :=
        TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
          hRel.clock_inv hR hRows clockBound recoverable
      have oldActive : ActiveRowInc mem laws s cs l at_ row inc :=
        ⟨hslot, ne_closed_of_ft hft, hlast, hm⟩
      have endProto : endedRecord.proto = inc.proto ++ [.closed t .toListenTimeout] :=
        proto_endInc inc t (proj_retEntries t fresh)
      have timedEnded : AckDeadlinesOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto ∧
          FinishedAckOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto := by
        change AckDeadlinesOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto ∧
          FinishedAckOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto
        rw [endProto]
        apply TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t
          (oldDeadlines nm hm.in_names inc hmem) (oldFresh at_ row inc oldActive)
        · intro e member rx eq; obtain rfl := List.mem_singleton.mp member; cases eq
        · intro e member; obtain rfl := List.mem_singleton.mp member; rfl
        · simp
        · rw [← endProto]; exact hclE.1
      have emptyTimed : AckDeadlinesOkCalls (l ++ suffix) nm (listenAfter inc).agreed (listenAfter inc).proto ∧
          FinishedAckOkCalls (l ++ suffix) nm (listenAfter inc).agreed (listenAfter inc).proto := by
        rw [hprotoN]; exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
      refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
        hRel.clock_inv hR hRows framed.1.clock_inv framed.1.host_queue postReads postRows
        (fun e member => List.mem_append_left _ member) hlat.le ?_ ?_ ?_
        framed.1.kept.allowed.2.2.2.2.1
      · rw [← framed.1.clock_inv.clock_eq]; exact clockBound
      · intro j actual current active
        rcases (slot_cases hup0 hslot j actual).mp active.1 with ⟨rfl, rfl⟩ | ⟨other, _⟩
        · right
          have empty := (active.2.2.2.listen_sync rfl).2.2.1
          rw [empty]; exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
        · left
          have different : slotRecordId j actual ≠ nm :=
            fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
          exact ⟨otherRecords _ different, namesKept _ active.2.2.2.in_names⟩
      · intro n named current member notOwned
        have ended := (postRows.closed_inc_ended n named current member notOwned).1
        have oldNotOwned : ¬ ActiveRowOwns mem laws s l n current := by
          rintro ⟨j, actual, _, _, _, matched⟩; rw [matched.not_ended] at ended; cases ended
        by_cases same : n = nm
        · subst n
          have casesCurrent : current ∈ pre ++ [endedRecord, listenAfter inc] := by
            simpa only [records, csEnd, ↓reduceIte] using member
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at casesCurrent
          rcases casesCurrent with old | rfl | rfl
          · left; exact ⟨hm.in_names, by rw [hcs]; simp [old], oldNotOwned⟩
          · right; exact timedEnded
          · right; exact emptyTimed
        · left; exact ⟨namesKept n named, by rw [← otherRecords n same]; exact member, oldNotOwned⟩
    have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
    have hownEs : ∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e :=
      fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
    have hslot' : SlotSome mem (raiseFlags R { s with rows := back (some R) }) at_ R := hslot0
    have keep := keep_pair_of_gone (closed := false) hslot
      ⟨suffix, framed.1, hatNow, hownEs, hframe, fun hn _ => (hn hwake).elim,
        R, hslot', ⟨(fun h0 => by cases h0), (fun h0 => by cases h0)⟩, Or.inr (Or.inr ⟨hst, Or.inl rfl⟩)⟩
      ⟨suffix, framed.1, hatNow, hownEs, records, postReads, postRows,
        framed.2.2.2.1, framed.2.2.2.2.1, otherRecords, temporal⟩
      (fun r hr => by rw [slot_eq hr hslot', show R.state = .Listen from rfl]; exact id)
    exact ⟨keep.1, keep.2, .listen hslot' rfl rr.now
      TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.2 hR_lp hR_bound hop htwFalse⟩

end UnifiedBranches

end TcpLayerTopTimersTickDeferredReceipt
