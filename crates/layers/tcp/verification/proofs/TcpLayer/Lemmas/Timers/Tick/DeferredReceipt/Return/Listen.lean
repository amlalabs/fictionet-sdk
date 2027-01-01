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
import TcpLayer.Lemmas.Row.Recovery.Waits
import TcpLayer.Lemmas.Timers.Tick.Row.Unexpired
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import TcpLayer.Effect.Arrive.ReturnsToListen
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
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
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
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail tick_ack_cases)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)
open TcpLayerTopTimersTickCloseRel (closeEntries closeEntries_close proj_closeEntries
  tick_close_rel_of_cs)
open TcpLayerTopTimersTickCloseSlot (slotInv_closed)
open TcpLayerTopTimersTickCloseRow (tick_premises bumped_le coldRx_close_row
  runsInv_cleared)
open TcpLayerTopTimersTickCloseR2Row (idle_kept_shape coldMaskSound_r2_cleared
  coldMaskSound_clearLimitedTransmit tick_tail_closed)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)
open TcpLayerTopTimersTickReturnListenStep (listenOf passiveReturnAbandon retListenEvs
  return_listen_trace_with_abandoned)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row ended_of_nextStart_listen)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred
  DeferredDeadlineDue backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
  karn_sync_backoff)
open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section UnifiedBranches

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Helper: `RowMatchesInc` of `listenOf ready rs cm` equals `listenOf rowI rs cm` since
`Listen` has no four-tuple (so `.ecnState` and `.timersRetransmit` are vacuous). -/
private theorem rmi_listenOf_ready
    {l' : List (CallsEv Msg)} {nm : Nat} {row rowI ready : conn.Conn Bf Rn}
    {now : U64} {rs : conn.ReopenState} {cm : U8} {d : Inc Msg}
    (hready : DeferredReady row rowI ready now)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm (listenOf rowI rs cm) d) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm (listenOf ready rs cm) d := by
  rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩
  · exact hm
  · refine rowMatchesInc_row_step hm [.ecnState] ?_ ?_
    · intro part hnot
      cases part <;>
        first
        | exact False.elim (hnot (by decide))
        | exact ⟨rfl, id⟩
        | simp only [Part.Same, listenOf, listenRow, clearLimitedTransmit, TcpLayerTier1.releasedEcn,
            TcpLayerUser.connSynTimestampOffer, and_self, le_refl]
    frame_rest
    case ecn_sync => exact fun h => False.elim h

/-- Branch B (R2 return to `LISTEN`): handles a passive `SYN-RECEIVED` row with a
waiting deferred SYN-ACK whose R2 timer expires; the row returns to `LISTEN`. -/
theorem deferred_return_listen_branch
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hback : TcpLayerReturnsToListen.returnsToListen row = true)
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (idle : IdleNoClose row now)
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
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key cookieKey deviceMtu s s' cs l h at_ row now ∧
    DeferredR2Installed mem s' at_ row now closed := by
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h0; cases h0
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hop : row.opened = conn.Opened.Passive :=
    ((TcpLayerReturnsToListen.returnsToListen_iff row).mp hback).1
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hr2Ready : R2Hit ready now := (r2Hit_ready_iff hready).mpr hr2
  have hr1Ready : R1Hit ready now := r1Hit_of_r2Hit hr2Ready
  have rr := readyRowFields_of hready
  have hlistenSpec := (hR2 hr2Ready).1
  have hla := hlistenSpec ⟨rr.state.trans hst, (TcpLayerReturnsToListen.returnsToListen_congr rr.opened
    (congrArg (fun send : conn.Sending => send.fin) rr.send)).trans hback⟩
  rw [ite_conn_left _ _ ?hr1] at hla
  case hr1 => exact hr1Ready
  obtain ⟨rs, hla', hrs1, hrs2⟩ := TcpLayerTopHandshakeSynRecvClassifyAck.passive_back_to_listen_row_spec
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
      (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_TX_eq]; decide)
      (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_RX_eq]; decide) rfl
      (fun cold => coldTx_mono cold fun clear => { clear with window := fun _ => .inr (.inl rfl), early := rfl })
      (fun ha hr => coldRx_close_row (row := opened) hr rfl rfl (Nat.le_refl _) hrs1
        (by rw [ha]; rfl) rfl rfl rfl rfl)
  set nm := slotRecordId at_ row
  set p := endsToPair row.ends
  set t := now.val
  set fresh := r1Fresh row
  have hfreshReady : r1Fresh ready = fresh := by
    unfold r1Fresh; rw [rr.retrans, rr.settings]; rfl
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = t := by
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
  obtain ⟨hrec, horig, finPast⟩ := hinputs at_ row hslot inc hlast
  have hlc := hm.syn_recv_listen_carried hst hop
  dsimp only at hlc
  obtain ⟨hnreop, hlistens, _, hprojlc, haw_l, _, _⟩ := hlc
  have hph : phase inc.agreed inc.proto ≠ .start := by rw [hm.phase_eq]; simp [rowPhase, hst]
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  obtain ⟨o, ho, _, clock, _, _⟩ := horig.origin_shape hft huna hdef
  obtain ⟨hoseq, hprobeSome, hr2Shape⟩ :=
    deferred_r2_meta_helpers hm hft hntw hiss huna hdef horig htr0 ho hr2 armed
  have relisten : relistens inc.agreed inc.proto = true :=
    (relistens_of_row hm hst (hRel.no_wire_close_entries hR hm hmem)).trans hback
  have waits := hrec.waits hm hft (hF hft) finPast htr0
  have unexpired := TcpLayerTopTimersTickRow.unexpired_at_retransmit hS hm hft hntw waits
    (hRel.no_wire_close_entries hR hm hmem)
    idle.1 idle.2.1 ⟨hret, hretFar⟩
  have hcond := deferred_r2ToListen_cond hm hst relisten
    hiss huna hdef hS.retrans_limits_wf hrec horig htr0 (clock ▸ TcpLayerTopTimersRtoRfc.deferred_origin_time_le htimes o ho)
    (hps.imp id (fun h0 => h0.trans hle)) hret unexpired
    (waits.expiry armed _ htimes hret) hr2 armed
  have hsplit : entries inc.log ++ retAll t fresh =
      entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen := by
    unfold retAll retEntries timerCloseEntries
    cases fresh <;> simp [List.append_assoc]
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 inc.agreed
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
      relisten
  obtain ⟨htr', hno', _, _⟩ := by
    have hr := deferred_r2_prefix_and_close_rfc _ _ _ _ _ _ (entries inc.log)
      inc.start.isReopened t fresh .r2ToListen (Or.inr rfl) o heo ho hprobeSome hr2Shape
      htr0 hm.no_pending_obl htimes hm.no_abort_call hvalid hcond
      (fun _ => by
        rw [hoseq]
        exact deferred_r1_of_r2 hm hft (by rw [hst]; nofun) hiss huna hdef hrec horig htr0
          (open_of_relistens hm hft hiss huna htr0 relisten) hr2)
    simpa only [← hsplit] using hr
  have sendMax : row.send.max.val ≤ row.send.iss.val + 1 := by
    have hissEq := (hS.syn_una_iss_sync hft).1 (Or.inr hst)
    rw [← huna, hissEq]
    omega
  have htrAb := return_listen_trace_with_abandoned hm hst sendMax htimes htr' hno'
  obtain ⟨hokE, hclE, hfE⟩ := TcpLayerTopTimersTickReturnEnded.ended_record_listen (config := config)
    (p := p) hR hnm hcs (hRows.reopen_no_syn_data _ hnm) (hRows.listen_start_clean _ hnm)
    (hRows.all_syns_ws _ hnm inc hmem) hm.not_ended hlat hhost_t hnet htrAb.1 htrAb.2
    (fun _ => TcpLayerTopTimersTickReturnListenLog.startClean_endIncListen inc t fresh
      (passiveReturnAbandon row) hph hprojlc)
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now R := by
    unfold TickRun; rw [ite_eq_left (Or.inl hwake), output_tick_bumped]; exact hrun
  have hframe := TcpLayerTopTimersTickRelOut.tick_frame_of_run (laws := laws) hmut hTR htick
  rw [tick_row_for_take_spec mem s at_ now row R back hmut hTR] at htick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
  have hup0 := slotUpdate_raise (laws := laws) (row1 := R) hmut
  have hslot0 : SlotSome mem { s with rows := back (some R) } at_ R :=
    (slot_cases hup0 hslot at_ R).2 (Or.inl ⟨rfl, rfl⟩)
  have hR_lp : R.ends.local_port = row.ends.local_port := congrArg (·.local_port) rr.ends
  have hR_bound : R.bound = row.bound := rr.bound
  have hR_gen : R.generation = row.generation := rr.generation
  have hR_ends : R.ends = row.ends := rr.ends
  have hR_reset : R.reset = row.reset := rr.reset
  have hE := TcpLayerTopTimersTickReturnEnded.retListenAll_close t fresh (passiveReturnAbandon row)
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
  obtain ⟨prs0, hprs0, hnd0, hp2, hmatch0⟩ := hRel.host_queue.pending_reports_match
  have hpend : R.reports.pending = true ↔ rowPendingReports R ≠ [] :=
    TcpLayerTopTimersTickReturnEvents.pending_r1_abandoned (A := ready) (B := R) rfl
      (by simpa only [rowPendingReports, rr.reports] using hp2 at_ row hslot)
  have hretPrs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ retListenEvs at_ row now fresh) = some prs' ∧
        prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports R)) := by
    intro prs hprs hnd hmem'
    obtain rfl : prs = prs0 := Option.some.inj (hprs.symm.trans hprs0)
    have built := TcpLayerTopTimersTickReturnEvents.retListenEvs_prs (row0 := ready)
      (row1 := R) (nm := nm) (p := p) (t := t) rfl prs hprs hnd
      (TcpLayerTopCloseReports.noDupSlot_of_pending_match hnd0 hmatch0)
      (by simpa only [rowPendingReports, rr.reports] using hmem')
    simpa only [retListenEvs, passiveReturnAbandon, hfreshReady, rr.reports, rr.send_buffer, nm, p, t] using built
  have hv0 := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _ htr0.2.2.2.2.1
  have hloc := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hm hst hop net
    (entries inc.log) (List.Sublist.refl _) (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace htr0)
  have hokN := TcpLayerTopTimersTickReturnListenLog.incOk_listenAfter
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net hm hst hop hnet rfl hv0 hloc
  have hfN := TcpLayerTopTimersTickReturnListenLog.incFacts_listenAfter hm hst hop
  have hprotoN : (listenAfter inc).proto = [] := by
    show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
    rw [List.append_nil]; exact hprojlc
  let endedRecord := TcpLayerTopTimersTickReturnEnded.endIncListen inc t fresh (passiveReturnAbandon row)
  have hre0 : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 (pre ++ [inc]) := by
    have h0 := (hR.1 nm hnm).2.2.2.1; rw [hcs] at h0; exact h0
  have hre := TcpLayerTopHandshakeSynRecvEndNextListenSlot.incReopens_end_next inc
    endedRecord (listenAfter inc) pre hre0 (hm.syn_recv_not_resumed hst)
    rfl (by simp [listenAfter]) (fun _ _ h0 => absurd h0 hnreop)
  let Esplit : List (Entry Msg) := match passiveReturnAbandon row with
    | none => retEntries t fresh
    | some _ => retAll t fresh
  let lastEntry : Entry Msg := match passiveReturnAbandon row with
    | none => closedTL t
    | some n => .report t (.abandoned n)
  have splitEq : Esplit ++ [lastEntry] =
      TcpLayerTopTimersTickReturnEnded.retListenAll t fresh (passiveReturnAbandon row) := by
    cases hab : passiveReturnAbandon row <;>
      simp [Esplit, lastEntry, hab, TcpLayerTopTimersTickReturnEnded.retListenAll, retAll]
  have endSplitEq : TcpLayerTopTimersTickReturnReads.endIncWith inc Esplit lastEntry = endedRecord := by
    unfold TcpLayerTopTimersTickReturnReads.endIncWith endedRecord
      TcpLayerTopTimersTickReturnEnded.endIncListen
    rw [splitEq]
  have ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉
      TcpLayerTopTimersTickReturnEnded.retListenAll t fresh (passiveReturnAbandon row) := by
    apply TcpLayerTopTimersTickCloseLog.no_handoff_of_close_projection
      (t := t) (cause := .toListenTimeout) _ (by decide)
    cases fresh <;> cases passiveReturnAbandon row <;> rfl
  have htcb : ∀ q, q ∈ (stateOf (pre ++ [TcpLayerTopTimersTickReturnReads.endIncWith inc Esplit lastEntry, listenAfter inc])
      (TcpLayerTopRecoverable.total pre + inc.own.length + Esplit.length + 1)
      (awaitsAt nm (toHostLog l))).tcbs →
      q ∈ (stateOf (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length)
        (awaitsAt nm (toHostLog l))).tcbs := by
    intro q hq; exfalso
    have cur := TcpLayerTopTimersTickShared.current_reincarnate_new
      (TcpLayerTopTimersTickReads.extendMany inc (Esplit.map Ev.entry)) (listenAfter inc)
      (.entry lastEntry) pre
    have endEq : TcpLayerTopTimersTickReturnReads.endIncWith inc Esplit lastEntry =
        TcpLayerTopRecoverable.extendLast
          (TcpLayerTopTimersTickReads.extendMany inc (Esplit.map Ev.entry)) (.entry lastEntry) := by
      simp [TcpLayerTopTimersTickReturnReads.endIncWith, TcpLayerTopTimersTickReads.extendMany,
        TcpLayerTopRecoverable.extendLast, List.append_assoc]
    rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, ← endEq,
      ← Nat.add_assoc (TcpLayerTopRecoverable.total pre) inc.own.length Esplit.length] at cur
    unfold stateOf at hq; rw [cur] at hq; dsimp only at hq
    have hp0 : proj (entries (listenAfter inc).carried) = [] := hprojlc
    have hl0 : listens (listenAfter inc).carried = true := hlistens
    have he0 : ended ([] : List Event) = false := rfl
    have hph0 : phase (listenAfter inc).agreed [] = .start := rfl
    rw [hp0, he0, hph0, hl0] at hq
    cases haw0 : awaitsAt nm (toHostLog l) <;> simp [haw0] at hq
  have hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l ++ ((TcpLayerTopTimersTickReturnEnded.retListenAll t fresh
        (passiveReturnAbandon row)).map (TcpLayerTopTimersTickReads.tickTag p)).map (HostEv.conn nm))
      (csEnd cs nm pre endedRecord [listenAfter inc]) (tcpCookieTags cookieKey) := by
    have quietAll : ∀ e ∈ Esplit ++ [lastEntry], TcpLayerTopTimersTickReads.QuietEntry e := by
      intro e he
      rw [splitEq] at he
      rcases List.mem_append.mp he with old | extra
      · rcases List.mem_append.mp old with preE | cl
        · exact TcpLayerTopTimersTickReturnEnded.retEntries_quiet t fresh e preE
        · rw [List.mem_singleton] at cl; subst e; trivial
      · cases hAb : passiveReturnAbandon row with
        | none => simp [hAb] at extra
        | some n => simp [hAb] at extra; subst e; trivial
    have timeAll : ∀ e ∈ Esplit ++ [lastEntry], e.time = t := by
      intro e he
      rw [splitEq] at he
      exact TcpLayerTopTimersTickCloseLog.closeEntry_time (hE e he)
    have built := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate_quiet
      (c_new := listenAfter inc) hR hnm hcs (hm.pair_eq hft) Esplit lastEntry hhost_t timeAll
      quietAll rfl rfl (by rw [hprotoN]; rfl)
      (endSplitEq.symm ▸ TcpLayerTopTimersTickReturnListenLog.follows_listenAfter_listen _ inc t fresh
        (passiveReturnAbandon row) hph)
      (fun _ => rfl) htcb hRows.handOffs_complete
      (by rw [splitEq]; exact ordinary)
      (by rw [endSplitEq]; exact hokE) hokN (endSplitEq.symm ▸ hre)
    simpa only [splitEq, endSplitEq] using built
  have hmI := TcpLayerTopTimersTickCalmIdle.rmi_idle_kept
    (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
    rfl (fun _ => Nat.le_trans b21 hle)
        (fun off => ((oldNotBefore.idle_deadlines_exact at_ row hslot).2.2.1 off).1)
        (fun on => ((oldNotBefore.idle_deadlines_exact at_ row hslot).2.2.2.1 on).1) hready.idle
  have hnames' : nm ∈ names (toHostLog (l ++ retListenEvs at_ row now fresh)) := by
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ hnm
  have hawait' : awaitsAt nm (toHostLog (l ++ retListenEvs at_ row now fresh)) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
    rw [toHostLog_append, hhost, awaitsAt_append_conns nm nm _ _ hxopen]; exact haw_l
  have hmRowI := TcpLayerTopTimersTickReturnListenLog.listenRow_r1_match hmI
    (by rw [(idleKept_fields hready.idle).state]; exact hst)
    (by obtain ⟨_, _, _, _, _, -, rfl⟩ := idleKept_eq hready.idle; exact hop)
    rs cm hnames' (by
      obtain ⟨_, _, _, _, _, -, rfl⟩ := idleKept_eq hready.idle; exact hawait')
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net rfl hv0
    (by obtain ⟨_, _, _, _, _, -, rfl⟩ := idleKept_eq hready.idle; exact hloc)
  have hmR : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ retListenEvs at_ row now fresh) nm R
      (listenAfter inc) := rmi_listenOf_ready hready hmRowI
  let records := csEnd cs nm pre endedRecord [listenAfter inc]
  let suffix := retListenEvs at_ row now fresh
  have hlastN : (records nm).getLast? = some (listenAfter inc) := by simp [records, csEnd]
  have endProto : endedRecord.proto = inc.proto ++ [.closed t .toListenTimeout] :=
    TcpLayerTopTimersTickReturnEnded.proto_endIncListen inc t fresh (passiveReturnAbandon row)
  have framed := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records
    (hplaces := (rfl : _ = TcpLayerTopStart.placesOf laws ready).trans
      (by simp only [TcpLayerTopStart.placesOf, rr.recv_buffer, rr.send_buffer, rr.early, rr.sacked]))
    (cs' := records) (ie := endedRecord) (cn := listenAfter inc)
    (unanswered := (TcpLayerTopTimersTickCloseLog.closeEvs_resets fun e member =>
      TcpLayerTopTimersTickCloseLog.closeEntry_unanswered (hE e member)).unanswered)
    (paws := have used := hRows.paws_used.of_last hnm hcs; ⟨used, used⟩)
    (sends := ⟨by
        rw [endProto]
        exact (hRows.sends_covered.of_last hnm hcs).append_quiet (es := [.closed t .toListenTimeout]),
      by rw [hprotoN]; exact TcpProtoSpec.HostCalls.SendsCover.nil⟩)
    (firsts := ⟨by
        rw [endProto]
        exact (hRows.first_values.of_last hnm hcs).sends,
      by rw [hprotoN]; exact .nil⟩)
    (timer := .of_no_text (by cases fresh <;> cases passiveReturnAbandon row <;> rfl) hft
      (by cases fresh <;> cases passiveReturnAbandon row <;> rfl))
    (hdtw := fun _ _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb)
    hRel hR hRows oldNotBefore oldDue
    hslot hup0 raiseFlags_ro raiseFlags_ao hR_gen hR_ends hR_bound hR_reset hst (Or.inl rfl)
    (fun _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb)
    hhost (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged_of_close hE) hxopen
    (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
    hretPrs hpend (by
      apply TcpLayerTopTimersTickFrameRe.ReincarnationHistory.of_extension
        (events := (TcpLayerTopTimersTickReturnEnded.retListenAll t fresh
          (passiveReturnAbandon row)).map Ev.entry) (rest := [listenAfter inc]) hR hnm hcs
      · simp [records, csEnd, endedRecord, TcpLayerTopTimersTickReturnEnded.endIncListen]
      · intro n hn
        simp [records, csEnd, hn]
      · have ne : TcpLayerTopTimersTickReturnEnded.retListenAll t fresh (passiveReturnAbandon row) ≠ [] := by
          rw [← splitEq]
          simp
        simpa using ne
      · exact hclE.1
      · intro n x u member
        rw [hhost] at member
        obtain ⟨tag, htag, eq⟩ := List.mem_map.mp member
        obtain ⟨rfl, rfl⟩ := HostEv.conn.inj eq
        obtain ⟨entry, present, rfl⟩ := List.mem_map.mp htag
        intro e
        have eq : entry = .wire (.closed u .handOff) := Ev.entry.inj e
        exact ordinary u (eq ▸ present)) (by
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
            reports := TcpLayerPassiveBackToListen.abandonedReports (r1Reports ready)
              (UScalar.cast .U64 ready.send_buffer.len),
            incarnation.cold_mask := cm }) hS hst hrs1
          rr.generation rr.reset
          (((TcpLayerPassiveBackToListen.abandonedReports_kept _ _).1.trans
            (TcpLayerTopTimersTickReturnRows.r1Reports_close ready)).trans
            (congrArg (·.close) rr.reports))
          rr.recv rr.send rr.recv_buffer rr.send_buffer rr.early rr.sacked
          (congrArg (·.r2_syn_ms) rr.retrans)
          rr.ack_delay_ms rr.keep_alive_ms rr.user_timeout_ms rr.idle rr.rtt_config rr.next_rtt_config
          (by change ready.now.val ≤ s.clock.val; rw [rr.now, hnow])
          (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
          (fun h0 => by simp [raiseFlags, R, listenOf, listenRow] at h0)
          hcold hlastN hmR
          (congrArg (·.keep_alive_intvl_ms) rr.settings)
          (congrArg (·.keep_alive_probes) rr.settings)
          (congrArg (·.iw_sent) rr.send_cold))
  have postReads := framed.2.1
  have postRows := framed.2.2.1
  have otherRecords := framed.2.2.2.2.2
  have namesKept : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
    intro n named
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
    rcases named with old | added
    · exact old
    · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added; exact hm.in_names
  have temporal : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l suffix t t := by
    intro recoverable
    have clockBound : s.clock.val ≤ t := by rw [hnow]
    obtain ⟨oldDeadlines, _, oldFresh⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
        hRel.clock_inv hR hRows clockBound recoverable
    have oldActive : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
      ⟨hslot, ne_closed_of_ft hft, hlast, hm⟩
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
      framed.1.kept.allowed.2.2.2.2.2.2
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
      have oldNotOwned : ¬ ActiveRowOwns deviceMtu mem laws s l n current := by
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
  have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) htime
  have hownEs : ∀ e ∈ suffix, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
  have hslot' : SlotSome mem (raiseFlags R { s with rows := back (some R) }) at_ R := hslot0
  have keep := keep_pair_of_gone (closed := false) hslot
    ⟨suffix, framed.1, hatNow, hownEs, hframe, fun hn _ => (hn hwake).elim,
      R, hslot', ⟨(fun h0 => by cases h0), (fun h0 => by cases h0)⟩, Or.inr (Or.inr ⟨hst, rfl, TcpLayerTopTimersTickReturnListenStep.retListenEvs_timeout at_ row now fresh⟩)⟩
    ⟨suffix, .of_slot hslot' (fun _ => TcpLayerTopTimersTickReturnListenStep.retListenEvs_timeout at_ row now fresh),
      framed.1, hatNow, timerMade_of_closeEvs hownEs, records, postReads, postRows,
      framed.2.2.2.1, framed.2.2.2.2.1,
      ⟨otherRecords, fun r hr => .of_listen (by rw [slot_eq hr hslot']; rfl)⟩, temporal⟩
    (fun r hr => by rw [slot_eq hr hslot', show R.state = .Listen from rfl]; exact id)
  exact ⟨keep.1, keep.2, .listen hslot' rfl rr.now
    TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.2 hR_lp hR_bound hop hrs1⟩

end UnifiedBranches

end TcpLayerTopTimersTickDeferredReceipt
