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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Recoverable.Host.Lists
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
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Row.Recovery.ProbeTimer
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Due
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Shape
import TcpLayer.Lemmas.Timers.Tick.Probe.ClosedTrace
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Alive.UserTimeoutAfterExpiry
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersTickDeferredReceipt: the R2 abort branch -/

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
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs)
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

/-- Below R2, both retries of a put-off SYN or SYN,ACK leave the row's segments and
what its user timeout reads as they were, and arm the retransmission timer anew. -/
theorem deferred_retry_waiting_fields {config : RowPlaces}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (clock : now = clk)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (retry : TickDeferredDue row now ∨
      (TickHeldDeferred row now ∧ DeferredDeadlineDue row now))
    (notR2 : ¬ RtoR2Hit row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    row1.now = now ∧ row1.send = row.send ∧ row1.ends = row.ends ∧
    TcpEffect.TimeoutReadsKept row row1 now.val ∧
    ¬ (row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val) := by
  have step :=
    retry.elim (fun unheld => tick_deferred_unheld_shape inv clock unheld run)
      (fun held => tick_deferred_heldExpiry_shape inv clock held run)
  obtain ⟨four, _, noFlight, _, ready, rowRto, main, _, _, _, _, prepared, timeout, _, _, _, settled, probe⟩ := step
  have due := retry.elim (·.retransmit_due) (·.1.1.retransmit_due)
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises inv four prepared
  obtain ⟨out, evaluated, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  have same : rowRto = out := ok_inj (timeout.symm.trans evaluated)
  subst rowRto
  have fields := readyRowFields_of prepared
  have empty : ready.send.max = ready.send.una := by rw [fields.send, noFlight]
  rcases backoff (fun hit => notR2 ((r2Hit_ready_iff prepared).mp hit)) with
    ⟨_, waiting⟩ | ⟨notEmpty, _⟩
  · classical
    let r1Hit : Prop := R1Hit ready now
    let marked : conn.Conn Bf Rn :=
      if r1Hit then
        { clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) with
          incarnation.cold_mask := if ready.retrans.r1_advised then (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask
            else (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { ready.retrans with
            retransmissions := rtoExpiryCount ready, r1_advised := true, negative_advice_owed := true },
          reports := r1Reports ready }
      else
        { clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) with
          incarnation.retrans := { ready.retrans with retransmissions := rtoExpiryCount ready } }
    have markedBackoff : TcpLayerTopTimersTickRto.WaitingBackoff
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        marked out now := by
      have ite_conn_left_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
          P → @ite _ P inst a b = a := fun _ _ _ h => ite_eq_left h
      have ite_conn_right_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
          ¬ P → @ite _ P inst a b = b := fun _ _ _ h => ite_eq_right h
      by_cases h1 : r1Hit
      · simp only [marked, h1, ↓reduceIte]
        have h1' := h1; unfold r1Hit R1Hit at h1'; dsimp only at h1'
        rw [ite_conn_left_any _ _ _ h1'] at waiting
        exact waiting
      · simp only [marked, h1, ↓reduceIte]
        have h1' := h1; unfold r1Hit R1Hit at h1'; dsimp only at h1'
        rw [ite_conn_right_any _ _ _ h1'] at waiting
        exact waiting
    obtain ⟨rtt, deadline, _, _, positive, _, _, armed, result⟩ := markedBackoff
    have markedFields : marked.now = now ∧ marked.send = row.send ∧ marked.ends = row.ends ∧
        TcpEffect.userTimeoutReads marked = TcpEffect.userTimeoutReads row ∧
        marked.incarnation.idle = row.incarnation.idle ∧
        marked.retrans.retransmissions = rtoExpiryCount row := by
      have reads : TcpEffect.userTimeoutReads ready = TcpEffect.userTimeoutReads row := by
        unfold TcpEffect.userTimeoutReads
        rw [show ready.incarnation.state = _ from fields.state, show ready.incarnation.opened = _ from fields.opened,
          show ready.incarnation.send = _ from fields.send,
          show ready.incarnation.probe_answered = _ from fields.probe_answered,
          show ready.incarnation.retrans = _ from fields.retrans, fields.settings]
      by_cases hit : r1Hit <;> simp only [marked, hit, ↓reduceIte] <;>
        exact ⟨fields.now, fields.send, fields.ends, reads, fields.idle, rtoExpiryCount_ready prepared⟩
    obtain ⟨now', send', ends', reads', idle', count'⟩ := markedFields
    have back : marked.send.next.val ≤ marked.send.una.val := by
      have flight := (inv.slot_wf.connected four).next_le_max
      rw [send', noFlight]
      exact flight
    have counted := count' ▸ TcpLayerTopTimersTickRto.rtoExpiryCount_same_or_next row
    have later : ¬ (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val) := by rw [armed]; omega
    have unacked : marked.send.una.val ≤ marked.send.iss.val := by
      rw [send']
      exact Nat.le_of_eq (congrArg UScalar.val ((inv.syn_una_iss_sync four).1 opening))
    have quiet : TcpEffect.probing main = false := by
      rw [settled]
      rcases result with ⟨_, value⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, value⟩ <;> rw [value] <;>
        exact TcpEffect.probing_of_una_le_iss unacked
    rw [probe.eq_main_of_quiet quiet, settled]
    rcases result with ⟨_, value⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, value⟩ <;> rw [value] <;>
      exact ⟨now', send', ends', ⟨reads', idle', fun half on =>
        .inr ⟨due, counted, TcpEffect.resendLeft_false back (TcpEffect.backoffColdMask_clear half on)⟩⟩, later⟩
  · exact (notEmpty empty).elim

/-- Branch C (R2 abort close): handles deferred SYN, open-window data, and ZWP when
`RtoR2Hit` fires and the row is not a `SYN-RECEIVED` return to `LISTEN` or `TIME-WAIT`. -/
theorem deferred_r2_abort_branch
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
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
    (hnsr : ¬ (row.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen row = true))
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key cookieKey deviceMtu s s' cs l h at_ row now ∧
    DeferredR2Installed mem s' at_ row now closed := by
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hr2Ready : R2Hit ready now := (r2Hit_ready_iff hready).mpr hr2
  have rr := readyRowFields_of hready
  have hnsrReady : ¬ (ready.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen ready = true) := by
    have backSame : TcpLayerReturnsToListen.returnsToListen ready =
        TcpLayerReturnsToListen.returnsToListen row := by
      unfold TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
        TcpLayerReturnsToListen.noFin
      rw [show ready.incarnation.opened = row.incarnation.opened from rr.opened,
        show ready.incarnation.send = row.incarnation.send from rr.send]
    rw [rr.state, backSame]; exact hnsr
  obtain ⟨_, habort⟩ := hR2 hr2Ready
  obtain ⟨rs, hrs, hrow2⟩ := habort hnsrReady
  obtain ⟨rs0, hrs0, _, hftw0⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
  obtain rfl : rs = rs0 := hrs.symm.trans hrs0
  have hpersIte : (if (rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val) ∧ True
      then persist = seq.FAR else persist = rowRto.timers.persist) := by
    have hptFar : rowRto.timers.persist = seq.FAR := by
      rw [hrow2]; exact TcpLayerTopTimersTickCloseSlot.timers_none.2.1
    have hnot : ¬ ((rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val) ∧ True) := by
      rw [hptFar]; exact fun h0 => Nat.lt_irrefl _ h0.1.2
    rw [ite_eq_right hnot]
    rcases hpers with rfl | rfl
    · exact hptFar.symm
    · rfl
  have htail := tick_tail_closed (row2 := rowRto) (by rw [hrow2]) hack hpersIte hw
  rw [htail] at hafter
  rw [ite_conn_left _ _ ?hr1] at hrow2
  case hr1 => exact r1Hit_of_r2Hit hr2Ready
  have hrowF := hafter.trans hrow2
  let cleared := clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)
  have hcm : ColdMaskSound cleared := coldMaskSound_clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) hready.cold_sound
  have hcold : ColdMaskSound row1 := coldMaskSound_r2_cleared hcm
    (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))
    (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_TX_eq]; decide)
    (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_RX_eq]; decide)
    (by rw [hrowF])
    (fun cold => coldTx_mono cold fun clear => by
      rw [hrowF]; exact { clear with window := fun _ => .inl rfl, early := rfl, sacked := rfl })
    (fun ha hc => coldRx_close_row (row := cleared) (row1 := row1) hc (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF]; simp [cleared]) (by rw [hrowF]; exact hftw0)
      (by rw [hrowF]; exact ha.symm) (by rw [hrowF]) (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF]))
  have hclk : row1.now.val ≤ s.clock.val := by rw [hrowF, rr.now, hnow]
  let fresh : Bool := match row.retrans.r1_advised, row.settings.reports with
    | false, conn.ReportSwitch.On => true | _, _ => false
  let entriesC : List (Entry Msg) := closeEntries now.val true fresh true .timeout .aborted
  let es : List (CallsEv Msg) := entriesC.map (closeEv (slotRecordId at_ row) (endsToPair row.ends))
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hE := closeEntries_close now.val true fresh true .timeout .aborted
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := slotRecordId at_ row) (p := endsToPair row.ends) hE
  have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = now.val := by
    rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val := by
    rw [← hnow]; exact hci.host_time_le
  have hnone : row.reports.close = .None := hS.live_no_close_report hlive
  have hcr : TcpLayerTopTimersTickCloseRel.CloseReportOf conn.CloseReport.Aborted .aborted :=
    Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hrpr := TcpLayerTopTimersTickCloseRel.rowPendingReports_closed (row := row) (row1 := row1)
    (fresh := fresh) hcr hnone
    (by rw [hrowF])
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        dsimp only [fresh]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> simp)
  have hprs := closeEvs_prs (row0 := row) (row1 := row1) (l := l)
    (TcpLayerTopTimersTickCloseRel.pendingReportsFrom_closeEntries (slotRecordId at_ row)
      (endsToPair row.ends) now.val true fresh true .timeout .aborted)
    (TcpLayerTopTimersTickCloseRel.closeReport_slot hcr)
    (TcpLayerTopTimersTickCloseRel.closeReport_not_live hcr hnone)
    (TcpLayerTopTimersTickCloseRel.closeReport_ne_r1 hcr) hrpr
  have hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [] :=
    ⟨fun _ => List.ne_nil_of_mem ((hrpr .aborted).2 (Or.inl rfl)), fun _ => by rw [hrowF]⟩
  have hstClosed : row1.state = .Closed := by rw [hrowF]
  have hslot1 : ∀ (cs1 : Nat → List (Inc Msg)) (l1 : List (CallsEv Msg)),
      SlotInv laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu cs1 l1 s.clock (row1.reports.pending || s.reports_owed)
        (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1 := fun cs1 l1 =>
    slotInv_closed (row0 := row) (row1 := row1) hS hft hstClosed hclk
      (fun h0 => (Bool.or_eq_false_iff.1 h0).1) (fun h0 => (Bool.or_eq_false_iff.1 h0).1)
      hcold
      (by rw [hrowF]; exact congrArg (·.storage) rr.recv_buffer)
      (by rw [hrowF]; exact congrArg (·.storage) rr.send_buffer)
      (by rw [hrowF]; exact congrArg (·.rows) rr.early)
      (by rw [hrowF]; exact congrArg (·.rows) rr.sacked)
      (by rw [hrowF, rr.recv_buffer]; exact hS.slot_wf.recv_ring)
      (by rw [hrowF, rr.send_buffer]; exact hS.slot_wf.send_ring.cleared)
      (by rw [hrowF]; exact runsInv_cleared _ _ _ _)
      (by rw [hrowF]; exact runsInv_cleared _ _ _ _)
      (by rw [hrowF]; exact congrArg (·.edge) rr.recv)
      (by rw [hrowF]; exact congrArg (·.next) rr.recv)
      (by rw [hrowF]; exact rr.ack_delay_ms)
      (by rw [hrowF]; exact rr.challenge)
      (by rw [hrowF]; exact congrArg (·.challenge_limit) rr.settings)
      (by rw [hrowF]; exact rr.keep_alive_ms)
      (by rw [hrowF]; exact rr.user_timeout_ms)
      (by rw [hrowF]; exact rr.idle)
      (by rw [hrowF]; exact congrArg (·.r2_syn_ms) rr.retrans)
      (by rw [hrowF]; exact rr.rtt_config)
      (by rw [hrowF]; exact rr.next_rtt_config)
      (by rw [hrowF]; rfl) (by rw [hrowF])
      (by rw [hrowF]; exact (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1)
      (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF])
      (by rw [hrowF]; exact congrArg (·.keep_alive_intvl_ms) rr.settings)
      (by rw [hrowF]; exact congrArg (·.keep_alive_probes) rr.settings)
      (by
        rw [hrowF]
        exact (show _ = TcpEffect.flightCleared ready.flight from rfl).trans
          (congrArg TcpEffect.flightCleared rr.flight))
      (hfin_none := by rw [hrowF])
      (hiss_kept := by rw [hrowF]; exact congrArg (·.iss) rr.send)
      (hinitial := by
        rw [hrowF]
        exact hS.slot_wf.initial_none.of_frame (congrArg (·.iss) rr.send) (congrArg (·.iw_sent) rr.send_cold)
          (congrArg (·.max.val) rr.send).ge)
      (hhandoff := by rw [hrowF]) (hempty := by rw [hrowF])
      (recv_size := by rw [hrowF]; exact congrArg (·.size) rr.recv_buffer)
      (send_size := by rw [hrowF]; exact congrArg (·.size) rr.send_buffer)
      (orphaned := fun gone => by rw [hrowF]; exact rr.orphaned.trans gone)
  have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
    (hplaces := by rw [hrowF]; simp only [TcpLayerTopStart.placesOf, rr.recv_buffer, rr.send_buffer, rr.early, rr.sacked])
    (timer := .of_no_text (by cases fresh <;> rfl) hft (by cases fresh <;> rfl))
    (quiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _)
    (callQuiet := fun e he => CallsEv.callQuiet_of_above_nil (hsilent e he).2.1)
    (resets := TcpLayerTopTimersTickCloseLog.closeEvs_resets fun e member => TcpLayerTopTimersTickCloseLog.closeEntry_unanswered (hE e member))
    (stillReopen := fun live => (live hstClosed).elim)
    (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff
      (TcpLayerTopTimersTickCloseLog.no_handoff_of_close_projection
        (proj_closeEntries now.val true fresh true .timeout .aborted) (by decide)))
    (way := TcpLayerTopTimersTickCloseLog.closeEvs_oneWay (by
      rw [proj_closeEntries now.val true fresh true .timeout .aborted]; exact Or.inl rfl))
    (hdtw := fun _ _ hne _ => absurd hstClosed hne)
    (recordsFit := fun cs1 =>
      (ClockInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) →
      HostQueueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) (l ++ es) →
      RowsInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) }) cs1 (l ++ es) →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val) ∧
      RowEnd (bufLaw laws) row1 (cs1 (slotRecordId at_ row1)))
    hRel hslot hup raiseFlags_ro raiseFlags_ao (by rw [hrowF]; exact rr.generation)
    (by rw [hrowF]; exact rr.ends)
    (Or.inl (by rw [hrowF]; exact rr.reset)) hlive (Or.inr hstClosed)
    (fun h0 => absurd hstClosed h0) hhost
    (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged_of_close hE) hxopen
    (by rw [hnow]; exact hxtime) (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept hsilent) (by rw [hnow]; exact htime) (fun _ => howed) hprs hpend'
    hR hRows oldNotBefore oldDue (by
      intro hold
      have hft4 := hold.slot_wf.connected
      obtain ⟨_, hiss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hus, _, _, _, _,
        _, _, hps, inc, hlast, hrmi, _⟩ := hft4 hft
      obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
      have hnm := hrmi.in_names
      have hmem : inc ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
      obtain ⟨net, hnet, _, htr0⟩ := (hR.1 _ hnm).2.2.2.2.2.2.2.2 inc hmem
      have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
      obtain ⟨hrec, horig, finPast⟩ := hinputs at_ row hslot inc hlast
      have hrnow := hold.row_now_le; rw [hnow] at hrnow
      have hprobeLe : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val :=
        hps.imp id (fun h0 => h0.trans hrnow)
      have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
        TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hrmi hft hiss huna
      obtain ⟨o, ho, _, clock, _, _⟩ := horig.origin_shape hft huna hdef
      obtain ⟨hoseq, hprobeSome, hr2Shape⟩ :=
        deferred_r2_meta_helpers hrmi hft hntw hiss huna hdef horig htr0 ho hr2 armed
      have hnot_rel : relistens inc.agreed inc.proto = false := by
        cases hst : row.state with
        | SynReceived =>
          have hrl := TcpLayerTopInv.relistens_of_row hrmi hst
            (TcpLayerTopNoWireClose.no_wire_close_of_hostReads hR hRel.only_logged hrmi.in_names hmem)
          rw [hrl]
          cases hretl : TcpLayerReturnsToListen.returnsToListen row with
          | false => rfl
          | true => exact absurd ⟨hst, hretl⟩ hnsr
        | Closed | Listen | SynSent | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hph : phase inc.agreed inc.proto = rowPhase row := hrmi.phase_eq
          unfold relistens; rw [hph]; unfold rowPhase; rw [hst]; split_ifs <;> rfl
      have waits := hrec.waits hrmi hft (hS.slot_wf.connected hft) finPast htr0
      have unexpired := TcpLayerTopTimersTickRow.unexpired_at_retransmit hS hrmi hft hntw waits (hRel.no_wire_close_entries hR hrmi hmem)
        idle.1 idle.2.1 ⟨hret, hretFar⟩
      have hvalid : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 inc.agreed
          (proj (entries inc.log) ++ [.closed now.val .timeout]) := by
        refine validTraceUntimed_snoc_closed _ _ _ _ _ inc.proto _ .timeout htr0.2.2.2.2.1
          (fun ev hev => by
            obtain ⟨y, hy, hyt⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries inc.log) ev hev
            rw [← hyt]; exact htimes y hy)
          hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort
          (fun hla hfin => by
            have hst := hrmi.state_sync hft
            rw [hst.2.2.1] at hla; rw [hst.2.2.2] at hfin
            cases hst' : row.state <;> simp [hst'] at hla hfin)
          (fun htw _ => by
            have hst := hrmi.state_sync hft
            rw [hst.1] at htw
            cases hst' : row.state <;> simp [hst'] at htw
            exact (hntw hst').elim)
          (by
            show timeWait inc.agreed inc.proto = false
            have hst := hrmi.state_sync hft
            rw [hst.1]
            cases hst' : row.state <;> simp [hst']
            exact hntw hst')
      obtain ⟨htr', hno', hret', hact'⟩ :
          EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig inc.agreed
            (entries inc.log ++ entriesC) inc.start.isReopened _ _ (inc.own.any Ev.isRebuilt) ∧
          NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log ++ entriesC) inc.start.isReopened
            (inc.own.any Ev.isRebuilt) ∧
          RetransmittedOnExpiry inc.agreed (entries inc.log ++ entriesC) ∧
          ActiveOpenSentOk net inc.agreed (entries inc.log ++ entriesC) := by
        dsimp only [entriesC]
        rw [TcpLayerTopTimersTickCloseR2.closeEntries_r2]
        by_cases shut : row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64
        · -- The probes of a closed window reached R2.
          have begun : row.retrans.probe_since ≠ seq.FAR := (u64_lt_far_iff _).mp (by simpa [shut] using hr2.1)
          have shutLog := TcpLayerTopRowRecovery.shut_of_zeroWindow hrmi hft hntw hiss huna shut.1 shut.2
          have put := hrec.put_off_of_begun hrmi.window_probe_sync waits hft hntw shutLog hdef begun
          have probing := (TcpLayerTopRowRecovery.probing_of_put_off waits hntw put).1
          have closed := TcpEffect.zeroWindow_of_probing probing
          obtain ⟨el, elapsed, due⟩ := r2Due_iff row now
          have since : TcpLayerRetransmitTimeout.since row = row.retrans.probe_since := ite_eq_left closed
          obtain ⟨unanswered, three, f, first, late, threshold⟩ := TcpLayerTopTimersTickProbe.probeR2_of_row
            (hrmi.window_probe_sync.stall hft hntw shutLog) closed huna.symm hrmi.settings_sync.2.2.1 elapsed
            (since ▸ hprobeLe.resolve_left begun) (due.mpr hr2)
          exact TcpLayerTopTimersTickProbe.window_close_entries_ok _ _ _ _ inc.agreed _ _ now.val fresh
            (.inr ⟨rfl, put, hnot_rel, (fun i x m seen taken echo may fresh_ c record small quiet =>
              TcpLayerTopTimersTickEcnRfc.ecn_pacing_deadline hrmi hft hntw ⟨hret, hretFar⟩ i x m seen taken echo may
                fresh_ c record small quiet),
              waits.expiry armed _ htimes hret⟩)
            htr0 hrmi.no_pending_obl htimes hrmi.no_abort_call hvalid unexpired ((waits.window hntw).trans probing)
            unanswered three first late threshold
        · have hcond := deferred_r2_close_cond hrmi hft hntw hiss huna hdef hold.retrans_limits_wf hrec horig htr0
            (clock ▸ TcpLayerTopTimersRtoRfc.deferred_origin_time_le htimes o ho) hprobeLe hret unexpired
            (waits.expiry armed _ htimes hret) shut hr2 armed
            hnot_rel
          rw [← List.append_assoc]
          refine deferred_r2_prefix_and_close_rfc _ _ _ _ _ _ (entries inc.log)
            inc.start.isReopened now.val fresh .r2Timeout (Or.inl rfl) o heo ho hprobeSome hr2Shape
            htr0 hrmi.no_pending_obl htimes hrmi.no_abort_call ?_ hcond
            (fun _ => by rw [hoseq]; exact deferred_r1_of_r2 hrmi hft hntw hiss huna hdef hrec horig htr0 shut hr2)
          rw [List.append_assoc, TcpLayerTopDataRfc.proj_append, ← TcpLayerTopTimersTickCloseR2.closeEntries_r2,
            proj_closeEntries]
          exact hvalid
      obtain ⟨hR', hok', hcar', hls', hws'⟩ := TcpLayerTopTimersTickCloseInc.close_record
        (config := config) hR hnm hcs (hrmi.pair_eq hft) (hRows.reopen_no_syn_data _ hnm)
        (hRows.listen_start_clean _ hnm) (hRows.all_syns_ws _ hnm inc hmem) hrmi.not_ended
        hlat hhost_t hE (proj_closeEntries now.val true fresh true .timeout .aborted)
        (fun h0 => by cases h0) (fun _ h0 => by cases h0) hnet htr' hno' hret' hact' hRows.handOffs_complete (by decide)
      refine ⟨_, TcpLayerTopTimersTickReads.extendMany inc (entriesC.map Ev.entry), hR',
        fun n hn => by simp [TcpLayerTopTimersTickReads.csAppend, hn],
        ⟨pre, inc, hcs, by simp [TcpLayerTopTimersTickReads.csAppend]; rfl, rfl, rfl, rfl, rfl⟩, hcar', hls', hws', by rw [hup.clock]; exact hslot1 _ _,
        fun _ timed => ⟨hok'.1, hok'.2.1, timed hok'.1⟩, fun h0 => absurd hstClosed h0, ?_,
        TcpLayerTopTimersTickCloseRecords.rowEnd_of_closeEntries hR hRows hslot hft hcs hrmi hE
          (proj_closeEntries now.val true fresh true .timeout .aborted)
          (TcpLayerTopTimersTickCloseRecords.closeEntries_last now.val true fresh true .timeout .aborted)
          (by decide) (fun _ h0 => by cases h0)
          ⟨by rw [hrowF]; exact rr.recv_buffer, by rw [hrowF]; exact congrArg (·.fin) rr.recv,
            by rw [hrowF]; exact rr.orphaned, Or.inl ⟨by rw [hrowF], rfl⟩⟩
          (by rw [hrowF]; exact rr.generation)⟩
      · intro hclk' hq' hrows'
        have hact0 : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := ⟨hslot, hlive, hlast, hrmi⟩
        have hnames : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l) := by
          intro n hn
          rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
          rcases hn with hn | hn
          · exact hn
          · rw [TcpLayerTopTimersTickFrameLog.names_conns hn]; exact hnm
        have hback : ∀ j r' c, ActiveRowInc deviceMtu mem laws
            (raiseFlags row1 { s with rows := back (some row1) })
            (TcpLayerTopTimersTickReads.csAppend cs (slotRecordId at_ row) pre inc (entriesC.map Ev.entry))
            (l ++ es) j r' c →
            j ≠ at_ ∧ slotRecordId j r' ≠ slotRecordId at_ row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c := by
          intro j r' c ha
          rcases (slot_cases hup hslot j r').1 ha.1 with ⟨rfl, rfl⟩ | ⟨hj, hs⟩
          · exact False.elim (ha.2.1 hstClosed)
          · have hid : slotRecordId j r' ≠ slotRecordId at_ row := fun heq =>
              hj (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
            have hlast' : (cs (slotRecordId j r')).getLast? = some c := by
              simpa only [TcpLayerTopTimersTickReads.csAppend, ite_eq_right hid] using ha.2.2.1
            exact ⟨hj, hid, hs, ha.2.1, hlast',
              TcpLayerTopTimersTickNow.rmi_last_of_slot
                (slotInv_of_invs hci hRel.host_queue hRows oldNotBefore oldDue hs) ha.2.1 hlast'⟩
        exact (TcpLayerTopTimersTickCloseLog.onTime_of_closeEvs
          (inc' := TcpLayerTopTimersTickReads.extendMany inc (entriesC.map Ev.entry))
          (pre := pre) hci hR hRows hclk' hq' hR' hrows'
          (by rw [hnow]) (by rw [hup.clock, hnow]) hact0 hcs
          (by simp only [TcpLayerTopTimersTickReads.csAppend, ↓reduceIte]; rfl)
          (fun n hn => by simp only [TcpLayerTopTimersTickReads.csAppend, ite_eq_right hn])
          hnames rfl (fun j r' c ha => Or.inr (hback j r' c ha)) rfl hE
          (proj_closeEntries now.val true fresh true .timeout .aborted)
          (by rw [TcpLayerTopTimersTickReads.proto_extendMany,
            TcpLayerTopTimersTickCloseInc.entries_map_entry])).2)
  obtain ⟨hRelPost, cs', hR', hRows', hnb', hdue', hother, hfit⟩ := framed
  have hatNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es :=
    TcpLayerTopTimersTickShared.at_of_time_list _ htime
  have hownEs : ∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
  have htimed : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val :=
    hfit.1 hRelPost.clock_inv hRelPost.host_queue hRows'
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simp only [TickRun, Or.inl hwake, ↓reduceIte]
    rw [output_tick_bumped]; exact hrun
  have hout := tick_row_out_of_due hslot hmut (Or.inl hwake) hTR (Or.inr hstClosed)
    ⟨es, hRelPost, hatNow, hownEs⟩ htick
  rw [tick_row_for_take_spec mem s at_ now row row1 back hmut hTR] at htick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
  exact ⟨hout, keep_of_gone hslot hout
    ⟨es, .of_slot (slotSome_of_slotUpdate hup hslot) (fun listens => by cases hstClosed.symm.trans listens),
      hRelPost, hatNow, timerMade_of_closeEvs hownEs, cs', hR', hRows', hnb', hdue',
      ⟨hother, fun r hr => by rw [slot_after_update hup hr]; exact hfit.2⟩, htimed⟩
    (fun r hr => by rw [slot_after_update hup hr, hstClosed]; exact id),
    by
      rw [(stateClosed_iff _).mpr hstClosed]
      exact .closed (slotSome_of_slotUpdate hup hslot) hstClosed⟩

end UnifiedBranches

#print axioms deferred_retry_waiting_fields

end TcpLayerTopTimersTickDeferredReceipt
