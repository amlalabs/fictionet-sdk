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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2.Abort
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeSynRecvDuePlus: the unsent SYN-RECEIVED native ticks: quiet, ECN release, deferred retry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvDue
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

private theorem keepAlivesUnanswered_of_syn_not_acked (a : Agreed) (p : List Event)
    (hacked : (sndState a p).synAcked = false) :
    keepAlivesUnanswered a p = 0 := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p e ih =>
    have before : (sndState a p).synAcked = false := by
      cases h : (sndState a p).synAcked
      · rfl
      · rw [SendStream.sndState_synAcked_append a p [e] h] at hacked
        contradiction
    unfold keepAlivesUnanswered at ih ⊢
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, ih before]
    cases e <;> simp [keepAliveForm, before]

variable {M Bf Rn Rw Ow : Type}

/-- An unsent SYN-RECEIVED row has no outstanding send or unanswered keep-alive. -/
theorem synRecv_unsent_idle_far
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (atRow : SlotSome mem s slot row)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (state : row.state = .SynReceived) (empty : row.send.una = row.send.max) :
    row.user_timeout_at = seq.FAR ∧ row.timers.idle = seq.FAR := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have hp : phase inc.agreed inc.proto = .synReceived := by
    simpa only [rowPhase, state] using matched.phase_eq
  have peer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr inc.agreed inc.proto hp
  have hacked := synRecv_established_false matched state
  unfold established at hacked
  simp only [peer, Bool.true_and] at hacked
  have probes := (matched.alive_sync four).1
  rw [keepAlivesUnanswered_of_syn_not_acked _ _ hacked] at probes
  have hut : row.user_timeout_at = seq.FAR := by
    by_contra timeout
    rcases (nb.user_timeout_valid slot row atRow timeout).2.2 with sends | unanswered
    · rw [empty] at sends
      exact (Nat.lt_irrefl _) sends
    · omega
  obtain ⟨idle, _, off, on, -⟩ := nb.idle_deadlines_exact slot row atRow
  have hka : row.keep_alive_at.val = seq.FAR.val := by
    cases status : row.idle
    · rw [(off status).1]
    · rw [(on status).1]
      simp [keepAliveDeadline, state]
  refine ⟨hut, UScalar.eq_of_val_eq ?_⟩
  rw [idle, hka, hut, Nat.min_self]

private theorem synRecv_unsent_after_quiet_native_tick
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s0 cs l)
    (nb : NotBeforeInv deviceMtu mem laws s0 cs l) (due : DueInv deviceMtu mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row)
    (state : row.state = .SynReceived) (unsent : row.send.max = row.send.iss)
    (wakeDue : row.timers.wake.val ≤ s0.clock.val ∧ row.timers.wake.val < seq.FAR.val)
    (fields : ∀ {current : conn.Conn Bf Rn},
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock = ok current →
      current.state = .SynReceived ∧ current.now = s0.clock ∧
      current.send = row.send ∧ current.ends = row.ends ∧
      ¬ (current.timers.retransmit.val ≤ s0.clock.val ∧
        current.timers.retransmit.val < seq.FAR.val) ∧
      ¬ (current.timers.ack.val ≤ s0.clock.val ∧ current.timers.ack.val < seq.FAR.val) ∧
      ¬ (current.timers.persist.val ≤ s0.clock.val ∧ current.timers.persist.val < seq.FAR.val))
    (tick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after))
    (out : TickRowOut mem laws config key cookieKey deviceMtu s0 l h slot row s0.clock closed after)
    (rows' : RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ events))
    (nb' : NotBeforeInv deviceMtu mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s0.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = s0.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ s0.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due selected
  obtain ⟨row1, back, _, _, run, read, tick', direct⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock inv selected
      (Or.inl wakeDue)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (tick.symm.trans tick'))
  obtain ⟨state', now', send', ends', noRto, noAck, noPersist⟩ :=
    fields run
  obtain ⟨answer, installed⟩ := direct
  have keptOpen : closed = false := by rw [answer, state']; rfl
  obtain ⟨_, _, _, _, frame, _, current, occupied, _, _⟩ := out
  have eq : current = row1 := by
    obtain ⟨_, observed⟩ := laws.rows.2.1 s0.rows slot row back read row1
    obtain ⟨_, _, _, readCurrent⟩ := occupied
    rw [installed] at readCurrent
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) slot =
      ok (some current) at readCurrent
    rw [observed slot, ite_eq_left rfl] at readCurrent
    exact (Option.some.inj (ok_inj readCurrent)).symm
  subst current
  have four : HasFourTuple row.state := by rw [state]; trivial
  have four' : HasFourTuple row1.state := by rw [state']; trivial
  have noFlight : row1.send.una = row1.send.max := by
    rw [send', unsent]
    exact (inv.syn_una_iss_sync four).1 (.inr state)
  obtain ⟨_, _, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows' occupied four'
  have idle := (synRecv_unsent_idle_far nb' occupied matched state' noFlight).2
  obtain ⟨tw, far⟩ :=
    nb'.time_wait_only slot row1 occupied (by unfold ClosingTimerInactive; rw [state']; simp)
  have quiet := synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 occupied)
    (far_or_gt_of_not_due noRto) (far_or_gt_of_not_due noAck) tw
    (far_or_gt_of_not_due noPersist) (Or.inl idle)
  exact ⟨keptOpen, frame.clock, row1, occupied, state', now', send', ends', quiet, far⟩

/-- A selected pacing release before any retry keeps an unsent SYN-RECEIVED
row at the same tuple and leaves the arrival tick quiet. -/
theorem synRecv_unsent_after_ecn_release
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s0 cs l)
    (nb : NotBeforeInv deviceMtu mem laws s0 cs l) (due : DueInv deviceMtu mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row)
    (state : row.state = .SynReceived) (unsent : row.send.max = row.send.iss)
    (release : TickEcnRelease row s0.clock)
    (noRetry : row.retrans.first_handoff = .None ∨
      (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row s0.clock))
    (tick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after))
    (out : TickRowOut mem laws config key cookieKey deviceMtu s0 l h slot row s0.clock closed after)
    (rows' : RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ events))
    (nb' : NotBeforeInv deviceMtu mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s0.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = s0.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ s0.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  refine synRecv_unsent_after_quiet_native_tick rel rows nb due selected state unsent
    release.wake_due ?_ tick out rows' nb'
  intro current run
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due selected
  exact TcpLayerTopTimersTickEcnShape.synRecv_ecn_release_quiet_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    inv rfl release state noRetry run

/-- A deferred SYN-RECEIVED retry below R2 keeps the same unsent selected row
and leaves no second tick due at the arrival clock. -/
theorem synRecv_unsent_after_deferred_retry
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s0 cs l)
    (nb : NotBeforeInv deviceMtu mem laws s0 cs l) (due : DueInv deviceMtu mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row)
    (state : row.state = .SynReceived) (unsent : row.send.max = row.send.iss)
    (retry : TickDeferredDue row s0.clock ∨
      (TickHeldDeferred row s0.clock ∧ DeferredDeadlineDue row s0.clock))
    (notR2 : ¬ RtoR2Hit row s0.clock)
    (tick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after))
    (out : TickRowOut mem laws config key cookieKey deviceMtu s0 l h slot row s0.clock closed after)
    (rows' : RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ events))
    (nb' : NotBeforeInv deviceMtu mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s0.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = s0.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ s0.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  have wakeDue := retry.elim (fun unheld => unheld.wake_due) (fun held => held.1.1.wake_due)
  refine synRecv_unsent_after_quiet_native_tick rel rows nb due selected state unsent
    wakeDue ?_ tick out rows' nb'
  intro current run
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due selected
  exact TcpLayerTopTimersTickDeferredReceipt.synRecv_deferred_retry_waiting_fields
    inv rfl state retry notR2 run

theorem synRecv_unsent_deferred_retry_guard
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) (maxIss : row.send.max = row.send.iss)
    (wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (expiry :
      (row.ecn.timer_hold = false ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∨
      (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        DeferredDeadlineDue row eff ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val))
    (noTimeout : ¬ (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val)) :
    TickDeferredDue row eff ∨ (TickHeldDeferred row eff ∧ DeferredDeadlineDue row eff) := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have empty : row.send.una = row.send.max :=
    ((rows.syn_una_iss_sync slot row selected four).1 (Or.inr state)).trans maxIss.symm
  have noFlight : ¬ row.send.una.val < row.send.max.val := by
    rw [empty]
    exact Nat.lt_irrefl _
  have noTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row eff := by
    intro tw
    exact conn.State.noConfusion (state.symm.trans tw.1)
  have noOrphan : TcpEffect.isFinWait2Due row eff ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state (fun waiting => conn.State.noConfusion (state.symm.trans waiting))
  have noClose : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
    ⟨noTimeout, fun timeout => noFlight timeout.2.2.2.2.2.2.1,
      TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_slot_not_eligible notBefore selected
        (by simp [TcpEffect.KeepAliveEligible, show row.incarnation.state = .SynReceived from state])⟩
  rcases expiry with ⟨unheld, reached⟩ | ⟨held, marker, actualDue, reached⟩
  · exact .inl
      { time_wait_not_due := noTw, wake_due := ⟨wake.1, wake.2⟩, idle_kept := noClose,
        retransmit_due := reached, no_outstanding := noFlight, timer_unheld := unheld, orphan_not_due := noOrphan }
  · have release : TickEcnRelease row eff :=
      { time_wait_not_due := noTw, wake_due := ⟨wake.1, wake.2⟩, user_timeout_not_due := noTimeout,
        keep_alive_abort_not_due := noClose.2.2, retransmit_due := reached, no_outstanding := noFlight, timer_held := held, orphan_not_due := noOrphan }
    exact .inr ⟨⟨release, marker⟩, actualDue⟩

/-- The selected deferred retry receipts cover both expiry branches of an unsent
SYN-RECEIVED tick and retain the resulting records for the arrival. -/
theorem synRecv_unsent_deferred_retry_tick_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64} {closed : Bool}
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = eff) (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) (maxIss : row.send.max = row.send.iss)
    (wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (tick : Tcp.tick_row_for_take mem s slot eff = ok (closed, after))
    (expiry :
      (row.ecn.timer_hold = false ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∨
      (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        DeferredDeadlineDue row eff ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val))
    (noTimeout : ¬ (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val)) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h slot row eff closed after ∧
      ∃ es cs',
        TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h ∧
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws after cs' (l ++ es) ∧ DueInv deviceMtu mem laws after cs' (l ++ es) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val es ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es eff.val eff.val := by
  subst eff
  have receipt : TickRowOut mem laws config key cookieKey deviceMtu s l h slot row s.clock closed after ∧
      TcpLayerTopRowsInvPlusPrepare.TickRowRecordsPlus laws config key cookieKey deviceMtu after cs l h
        (slotRecordId slot row) s.clock := by
    rcases synRecv_unsent_deferred_retry_guard rows.1 nb selected state maxIss wake expiry noTimeout with
      unheld | held
    · exact deferred.unheld s after cs l h slot row closed rel reads rows nb due selected unheld tick
    · exact deferred.heldExpiry s after cs l h slot row closed rel reads rows nb due selected held tick
  obtain ⟨out, es, kept, atTime, _, cs', reads', rows', nb', due', _, onTime⟩ := receipt
  exact ⟨out, es, cs',
    ⟨kept.kept, kept.clock_inv, kept.host_queue, ⟨cs', reads', rows', nb', due'⟩,
      kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩, reads', rows', nb', due', atTime, onTime⟩

#print axioms synRecv_unsent_idle_far

#print axioms synRecv_unsent_after_ecn_release

#print axioms synRecv_unsent_after_deferred_retry

#print axioms synRecv_unsent_deferred_retry_tick_plus

end TcpLayerTopHandshakeSynRecvDuePlus
