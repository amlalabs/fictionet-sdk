import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Plan.PlanKeepAlive

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerHostWalks (walk)
open TcpLayerTopTimersWake (Hot planOf MinIn earliest_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersPlan (pull_ne_taken pull_clock_le)
open TcpLayerTopTimersWakeStep (isDefRow HotNonDefIn NonDefLeIn earliest_deferred_spec)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersTickSlot (ActiveAt SlotInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgress

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section WalkFacts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Clearing owes after the planner finds no output keeps the slot facts when
the outstanding reply and timer obligations have their own retained evidence. -/
theorem slotInv_planned_nothing
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (noReset : row.reset = .None)
    (nothing : planOf mem row = ok .Nothing)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val)
    (emptyTimeWait : ∀ inc, ActiveAt deviceMtu laws cs l i row inc → row.state = .TimeWait →
      row.send_buffer.len = 0#usize) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i { row with owes := false } := by
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i { row with owes := false } inc →
      ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have ackQuiet := plan_nothing_no_ack mem row nothing
  have synQuiet := plan_nothing_not_initial_syn mem row nothing
  have nextBounds : HasFourTuple row.state →
      row.send.una.val ≤ row.send.next.val ∧ row.send.next.val ≤ row.send.max.val := by
    intro four
    have bounds := h.slot_wf.connected
    obtain ⟨_, _, una, maximum, _⟩ := bounds four
    exact ⟨una, maximum⟩
  have nextUna : HasFourTuple row.state → row.send.una = row.send.max →
      row.send.next = row.send.una := by
    intro four same
    obtain ⟨lower, upper⟩ := nextBounds four
    rw [← same] at upper
    exact UScalar.eq_of_val_eq (Nat.le_antisymm upper lower)
  have deferredReady : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      RowReadyOrDeferred ({ row with owes := false } : conn.Conn Bf Rn) := Or.inr
  have retransmitProgress {inc : Inc Msg} (live : ActiveAt deviceMtu laws cs l i row inc)
      (four : HasFourTuple row.state) (outstanding : row.send.una.val < row.send.max.val) :
      RowReadyOrDeferred ({ row with owes := false } : conn.Conn Bf Rn) ∨
        row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock ({ row with owes := false } : conn.Conn Bf Rn) clk := by
    cases held : row.ecn.timer_hold
    · exact (rto four held outstanding).imp deferredReady (fun h => h.imp id Or.inl)
    · by_cases far : row.timers.retransmit = seq.FAR
      · have notTimeWait : row.state ≠ .TimeWait := fun tw =>
          (Nat.ne_of_lt outstanding) (congrArg UScalar.val (live.2.2.tw_una_max tw))
        exact Or.inr (Or.inr (Or.inr ⟨held, h.row_ecn_hold_clock four notTimeWait held far⟩))
      · exact Or.inr (Or.inl far)
  have persistProgress (inc : Inc Msg) (live : ActiveAt deviceMtu laws cs l i row inc)
      (four : HasFourTuple row.state) (same : row.send.next = row.send.una)
      (buffered : 0 < row.send_buffer.len.val) :
      RowReadyOrDeferred ({ row with owes := false } : conn.Conn Bf Rn) ∨
        row.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val := by
    by_cases tw : row.state = .TimeWait
    · rw [emptyTimeWait inc live tw] at buffered
      exact (Nat.lt_irrefl 0 buffered).elim
    · exact (plan_nothing_no_buffered mem h four tw nothing same buffered).elim
  refine
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      row_fresh_isn := h.row_fresh_isn
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      closed_fin_none := h.closed_fin_none
      iss_lt := h.iss_lt
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      next_rtt_default := h.next_rtt_default
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha => h.persist_floor inc (hback inc ha)
      persist_at_una := fun inc ha => h.persist_at_una inc (hback inc ha)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := by
        obtain ⟨i1, i2, i3, i4, i5⟩ := h.idle_deadlines_exact
        exact ⟨i1, i2, i3, i4, fun owed none => ⟨(i5 owed none).1, (i5 owed none).2.1, fun state =>
          (TcpLayerTopTimersPlan.keep_alive_owed_plan_not_nothing mem row _ nothing state owed none
            rfl).elim⟩⟩
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun inc ha owed =>
        (owed (plan_nothing_no_reply mem reads h (hback inc ha) nothing)).elim
      active_open_syn_due := fun _ _ hs hn => (synQuiet (Or.inl hs) hn).elim
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨closed, listen, syn, armed⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) hrx hn hno
        refine ⟨closed, listen, syn, ?_⟩
        rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
        · rw [ackQuiet closed listen syn] at ack
          cases ack
        · rw [ackQuiet closed listen syn] at ack
          cases ack
        · exact Or.inr (Or.inr timer)
      unacked_rto_armed := fun inc t0 ha ht0 => by
        have live := hback inc ha
        rcases Classical.em (row.state = .Listen) with listening | notListen
        · rw [(live.2.2.listen_sync listening).2.2.1] at ht0
          cases ht0
        have four : HasFourTuple row.state := by
          cases state : row.state <;>
            first | exact False.elim (live.1 state) | exact False.elim (notListen state) | trivial
        have outstanding := (h.unacked_rto_armed inc t0 live ht0).1
        exact ⟨outstanding, retransmitProgress live four outstanding⟩
      unacked_retransmit_armed := fun inc ha hlt => by
        have live := hback inc ha
        rcases h.unacked_retransmit_armed inc live hlt with a | b | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr d)
      zwp_armed := fun inc _ ha peer buffered => by
        have live := hback inc ha
        rcases Classical.em (row.state = .Listen) with listening | notListen
        · rw [(live.2.2.listen_sync listening).2.2.1] at peer
          cases peer
        have four : HasFourTuple row.state := by
          cases state : row.state <;>
            first | exact False.elim (live.1 state) | exact False.elim (notListen state) | trivial
        exact ⟨fun same => (persistProgress inc live four same.symm buffered).imp id (fun h => h.imp id (fun near => Or.inr (Or.inl near))),
          fun outstanding => retransmitProgress live four (Nat.lt_of_lt_of_le outstanding (nextBounds four).2)⟩
      fin_queued_progress := fun inc ha queued => by
        have live := hback inc ha
        by_cases listen : row.state = .Listen
        · cases (h.pre_sync_clean.2.1 listen).1.symm.trans queued
        have four : HasFourTuple row.state := by
          cases state : row.state <;>
            first | exact False.elim (live.1 state) | exact False.elim (listen state) | trivial
        by_cases outstanding : row.send.una.val < row.send.max.val
        · exact Or.inr (Or.inl outstanding)
        have same : row.send.una = row.send.max := UScalar.eq_of_val_eq
          (Nat.le_antisymm (Nat.le_trans (nextBounds four).1 (nextBounds four).2) (Nat.le_of_not_gt outstanding))
        -- Under the ECN hold the queued FIN waits for the retransmission timer
        -- (RFC 3168 section 6.1.2); the hold itself serves it.
        cases held : row.ecn.timer_hold
        case true => exact Or.inr (Or.inr (Or.inl (Or.inr held)))
        exact (plan_nothing_excludes_queued_fin mem h live queued same nothing).elim
      fin_queued_ready := fun inc ha queued same _ _ =>
        (plan_nothing_excludes_queued_fin mem h (hback inc ha) queued same nothing).elim
      text_kept := fun inc ha => by
        have live := hback inc ha
        by_cases four : HasFourTuple row.state
        · by_cases tw : row.state = .TimeWait
          · exact .of_empty (congrArg UScalar.val (emptyTimeWait inc live tw))
          · exact fun _ _ same buffered _ _ _ =>
              (plan_nothing_no_buffered mem h four tw nothing (nextUna four same) buffered).elim
        · exact .of_no_peer four
      unsent_progress := fun inc ha four _ buffered same =>
        (persistProgress inc (hback inc ha) four (nextUna four same) buffered).imp id
          QueuedOutputTimer.of_persist
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have h1 := h.slot_wf.recv_ring
  have h2 := h.slot_wf.send_ring
  have h3 := h.slot_wf.recv_storage
  have h4 := h.slot_wf.send_storage
  have h5 := h.slot_wf.early_rows
  have h6 := h.slot_wf.sacked_rows
  have h7 := h.slot_wf.sack_board
  have h8 := h.slot_wf.early_runs
  have h9 := h.slot_wf.ack_delay_le
  have h10 := h.slot_wf.challenge_le
  have h11 := h.slot_wf.keep_alive_ms_ok
  have h12 := h.slot_wf.user_timeout_ms_ok
  have h13 := h.slot_wf.idle_off_iff
  have closed := h.slot_wf.closed
  have listen := h.slot_wf.listener
  have bounds := h.slot_wf.connected
  refine { h.slot_wf with
      closed := fun hc => ⟨by rw [noReset], (closed hc).2⟩
      listener := ?_
      connected := ?_ }
  · intro state
    obtain ⟨wake, inc, last, matched, generation⟩ := listen state
    exact ⟨wake, inc, last, row_matches_clear_owes mem matched, generation⟩
  · intro four
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, last, matched, generation⟩ :=
      bounds four
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, last,
      row_matches_clear_owes mem matched, generation⟩

#print axioms slotInv_planned_nothing

/-- At an unchanged host clock, the actual Nothing writeback uses the
existing slot frame and keeps the protocol and layer histories. -/
theorem offer_tail_planned_nothing_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (clock : effNow s now = s.clock)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (atTime : row.now = effNow s now)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok .Nothing)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val) :
    let after := { s with rows := back (some { row with owes := false }) }
    offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (none, after) ∧
    TcpTopRel mem laws config key cookieKey deviceMtu after l h ∧
    RowsInv mem laws config key cookieKey deviceMtu after cs l ∧
    NotBeforeInv deviceMtu mem laws after cs l ∧ DueInv deviceMtu mem laws after cs l ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l []
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  dsimp only
  have update := offer_slot_update mem (laws := laws) (row := { row with owes := false }) mutable
  obtain ⟨relation', rows', notBefore', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records relation reads rows notBefore due slot update
      (fun yes => yes) (fun yes => yes) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ matched => row_matches_clear_owes mem matched)
      (fun invariant => slotInv_planned_nothing mem reads invariant noReset nothing rto
        (fun _ active tw => (TcpLayerTopCloseArriveCommon.timeWait_send_clean
          reads rows notBefore ⟨slot, active⟩ tw).2.2.1))
  refine ⟨?_, relation', rows', notBefore', due', ?_, ?_⟩
  · have run := offer_tail_planned_nothing mem now (s := s) (at_ := i) (back := back)
      owes noReset atTime seated nothing
    rw [clock] at run
    exact run
  · intro _ member
    cases member
  · intro recoverable
    simpa only [List.append_nil] using recoverable

#print axioms offer_tail_planned_nothing_records

/-- A non-due row preparing fresh output or an ACK updates its clock and
keeps the current connection history until the selected segment goes. -/
theorem offer_fresh_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := effNow s now } = ok false)
    (plan : output.Plan) (planned : planOf mem { row with now := effNow s now } = ok (.Segment plan))
    (noRestart : NoIdlePlanRestart mem { row with now := effNow s now } (effNow s now) plan)
    (fresh : plan.seq < row.send.max →
      ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false)
    (built : output.Built) (len : Usize)
    (encoded : output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := effNow s now } plan = ok (some built))
    (length : output.Built.length built = ok len) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    let nextRow : conn.Conn Bf Rn := { row with now := effNow s now }
    let after : Tcp M Bf Rn Rw Ow := { s with
      rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after) ∧
    TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) h ∧
    SlotSome mem after i nextRow ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r es nextRow after
  have clock : row.now.val ≤ (effNow s now).val := by
    have prior := relation.clock_inv.row_now_le i row slot
    rw [effNow_val]
    exact prior.trans (Nat.le_max_right _ _)
  have planRun :=
    (TcpEffect.plan_row_moved clock).trans
      (plan_row_fresh mem nextRow s.key s.built (effNow s now) plan built rfl seated planned noRestart fresh encoded)
  have run : Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after) :=
    offer_fresh_native mem now mutable notDue owes noReset planRun length
  obtain ⟨steppedRel, atClock, timely⟩ := TcpLayerTopTimersReset.step_clock_rel now relation
  have sameRows : (stepped s now).rows = s.rows := by
    unfold stepped
    split <;> rfl
  have slotAtClock : SlotSome mem (stepped s now) i row := by
    unfold SlotSome
    rw [sameRows]
    exact slot
  have mutableAtClock : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      (stepped s now).rows i = ok (some row, back) := by rwa [sameRows]
  obtain ⟨sameCount, readBack⟩ :=
    laws.rows.2.1 (stepped s now).rows i row back mutableAtClock nextRow
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
    refine { clock := (stepped_clock s now).symm
             owed := ?_, owed_start := ?_, owed_len := ?_, key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_
             deferred_mask := ?_, deferred_at := ?_, count := sameCount
             other := ?_, at_row := ?_ }
    all_goals first
      | intro j different
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) j = _
        rw [readBack]
        simp only [different, ↓reduceIte]
      | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) i = _
        rw [readBack]
        simp
      | unfold after stepped
        split <;> rfl
  have kept := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump steppedRel slotAtClock update
    (by unfold after stepped; split <;> rfl) (by unfold after stepped; split <;> rfl)
    clock (by rw [stepped_clock])
  obtain ⟨count, counted, inside, _⟩ := slotAtClock
  exact ⟨run, kept, ⟨count, update.count.trans counted, inside, update.at_row⟩, atClock, timely⟩

#print axioms offer_fresh_records

end WalkFacts

section Clauses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Clause 4 of `progress_step` (both `r.clock l now < w.val` and rank drop / work on
`prepare s' w`), given the post-`none` quietness characterization of `s'`. -/
theorem progress_clause4_advance {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hclk_lt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now < U64.max / 2)
    (hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, planOf mem row = ok p)
    (hquiet : ∀ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned),
      SlotSome mem s' j row →
      ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row →
      planOf mem row = ok p →
      (¬ Hot row p ∨
        (row.owes = true ∧ row.reset ≠ conn.Reset.None ∧ p = output.Planned.Nothing ∧
          (s'.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s'.owed = ok sl ∧
            sl.length ≤ s'.owed_len.val)) ∧
      max s.clock.val (callTime now) < row.timers.wake.val) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    r.clock l now < w.val ∧
      ∀ o'' s3, (tcpTakes mem).LayerInst.prepare s' w = ok (o'', s3) →
        o''.isSome = true ∨ rank s3 < rank s' := by
  intro r
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
  obtain ⟨_, hcnt', _, hnone⟩ := choose_len_facts mem laws.rows s s' now none count hcnt
    hRel.clock_inv.clock_lt_far hcl
  obtain ⟨hclk'_le, howed', hdef_clk', _, _⟩ := hnone rfl
  -- A reply still owed is the head reply held at this time: the deferral is set.
  have owed0_of_mask : s'.deferred_mask = 0#u8 → s'.owed_len = 0#usize := fun hdm =>
    howed'.resolve_right (fun ⟨_, hm, _⟩ => hm (by
      rw [hdm]; rewrite [DEFERRED_OWED_eq]; decide))
  have hrclk : r.clock l now = max s.clock.val (callTime now) := by
    unfold Machines.Rfc.clock
    rw [← hRel.clock_inv.clock_eq]
    omega
  have hmax_lt : max s.clock.val (callTime now) < seq.FAR.val / 2 := by
    rw [seq.FAR_val]; rw [hrclk] at hclk_lt
    have : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
    omega
  have hfar_gt : max s.clock.val (callTime now) < seq.FAR.val - 1 := by
    have := seq.FAR_val; omega
  have hw_ne_far : w ≠ seq.FAR := by
    intro heq; apply hw_ne; rw [heq, seq.FAR_val]; simp [U64.max, UScalar.max, U64.numBits]
  have hw_gt_and_hit :
      max s.clock.val (callTime now) < w.val ∧
        (s'.deferred_mask ≠ 0#u8 ∨
          ∃ j0 row0, j0.val < count.val ∧
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j0 = ok (some row0) ∧
            row0.timers.wake = w) := by
    change Tcp.earliest mem s' = ok w at hwake
    by_cases hdm : s'.deferred_mask = 0#u8
    · -- Non-deferred path
      have heq_walk := earliest_spec mem s' count (owed0_of_mask hdm) hdm hcnt'
      rw [heq_walk] at hwake
      have hplan_all : ∀ (j : Usize) (row : conn.Conn Bf Rn), (0#usize).val ≤ j.val → j.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some row) →
          row.owes = true → ∃ p, planOf mem row = ok p :=
        fun j row _ hj hr _ => hplan_s' j row ⟨count, hcnt', hj, hr⟩
      have hdm_rows_f : ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = false := by
        have h0 : (0#u8 &&& DEFERRED_ROWS) = 0#u8 := by
          apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; rewrite [DEFERRED_ROWS_eq]; decide
        rw [hdm, h0]; rfl
      rcases earliest_loop_spec mem laws.rows s' count.val count 0#usize seq.FAR (by simp) hplan_all with
          ⟨hhot, h0⟩ | ⟨_, m, hmin, hend⟩
      · exfalso
        obtain ⟨j, row, p, _, hj, hr, hp, hhot'⟩ := hhot
        have hnd : ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := by
          rw [hdm_rows_f]; intro hc; cases hc.1
        rcases (hquiet j row p ⟨count, hcnt', hj, hr⟩ hnd hp).1 with hn | ⟨_, _, _, hm, _⟩
        · exact hn hhot'
        · exact hm (by rw [hdm]; rewrite [DEFERRED_OWED_eq]; decide)
      · rw [hend] at hwake
        unfold TcpLayerTopTimersWake.walkEnd at hwake
        have hclk'_half : ¬ (seq.FAR.val / 2 ≤ s'.clock.val) := by omega
        simp only [hclk'_half, and_false, ↓reduceIte] at hwake
        obtain rfl := ok_inj hwake
        rcases hmin.2.2 with hfar | ⟨j0, row0, _, hj0, hrow0, hw0⟩
        · exact absurd hfar hw_ne_far
        · have hnd : ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row0 := by
            rw [hdm_rows_f]; intro hc; cases hc.1
          obtain ⟨p0, hp0⟩ := hplan_s' j0 row0 ⟨count, hcnt', hj0, hrow0⟩
          have hgt := (hquiet j0 row0 p0 ⟨count, hcnt', hj0, hrow0⟩ hnd hp0).2
          rw [← hw0] at hgt
          exact ⟨hgt, Or.inr ⟨j0, row0, hj0, hrow0, hw0.symm⟩⟩
    · -- Deferred path: `s'.deferred_mask ≠ 0#u8`
      have hdm_b : (s'.deferred_mask != 0#u8) = true := bne_iff_ne.mpr hdm
      simp only [TcpEffect.Tcp.earliest_eq] at hwake
      have how_f : ((s'.owed_len > 0#usize) && ((s'.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = false := by
        rcases howed' with h0 | ⟨_, hm, _⟩
        · simp [h0]
        · simp [hm]
      simp only [lift, bind_ok, how_f, Bool.false_eq_true, ↓reduceIte, hdm_b] at hwake
      obtain ⟨w1, hw1, hspec⟩ := earliest_deferred_spec mem laws.rows s' count hcnt'
        (fun j row hj hr => hplan_s' j row ⟨count, hcnt', hj, hr⟩)
        _ ((owedLaw laws).as_ref s'.owed)
      rw [hw1] at hwake; obtain rfl := ok_inj hwake
      obtain ⟨hclk'_eq, hda'_eq⟩ := hdef_clk' hdm
      rcases hspec with rfl | ⟨_, _, m, _, _, hgt_at⟩
      · exfalso
        simp only [TcpEffect.Tcp.earliest_deferred_eq] at hw1
        have hclk_ne_f : (s'.clock != s'.deferred_at) = false := by
          rw [hda'_eq]; exact bne_self_eq_false _
        simp only [hclk_ne_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hw1
        obtain ⟨far1, hfar1, hfar1v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
          (by rw [seq.FAR_val]; decide))
        have hfar1v' : far1.val = seq.FAR.val - 1 := by simp at hfar1v; exact hfar1v.1
        rw [hfar1, bind_ok] at hw1
        obtain ⟨floor, hfloor, hw1⟩ := bind_ok_inv hw1
        rw [(owedLaw laws).as_ref s'.owed, bind_ok, hcnt', bind_ok] at hw1
        have hfl_eq : floor.val = s'.deferred_at.val + 1 := by
          have hlt : s'.deferred_at.val < far1.val := by rw [hda'_eq]; omega
          have hlt' : s'.deferred_at < far1 := hlt
          simp only [hlt', ↓reduceIte] at hfloor
          exact add_ok s'.deferred_at 1#u64 floor hfloor
        have hloop := TcpLayerTopTimersWakeStep.earliest_deferred_loop_spec mem laws.rows s' far1
          ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor (decide (s'.owed_len < Slice.len ((owedLaw laws).view s'.owed))) count.val count 0#usize seq.FAR
          (by simp) (fun j row _ hj hr => hplan_s' j row ⟨count, hcnt', hj, hr⟩)
        rcases hloop with ⟨hhot, _⟩ | ⟨_, m0, _, hm_fl, hend⟩
        · obtain ⟨j, row, p, _, hj, hr, hnd, hp, hhot'⟩ := hhot
          rcases (hquiet j row p ⟨count, hcnt', hj, hr⟩ hnd hp).1 with hn | ⟨_, _, hpn, _, sl, hsl, hle⟩
          · exact hn hhot'.hot
          · -- A CLOSED row whose reset waits on the full ring asks the deferred walk nothing.
            obtain ⟨_, hfree | hplan⟩ := hhot'
            · have hlt : s'.owed_len < Slice.len ((owedLaw laws).view s'.owed) := of_decide_eq_true hfree.2
              have hview := (owedLaw laws).as_ref s'.owed
              rw [hsl] at hview
              obtain rfl := ok_inj hview
              have hlt' : s'.owed_len.val < (Slice.len ((owedLaw laws).view s'.owed)).val := hlt
              rw [Slice.len_val] at hlt'
              omega
            · exact hplan hpn
        · change TcpLayerHostWalks.dwalk mem s' far1
            ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor (decide (s'.owed_len < Slice.len ((owedLaw laws).view s'.owed))) count seq.FAR 0#usize = ok 0#u64 at hw1
          rw [hend] at hw1
          have hm0_pos : 0 < m0.val := by
            have := hm_fl (by rw [hfl_eq, hda'_eq]; omega) (by rw [hfl_eq, hda'_eq]; omega)
              (fun j row _ hj hr hnd => by
                obtain ⟨p, hp⟩ := hplan_s' j row ⟨count, hcnt', hj, hr⟩
                have hgt := (hquiet j row p ⟨count, hcnt', hj, hr⟩ hnd hp).2
                rw [hfl_eq, hda'_eq, hclk'_eq]
                exact Nat.succ_le_of_lt hgt)
            omega
          unfold TcpLayerTopTimersWakeStep.dwalkEnd TcpLayerTopTimersWake.walkEnd at hw1
          have hclk'_half : ¬ (seq.FAR.val / 2 ≤ s'.clock.val) := by omega
          by_cases ho : ((s'.owed_len > 0#usize) && (m0 = seq.FAR)) = true
          · -- The held head reply with no row wake: the wake is FAR - 1, not 0.
            simp only [ho, ↓reduceIte] at hw1
            have hv := congrArg UScalar.val (ok_inj hw1)
            have h0 : (0#u64 : U64).val = 0 := rfl
            have := seq.FAR_val
            omega
          have ho_f : ((s'.owed_len > 0#usize) && (m0 = seq.FAR)) = false := by
            simpa only [Bool.not_eq_true] using ho
          simp only [ho_f, Bool.false_eq_true, hclk'_half, and_false, ↓reduceIte] at hw1
          have hm0_zero := ok_inj hw1
          have : m0.val = 0 := congrArg UScalar.val hm0_zero
          omega
      · have hgt := hgt_at (by rw [hda'_eq]; omega) (fun j row hj hr hnd => by
          obtain ⟨p, hp⟩ := hplan_s' j row ⟨count, hcnt', hj, hr⟩
          have hgt := (hquiet j row p ⟨count, hcnt', hj, hr⟩ hnd hp).2
          simpa only [hda'_eq, hclk'_eq] using hgt)
        rw [hda'_eq] at hgt
        exact ⟨by omega, Or.inl hdm⟩
  obtain ⟨hw_gt, hcase⟩ := hw_gt_and_hit
  refine ⟨by rw [hrclk]; exact hw_gt, fun o'' s3 hprep3 => ?_⟩
  cases o'' with
  | some hd => exact Or.inl rfl
  | none =>
    right
    have hfar' : s'.clock.val < seq.FAR.val := by omega
    have hcl3 := prepare_none_inv mem laws.rows s' s3 w count hcnt' hfar' hprep3
    obtain ⟨_, _, _, hnone3⟩ := choose_len_facts mem laws.rows s' s3 w none count hcnt' hfar' hcl3
    obtain ⟨_, _, _, hdef3, hhit3⟩ := hnone3 rfl
    have hwc : callTime w = w.val := TcpLayerStepClock.callTime_of_lt (by
      have hle : w.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
      have hne : w.val ≠ seq.FAR.val := fun he => hw_ne_far (UScalar.eq_of_val_eq he)
      omega)
    have hw_le_s3 : w.val ≤ s3.clock.val := by
      rcases hcase with hdm | ⟨j0, row0, hj0, hrow0, hw0⟩
      · have := hdef3 hdm; omega
      · by_cases hdm0 : s'.deferred_mask = 0#u8
        · have hwf : row0.timers.wake.val < seq.FAR.val := by
            rw [hw0]; have hle : w.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
            have hne : w.val ≠ seq.FAR.val := fun he => hw_ne_far (UScalar.eq_of_val_eq he)
            omega
          have := hhit3 (owed0_of_mask hdm0) hdm0 j0 row0 hj0 hrow0 hwf (by rw [hw0, hwc]; exact Nat.le_max_right _ _)
          omega
        · have := hdef3 hdm0; omega
    have hs3_le_far : s3.clock.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
    unfold rank; omega

#print axioms progress_clause4_advance

end Clauses
end TcpLayerTopTimersProgress
