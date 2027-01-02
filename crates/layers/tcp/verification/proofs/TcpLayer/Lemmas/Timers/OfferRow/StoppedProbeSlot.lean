import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Late.ClosedInLog
import TcpLayer.Lemmas.NothingLeft.FinSent
import TcpLayer.Lemmas.Stream.ProbeAtSend
import TcpLayer.Lemmas.Stream.ProbeR2Reached
import TcpLayer.Lemmas.Stream.StoppedProbe
import TcpLayer.Lemmas.Timers.OfferRow.HeldTextKept
import TcpLayer.Lemmas.Timers.OfferRow.HeldWindowWaits
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvSeatSynIss
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin

/-! # The slot of a row whose window probe R2 stops

A row with nothing in flight probes a closed window, and `plan_row` holds the probe to R2 (RFC 9293 sections 3.8.3 and
3.8.6.1). When R2 denies it the pull sends nothing and clears `owes`: the row waits for the timer that ran out for the
probe, and ends there. The planner asks only when neither text nor the FIN may go, so nothing else is left behind. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersPlan (PassedBy)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt)

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {clock wake : U64} {reports advice : Bool}
  {plan : output.Plan}

/-- A send that R2 denies stops a persist timer which has run out, and leaves any other. -/
theorem probePast_denied (past : ProbePast clock row) :
    ProbePast clock { row with
      owes := false
      incarnation.timers := { row.timers with
        persist := if row.timers.persist.val ≤ clock.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
          else row.timers.persist
        wake := wake } } := by
  split
  · exact .of_far rfl
  · exact past.frame rfl (TcpEffect.probing_frame rfl rfl).symm.trans rfl rfl rfl (.inl rfl)

/-- What `plan_row` holds to R2 below SND.MAX repairs a flight, or is a window probe that is due. -/
theorem flight_or_probe {config : RowPlaces} (slot : SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (four : HasFourTuple row.state) (run : TcpLayerTopTimersWake.planOf mem row = ok (.Segment plan))
    (held : (((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) || TcpEffect.probing row) = true)
    (below : plan.seq.val < row.send.max.val) :
    row.send.una.val < row.send.max.val ∨
      (¬ plan.text > 0#u64 ∧ TcpEffect.probing row = true ∧ TcpEffect.askDue row = true) := by
  have wf := slot.slot_wf.connected four
  by_cases occupies : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true
  · exact .inl ((plan_segment_occupies_una_le _ _ _ _ (runsLaw laws) row plan wf.iss_le_una wf.una_le_next wf.next_le_max
      run occupies).trans_lt below)
  · have probing := (Bool.or_eq_true_iff.mp held).resolve_left occupies
    obtain ⟨window, idle, acked, -⟩ := TcpEffect.probing_iff.mp probing
    have notSyn : row.state ≠ .SynSent := fun syn =>
      acked.ne (congrArg UScalar.val ((slot.syn_una_iss_sync four).1 (.inl syn))).symm
    exact .inr ⟨fun text => occupies (by simp [text]), probing,
      askDue_of_plan_below _ _ _ _ (runsLaw laws) wf.iss_le_una wf.una_le_next wf.next_le_max idle
        (cold_of_closed slot.cold_mask_sound (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four)
          (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four) notSyn window) run below⟩

/-- A plan below SND.MAX on a row that probes passes by what waits. -/
theorem passed_of_probe {config : RowPlaces} (h : SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (run : TcpLayerTopTimersWake.planOf mem row = ok (.Segment plan)) (below : plan.seq.val < row.send.max.val)
    (probing : TcpEffect.probing row = true) : PassedBy row (.Segment plan) := by
  have idle := congrArg UScalar.val (TcpEffect.probing_iff_waits.mp probing).2.1
  have wf := h.slot_wf.connected (plan_segment_four_tuple _ _ _ _ row plan run)
  exact .ask (below.trans_eq idle) wf.una_le_next idle.ge

/-- The persist timer that a denied probe leaves runs on, or stops before the first probe. -/
theorem persist_of_denied (past : ProbePast row.now row) (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait)
    (probing : TcpEffect.probing row = true) :
    (if row.timers.persist.val ≤ row.now.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
        else row.timers.persist) = row.timers.persist ∨
      ((if row.timers.persist.val ≤ row.now.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
        else row.timers.persist) = seq.FAR ∧ row.retrans.probe_ms = 0#u64) := by
  split
  · next reached =>
    have ⟨_, first⟩ := (past four open_ probing).resolve_left (Nat.not_lt.mpr reached.1)
    exact .inr ⟨rfl, first.resolve_right fun far => reached.2.ne (congrArg UScalar.val far)⟩
  · exact .inl rfl

/-- **A pull that finds the window probe stopped by R2 keeps the clause on what waits for the window.** -/
theorem windowWaits_stopped_probe {config : RowPlaces} {owes : Bool} {inc : Inc Msg}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row) (atTime : row.now = clock)
    (past : ProbePast clock row) (run : TcpLayerTopTimersWake.planOf mem row = ok (.Segment plan))
    (below : plan.seq.val < row.send.max.val) (probing : TcpEffect.probing row = true) (due : TcpEffect.askDue row = true)
    (blocked : TcpLayerTopStreamResendGate.R2Blocked row clock) (active : ActiveAt deviceMtu laws cs l i row inc) :
    WindowWaits { row with
      owes := owes
      incarnation.timers := { row.timers with
        persist := if row.timers.persist.val ≤ clock.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
          else row.timers.persist
        wake := wake } } inc.agreed (entries inc.log) := by
  subst atTime
  obtain ⟨four, notSyn, -, open_⟩ := (passed_of_probe h run below probing).states run
  have shut := TcpLayerTopStreamProbe.shut_of_probing active.2.2 four open_ probing
  exact (h.window_waits inc active).stopped shut (TcpLayerTopStreamProbe.probeStopped_of_due
    (active.2.2.window_probe_sync.stall four open_ shut) four open_ probing due past le_rfl blocked)
    (persist_of_denied past four open_ probing) notSyn

/-- **A pull that finds the window probe stopped by R2 keeps the slot.** -/
theorem slotInv_stopped_probe
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (here : SlotSome mem s i row)
    (h : SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clock reports advice i row)
    (times : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ clock.val)
    (noReset : row.reset = .None) (atTime : row.now = clock) (past : ProbePast clock row)
    (records : HasFourTuple row.state → ∃ last,
      TcpLayerTopRowRecovery.RowRecovery row last ∧ TcpLayerTopRowReads.RowReads deviceMtu row last)
    (run : TcpLayerTopTimersWake.planOf mem row = ok (.Segment plan)) (below : plan.seq.val < row.send.max.val)
    (probing : TcpEffect.probing row = true) (due : TcpEffect.askDue row = true)
    (unowed : row.state ≠ .Closed → row.state ≠ .Listen → row.state ≠ .SynSent → row.ack_owed = false)
    (blocked : TcpLayerTopStreamResendGate.R2Blocked row clock)
    (whenReached : row.timers.persist.val ≤ clock.val ∧ row.timers.persist.val < seq.FAR.val →
      wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val))))
    (whenNotReached : ¬ (row.timers.persist.val ≤ clock.val ∧ row.timers.persist.val < seq.FAR.val) →
      wake = row.timers.wake)
    (rmiKeep : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row)
        { row with
          owes := false
          incarnation.timers := { row.timers with
            persist := if row.timers.persist.val ≤ clock.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
              else row.timers.persist
            wake := wake } } inc) :
    SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clock reports advice i
      { row with
        owes := false
        incarnation.timers := { row.timers with
          persist := if row.timers.persist.val ≤ clock.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
            else row.timers.persist
          wake := wake } } := by
  subst atTime
  obtain ⟨-, idle, acked, waits⟩ := TcpEffect.probing_iff_waits.mp probing
  have asked := passed_of_probe h run below probing
  obtain ⟨four, notSyn, notReceived, notTimeWait⟩ := asked.states run
  have noAck := unowed (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four)
    (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four) notSyn
  have wf := h.slot_wf.connected four
  obtain ⟨_, -, kept⟩ := records four
  have settled := settled_of_denied h.timers_wake_eq whenReached whenNotReached
  have timer := persist_of_denied past four notTimeWait probing
  generalize (if row.timers.persist.val ≤ row.now.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
    else row.timers.persist) = persist at rmiKeep settled timer ⊢
  let after : conn.Conn Bf Rn :=
    { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
  have hback (inc : Inc Msg) (ha : ActiveAt deviceMtu laws cs l i after inc) : ActiveAt deviceMtu laws cs l i row inc :=
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have shut (inc : Inc Msg) (ha : ActiveAt deviceMtu laws cs l i row inc) : Shut inc.agreed (entries inc.log) :=
    TcpLayerTopStreamProbe.shut_of_probing ha.2.2 four notTimeWait probing
  have stopped (inc : Inc Msg) (ha : ActiveAt deviceMtu laws cs l i row inc) : ProbeStopped row row.now :=
    TcpLayerTopStreamProbe.probeStopped_of_due (ha.2.2.window_probe_sync.stall four notTimeWait (shut inc ha)) four
      notTimeWait probing due past le_rfl blocked
  have closed (inc : Inc Msg) (ha : ActiveAt deviceMtu laws cs l i row inc) : WaitsClosed inc.agreed (entries inc.log) :=
    TcpLayerLate.closed_of_windowWaits reads ha.2.2.in_names (List.mem_of_getLast? ha.2.1)
      (TcpLayerTopTimersTickRow.windowWaits_true_of_probing ha.2.2 four notTimeWait ⟨wf.una_le_next, wf.next_le_max⟩ probing
        (TcpEffect.fin_not_sent_of_probing probing (TcpLayerNothingLeft.fin_sent_lt_max reads rows here four)
          (fun at_ sent => (wf.fin_sent at_ sent).2) wf.una_le_next))
  have timed (inc : Inc Msg) (ha : ActiveAt deviceMtu laws cs l i row inc) : ProbesTimed row inc.agreed (entries inc.log) :=
    (h.window_waits inc ha).closed notTimeWait (closed inc ha)
  have queued (inc : Inc Msg) (ha : ActiveAt deviceMtu laws cs l i row inc) : QueuedOutputTimer after row.now := by
    refine or_iff_not_imp_right.mpr fun early => ?_
    have finite {again : U64} (by_ : AgainBy inc.agreed (entries inc.log) again) : again ≠ seq.FAR := fun far => by
      have := by_.le_clock (TcpLayerTopCloseHelpers.entries_time_le_of_host reads ha.2.2.in_names
        (List.mem_of_getLast? ha.2.1) times)
      rw [far] at this
      rw [seq.FAR_val] at this early
      omega
    exact ((timed inc ha).stopped_again (ha.2.2.window_probe_sync.asks four notTimeWait)
      (ha.2.2.window_probe_sync.stall four notTimeWait (shut inc ha)) (stopped inc ha) probing).imp
      (fun probed => (timer.resolve_right fun off => probed.1 off.2).trans_ne (finite probed.2))
      fun put_off => .inr ⟨put_off.1.1, finite put_off.2⟩
  have finShut (inc : Inc Msg) (ha : ActiveAt deviceMtu laws cs l i row inc) (fin : row.send.fin = conn.Fin.Queued)
      (empty : row.send_buffer.len = 0#usize) (free : row.ecn.timer_hold = false) : WindowShut row.send :=
    TcpLayerTopTimersProgress.windowShut_of_fin_held_back mem wf
      (TcpLayerTopTimersPlan.fin_held_back_of_passed _ _ _ _ idle.symm empty (runsLaw laws) h.slot_wf.sack_board
        wf.congestion_wf.1 h.slot_wf.flight.bounds.retry_end_le asked run) fin idle.symm free
      (rest_of_passed reads h ha asked run acked idle.symm).2
  have textShut (inc : Inc Msg) (ha : ActiveAt deviceMtu laws cs l i row inc) (text : 0 < row.send_buffer.len.val)
      (window : ¬ WindowShut row.send) (free : row.ecn.timer_hold = false) (mayGo : TextMayGo row) : False := by
    have spent := (stampSpent_of_passed reads h ha kept.cwnd_floor kept.mss_pos asked run acked idle.symm text window free
      mayGo).full
    have before := (timed inc ha).closed_before probing due (by
      rw [TcpEffect.rtoMs_val_of_bounded row wf.rto_max]
      exact Nat.zero_lt_of_lt wf.rto_min)
    have counted := (h.window_waits inc ha).counted notTimeWait ⟨(closed inc ha).1.1, (closed inc ha).1.2.1⟩
    exact Nat.not_le_of_lt before (spent.2.1.trans counted)
  exact
    { h with
      slot_wf := slotWf_held mem h.slot_wf (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four)
        (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four) rmiKeep
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha finite => by
        obtain rfl := timer.resolve_right fun off => finite off.1
        exact h.persist_floor inc (hback inc ha) finite
      persist_at_una := fun _ _ _ => .inl ⟨idle, waits⟩
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      idle_deadlines_exact :=
        have ⟨i1, i2, i3, i4, i5⟩ := h.idle_deadlines_exact
        ⟨i1, i2, i3, i4, fun owed none_ => ⟨(i5 owed none_).1, (i5 owed none_).2.1, fun ready =>
          Bool.noConfusion (((TcpEffect.probing_frame rfl rfl).trans probing).symm.trans ready.2.2)⟩⟩
      timers_wake_eq := settled
      owed_conn_replies := fun inc ha owed =>
        absurd (TcpLayerTopTimersProgress.owed_replies_empty_without_ack_or_syn mem (hback inc ha).2.2 four noAck
          fun initial => Nat.not_le_of_lt acked (wf.una_le_next.trans_eq (congrArg UScalar.val initial))) owed
      active_open_syn_due := fun _ _ syn _ => absurd syn notSyn
      ack_deadline_armed := fun inc idx rx ha received needed unanswered =>
        have ⟨notClosed, notListen, _, armed⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) received needed unanswered
        ⟨notClosed, notListen, notSyn, .inr (.inr ((armed.resolve_left fun ack => Bool.noConfusion (noAck.symm.trans ack.1)).resolve_left
          fun ack => Bool.noConfusion (noAck.symm.trans ack.1)))⟩
      unacked_rto_armed := fun inc _ ha some_ => by
        have none_ := (shut inc (hback inc ha)).2
        rw [show earliestOutstanding inc.agreed (proj (entries inc.log)) = _ from some_] at none_
        cases none_
      unacked_retransmit_armed := fun _ _ flight => absurd (congrArg UScalar.val idle) flight.ne'
      window_waits := fun inc ha =>
        (h.window_waits inc (hback inc ha)).stopped (shut inc (hback inc ha)) (stopped inc (hback inc ha)) timer notSyn
      fin_queued_progress := fun inc ha _ => .inr (.inr (queued inc (hback inc ha)))
      fin_queued_ready := fun inc ha fin _ empty free => .inr (finShut inc (hback inc ha) fin empty free)
      text_kept := fun inc ha _ _ _ text window free mayGo => (textShut inc (hback inc ha) text window free mayGo).elim
      resend_kept := fun inc ha => resendKept_denied (h.resend_kept inc (hback inc ha)) blocked
      unsent_progress := fun inc ha _ _ _ _ => .inr (queued inc (hback inc ha))
      pending_reset_tracked := fun reset => absurd noReset reset
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }

end TcpLayerTopTimersOfferRow
