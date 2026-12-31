import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Probe.ClosedRow
import TcpLayer.Lemmas.Timers.Tick.Probe.ClosedTrace
import TcpLayer.Lemmas.Timers.Tick.Probe.Unexpired
import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing

/-! # The host across the probe timeout that reaches R2

`rel_probe_closed`: a host whose slot probes the peer's closed window, its user timeout not run
out, keeps `TcpTopRel` when that row's timeout reaches R2 and the row is closed
(`probeClosed`). The log gains `probeCloseEntries`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersCloseRfc (validTraceUntimed_snoc_closed)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_prs)
open TcpLayerTopTimersTickCloseRecords (ClosedRecords)
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCalmIdle (ne_closed_of_ft)
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickSlot
open TcpLayerRetransmitTimeout (r2Due since zeroWindow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem rel_probe_closed {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now el : U64} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (due : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (rowClock : row.now = now)
    (present : SlotSome mem s at_ row)
    (four : HasFourTuple row.state) (notTw : row.state ≠ .TimeWait)
    (probing : TcpEffect.probing row = true) (counts : row.retrans.first_handoff = .None)
    (finPast : TcpLayerTopRowReads.FinPastIss row)
    (timer : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc → ProbeTimer row inc.agreed (entries inc.log))
    (unexpired : Unexpired (cs (slotRecordId at_ row)) now)
    (elapsed : seq.sub0 now (since row) = ok el) (reached : r2Due row el = true)
    (update : SlotUpdate mem s s' at_ (probeClosed row))
    (reportsRaised : s'.reports_owed = true) (adviceRaised : s'.advice_owed = true) :
    let evs := (probeCloseEntries now.val (freshR1 row)).map
      (closeEv (slotRecordId at_ row) (endsToPair row.ends))
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ evs) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val evs ∧
    (∀ e ∈ evs, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
    ∃ cs',
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ evs) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ evs) ∧
      ClosedRecords laws s' at_ row cs cs' ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
        l evs now.val now.val := by
  dsimp only
  have slot := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due present
  have live : row.state ≠ .Closed := ne_closed_of_ft four
  have wf := slot.slot_wf.connected four
  have r1 := r1Reached_of_r2Due reached
  have none_ : row.reports.close = .None := slot.live_no_close_report live
  obtain ⟨close, pending, urgent, remaining, icmp, abandoned, r1Report⟩ := probeClosed_reports row
  have aborted_ : CloseReportOf conn.CloseReport.Aborted Report.aborted := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have queued := rowPendingReports_closed (row := row) (row1 := probeClosed row)
    (fresh := freshR1 row) aborted_ none_ close urgent remaining icmp abandoned r1Report
  refine tick_close_rel_of_entries (cause := .timeout) rel reads rows notBefore due clock present
    update (fun _ => reportsRaised) (fun _ => adviceRaised) four rfl rfl rfl rfl rfl
    (probeCloseEntries_close now.val (freshR1 row)) (proj_probeCloseEntries now.val (freshR1 row))
    ⟨r1Entries now.val (freshR1 row) ++ [.probeExpired now.val], .wire (.closed now.val .timeout),
      [.report now.val .aborted], (List.append_assoc _ [_] [_, _]).symm, rfl, rfl⟩
    (closeEvs_prs (fresh := freshR1 row) (fun prs => ?_) (closeReport_slot aborted_)
      (closeReport_not_live aborted_ none_) (closeReport_ne_r1 aborted_) queued)
    ⟨fun _ => List.ne_nil_of_mem ((queued _).2 (Or.inl rfl)), fun _ => pending⟩
    (fun no => by cases no) (fun _ no => by cases no) (fun no => by cases no)
    (probeClosed_keeps row) (fun cs0 held cs' l' => ?_) (fun inc net held last matched pair trace times => ?_)
  · unfold probeCloseEntries r1Entries TcpLayerTopTimersCloseRfc.timerCloseEntries
    cases freshR1 row <;> rfl
  · rw [reportsRaised, adviceRaised]
    exact slotInv_probeClosed held four r1
  · have fields := TcpEffect.probing_iff.mp probing
    have quiet : row.send.max = row.send.una := fields.2.1
    have noFin := TcpEffect.fin_not_sent_of_probing probing
      (fun at' sent => (finPast four at' sent).2)
      (fun at' sent => (wf.fin_sent at' sent).2) wf.una_le_next
    have waits := TcpLayerTopTimersTickRow.windowWaits_true_of_probing matched four notTw
      ⟨wf.una_le_next, wf.next_le_max⟩ probing noFin
    have closed : zeroWindow row = true := by
      have past : row.incarnation.send.una ≠ row.incarnation.send.iss := fun same => by
        have := fields.2.2.1
        rw [same] at this
        exact Nat.lt_irrefl _ this
      simp [zeroWindow, past, fields.1]
    have began : (since row).val ≤ now.val := by
      have finite : (since row).val < seq.FAR.val := by
        unfold r2Due at reached
        simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv] at reached
        exact reached.1.1.1.1
      unfold since at finite ⊢
      rw [ite_eq_left closed] at finite ⊢
      rcases wf.probe_since with far | before
      · rw [show row.incarnation.retrans.probe_since = seq.FAR from far] at finite
        exact absurd finite (Nat.lt_irrefl _)
      · rw [← rowClock]; exact before
    obtain ⟨unanswered, three, f, first, late, threshold⟩ :=
      probeR2_of_row (matched.window_probe_sync.stall four notTw (by simp only [windowWaits, Bool.and_eq_true] at waits; exact waits.1))
        closed quiet
        matched.settings_sync.2.2.1 elapsed began reached
    obtain ⟨tw, _, lastAckRow, finAckedRow⟩ := matched.state_sync four
    have notTwLog : timeWait inc.agreed inc.proto = false := by
      rw [tw]
      cases state : row.state <;> simp_all
    exact window_close_entries_ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
      inc.agreed (entries inc.log) inc.start.isReopened now.val (freshR1 row)
      (.inl ⟨rfl, (timer inc last).counted counts⟩) trace
      matched.no_pending_obl times matched.no_abort_call
      (validTraceUntimed_snoc_closed _ _ net 0 inc.agreed inc.proto now.val .timeout
        trace.2.2.2.2.1 (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj times)
        matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
        (fun last_ acked => by
          rw [lastAckRow] at last_; rw [finAckedRow] at acked
          cases state : row.state <;> simp [state] at last_ acked)
        (fun waiting _ => by rw [notTwLog] at waiting; cases waiting) notTwLog)
      (unexpired inc last) waits unanswered three first late threshold

end TcpLayerTopTimersTickProbe
