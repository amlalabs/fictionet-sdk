import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Blocked
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Rows
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Step
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Arrive
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Host
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Rows
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Frame.Re.RelOfSlotReincarnateWithRecords
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvCloseDefs
open TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClose

/-! # A passive SYN-RECEIVED row's `toListen` arrival when another row listens: the `TcpTopRel` step

RFC 9293 §3.10.7.4 (second and fourth checks): a passive SYN-RECEIVED row
that takes a reset or an in-window SYN returns to LISTEN
(`arrive.Conn.listen_again`, the row `listenRow`). `Tcp.settle_listen` then
finds another slot holding a LISTEN row on the same local port whose bound
overlaps (`ListenConflict`) and closes the returned row in place
(`arrive.Conn.close_row`, `settle_listen_close_spec`). No report, no reply.

The host reading (`RfcFormTcpHost`, v2.2): the record's log ends with the
arrival and its `nextStart` is `.listen`; `ToListenOk` with no next log needs
`blocked`, which the conflicting LISTEN row gives
(`TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict`).

`arrive_toListen_close_step_rel` concludes `TcpTopRel`, `At` and `OnTime`
after the arrival's host event, as `arrive_toListen_listen_step_rel` does for
the return to LISTEN. The ended log's facts are
`TcpLayerTopHandshakeSynRecvEndNextArrive.endNext_inc1`'s three conclusions.
-/

open TcpLayerTopTimersTickFrame (SlotUpdate) in
open TcpLayerTopTimersTickFrameRe (IncFacts) in
open TcpLayerTopTimersTickLogParts (ClosedIncOk) in
open TcpLayerTopTimersTickSlot (SlotInv) in
open TcpLayerTopTimersTickReads (tickTag) in
/-- A positive abandoned SEND report is carried through the actual settled
slot, for either disposition of the passive listener. -/
theorem passive_reset_report_step_rel {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {slot : Usize}
    {row after : conn.Conn B E} {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (oldSlot : SlotSome mem s slot row) (state : row.state = .SynReceived)
    (oldRecord : cs (slotRecordId slot row) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (action : x.d.action = .toListen)
    (update : SlotUpdate mem { s with clock := s'.clock } s' slot after)
    (arrivalClock : s'.clock.val = max (callTime now) s.clock.val) (stamp : x.t = s'.clock.val)
    (reportFlag : s'.reports_owed = (after.reports.pending || s.reports_owed))
    (adviceFlag : s.advice_owed = true → s'.advice_owed = true)
    (generation : after.generation = row.generation) (ends : after.ends = row.ends)
    (bound : after.bound = row.bound) (reset : after.reset = row.reset)
    (deferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (settled : after.state = .Listen ∨ after.state = .Closed)
    (free : after.state = .Listen → ∀ j r, j ≠ slot → SlotSome mem s j r →
      r.state = .Listen → after.ends.local_port = r.ends.local_port →
      bounds_overlap after.bound r.bound = ok false ∧ bounds_overlap r.bound after.bound = ok false)
    (nonempty : 0 < row.send_buffer.len.val)
    (reports : after.reports = { row.reports with
      abandoned := core.num.U64.saturating_add row.reports.abandoned
        (UScalar.cast .U64 row.send_buffer.len), pending := true })
    (lower : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    {cs' : Nat → List (Inc Msg)} {endedInc nextInc : Inc Msg}
    (endedRecord : endedInc = TcpLayerTopTimersTickReturnReads.endIncWith inc [.received x m]
      (.report x.t (.abandoned after.reports.abandoned.val)))
    (closedRecord : after.state = .Closed → nextInc = endedInc)
    (histories :
      let nm := slotRecordId slot row
      let report := Report.abandoned after.reports.abandoned.val
      let es := [endEv nm inc.pair x m, .queueReport nm x.t report]
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      (∀ n, n ≠ nm → cs' n = cs n) ∧
      (∀ c ∈ cs' nm, c ∈ (cs nm).dropLast ∨ c = endedInc ∨ c = nextInc) ∧
      IncFacts endedInc ∧ IncFacts nextInc ∧
      SlotInv laws config key cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed slot after ∧
      ClosedIncOk config key (l ++ es) nm endedInc ∧
      (after.state ≠ .Closed → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm after nextInc) ∧
      (after.state = .Closed → ClosedIncOk config key (l ++ es) nm nextInc))
    (olderEnded :
      let es := [endEv (slotRecordId slot row) inc.pair x m,
        .queueReport (slotRecordId slot row) x.t (.abandoned after.reports.abandoned.val)]
      ∀ n c, ClosedIncOk config key l n c → n ∈ names (toHostLog (l ++ es)) → c ∈ cs' n →
        Uniq.AllReopenClean (cs' n) → Uniq.AllListenStartClean (cs' n) → Uniq.SynsWsConsistent c.proto →
        (∀ e ∈ toHostLog (l ++ es), ∀ t, e.time = some t →
          t ≤ (tcpHostForm config.receive_bytes key).latest (l ++ es)) →
        ClosedIncOk config key (l ++ es) n c) :
    let nm := slotRecordId slot row
    let es := [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)]
    let form := tcpHostForm config.receive_bytes key
    let t := form.clock l now
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
      form.At t es ∧ OnTime form l es t t ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ es) := by
  intro nm es form t
  let tags : List (Tagged Msg) := [tickTag inc.pair (.received x m),
    tickTag inc.pair (.report x.t (.abandoned after.reports.abandoned.val))]
  have clk : s.clock.val ≤ s'.clock.val := by rw [arrivalClock]; exact Nat.le_max_right _ _
  have time : ∀ e ∈ es, e.time = some s'.clock.val := by
    intro e present
    change e ∈ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)] at present
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> exact congrArg some stamp
  have latest : form.latest (l ++ es) = s'.clock.val := by
    rw [Machines.Calls.latest_append, ← rel.clock_inv.clock_eq]
    change max s.clock.val (max x.t (max x.t 0)) = s'.clock.val
    rw [stamp, Nat.max_zero, Nat.max_self, Nat.max_eq_right clk]
  have reportPending : after.reports.pending = true := by rw [reports]
  have flag : s'.reports_owed = true := by rw [reportFlag, reportPending]; rfl
  have positive : 0 < after.reports.abandoned.val := by
    rw [reports]
    exact nonempty.trans_le (TcpLayerTopHandshakeSynRecvEndNextListenSlot.abandoned_total_covers_queue row)
  have reported : after.reports = { row.reports with abandoned := after.reports.abandoned, pending := true } := by
    rw [show after.reports.abandoned =
      core.num.U64.saturating_add row.reports.abandoned (UScalar.cast .U64 row.send_buffer.len) from
        congrArg conn.Reports.abandoned reports]
    exact reports
  have pend : after.reports.pending = true ↔ rowPendingReports after ≠ [] := by
    rw [reportPending]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have same : rowPendingReports after =
        rowPendingReports { row with
          reports := { row.reports with
            abandoned := after.reports.abandoned
            pending := true } } := by
      unfold rowPendingReports
      rw [reported]
    have member : .abandoned after.reports.abandoned.val ∈ rowPendingReports after := by
      rw [same, TcpLayerTopHandshakeSynRecvEndNextListenSlot.rowPendingReports_replace_abandoned row _ positive]
      exact Or.inl rfl
    intro empty
    rw [empty] at member
    cases member
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (l ++ es) := by
    apply unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1
    intro e present t feedback impossible
    change e ∈ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)] at present
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> cases impossible
  have keep : form.Allowed (l ++ es) → Kept form tcpReading (l ++ es) (h ++ [.below b]) := by
    intro allowed
    exact TcpLayerTopDataKept.kept_snoc_arrive_burst
      (burst := [.queueReport nm x.t (.abandoned after.reports.abandoned.val)]) rel.kept b nm inc.pair x m
      lower rfl rfl rfl rfl allowed
  have out := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_arrival_clock
    (xs := tags) (es := es) (next := h ++ [.below b]) (cs' := cs') (ie := endedInc) (cn := nextInc)
    (hdtw := fun _ _ hb => (hb deferred).elim) rel reads rows notBefore due oldSlot update clk latest
    (by rw [arrivalClock]; exact rel.clock_inv.call_max_lt_far now)
    (fun _ => flag) adviceFlag generation ends bound reset (by rw [state]; trivial)
    (settled.imp_right Or.inr) free (fun _ impossible => (impossible deferred).elim) rfl
    (by
      intro n tag t member
      change HostEv.conn n tag ∈ toHostLog es at member
      simp only [es, endEv, toHostLog, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        HostEv.conn.injEq] at member
      rcases member with h | h
      · rw [h.2]
        nofun
      · rw [h.2]
        nofun)
    (by
      intro n tag t member
      change HostEv.conn n tag ∈ toHostLog es at member
      simp only [es, endEv, toHostLog, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        HostEv.conn.injEq] at member
      rcases member with h | h
      · rw [h.2]
        nofun
      · rw [h.2]
        nofun)
    (by intro tag h; change tag ∈ [_, _] at h; simp only [List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (by intro tag h; change tag ∈ [_, _] at h; simp only [List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact congrArg some stamp)
    time
    (by
      intro st e member
      change e ∈ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)] at member
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl)
    (by
      intro prs before nodup own
      obtain ⟨original, reader, _, _, membership⟩ := rel.host_queue.pending_reports_match
      rw [before] at reader
      obtain rfl := Option.some.inj reader
      exact TcpLayerTopHandshakeSynRecvEndNextListenSlot.pendingReports_passive_reset nm inc x m row after _
        positive reported prs before nodup (TcpLayerTopCloseReports.noDupSlot_of_pending_match nodup membership) own)
    pend histories olderEnded unmatched keep
  have atClock : t = s'.clock.val := by
    change max (callTime now) (form.latest l) = s'.clock.val
    rw [arrivalClock, ← rel.clock_inv.clock_eq]
  obtain ⟨post, postReads, postRows, postNotBefore, postDue, otherRecords⟩ := out
  -- The slot is LISTEN or CLOSED after the step: the other rows keep their records.
  have recordsStep : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ es) :=
    ⟨cs', postReads, postRows, postNotBefore, postDue, fun hold =>
      TcpLayerTopRowsInvPlus.recordsInv_gone hold update.count update.other oldSlot update.at_row
        (by rcases settled with h0 | h0 <;> rw [h0] <;> exact id) otherRecords⟩
  have hostEvents : toHostLog es = tags.map (HostEv.conn nm) := rfl
  have namesBefore (n : Nat) (named : n ∈ names (toHostLog (l ++ es))) : n ∈ names (toHostLog l) := by
    rw [toHostLog_append, hostEvents, TcpLayerTopRecoverable.names_append, List.mem_append] at named
    rcases named with prior | appended
    · exact prior
    · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns appended
      exact matched.in_names
  have endedProto : endedInc.proto = inc.proto ++ [.received x] := by
    rw [endedRecord]
    change proj (entries (TcpLayerTopTimersTickReturnReads.endIncWith inc [.received x m]
      (.report x.t (.abandoned after.reports.abandoned.val))).log) = _
    let suffix : List (Entry Msg) := [.received x m, .report x.t (.abandoned after.reports.abandoned.val)]
    have projected : proj (entries (suffix.map Ev.entry)) = [.received x] := rfl
    rw [TcpLayerTopTimersTickReturnReads.endIncWith, TcpLayerTopTimersTickReads.extendMany_log,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append]
    change proj (entries inc.log) ++ proj (entries (suffix.map Ev.entry)) = _
    rw [projected]
    rfl
  have endAgreed : endedInc.agreed = inc.agreed := by
    rw [endedRecord]
    rfl
  have slotCases := TcpLayerTopTimersTickFrame.slot_cases update oldSlot
  refine ⟨post, by rw [atClock]; exact TcpLayerTopTimersTickShared.at_of_time_list form time, ?_,
    recordsStep⟩
  intro recoverable
  have ackEnded : AckDeadlinesOkCalls (l ++ es) nm endedInc.agreed endedInc.proto ∧
      FinishedAckOkCalls (l ++ es) nm endedInc.agreed endedInc.proto := by
    rw [endedProto, endAgreed]
    exact TcpLayerTopHandshakeSynRecvCloseStep.close_ended_ack_of_arrival matched oldRecord action
      (stamp.trans atClock.symm) (fun _ member => List.mem_append_left _ member)
      reads rows rel.clock_inv recoverable
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
    rel.clock_inv reads rows post.clock_inv post.host_queue postReads postRows
    (fun _ member => List.mem_append_left _ member)
    (by rw [atClock]; exact rel.clock_inv.clock_eq.symm.le.trans clk)
    (by rw [atClock, latest]) ?_ ?_ unmatched
  · intro i actual current owned
    rcases (slotCases i actual).mp owned.1 with ⟨rfl, rfl⟩ | ⟨other, _⟩
    · have listening := settled.resolve_right owned.2.1
      have empty := (owned.2.2.2.listen_sync listening).2.2.1
      right
      rw [empty]
      exact ⟨fun _ _ _ _ impossible => by simp at impossible, fun _ _ impossible => by simp at impossible⟩
    · have distinct : slotRecordId i actual ≠ nm := fun eq =>
        other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff eq)
      exact Or.inl ⟨otherRecords _ distinct, namesBefore _ owned.2.2.2.in_names⟩
  · intro n named current member unowned
    have ended := (postRows.closed_inc_ended n named current member unowned).1
    have oldUnowned : ¬ ActiveRowOwns mem laws s l n current := by
      rintro ⟨_, _, _, _, _, oldMatched⟩
      rw [oldMatched.not_ended] at ended
      cases ended
    by_cases selected : n = nm
    · subst n
      rcases histories.2.2.1 current member with old | same | same
      · exact Or.inl ⟨matched.in_names, List.mem_of_mem_dropLast old, oldUnowned⟩
      · exact Or.inr (same.symm ▸ ackEnded)
      · subst current
        rcases settled with listening | closing
        · have next := histories.2.2.2.2.2.2.2.1
            (by rw [listening]; exact conn.State.noConfusion)
          have empty := (next.listen_sync listening).2.2.1
          right
          rw [empty]
          exact ⟨fun _ _ _ _ impossible => by simp at impossible, fun _ _ impossible => by simp at impossible⟩
        · exact Or.inr ((closedRecord closing).symm ▸ ackEnded)
    · exact Or.inl ⟨namesBefore n named,
        by rw [← otherRecords n selected]; exact member, oldUnowned⟩

theorem cold_mask_clear_deferred_iw_bits (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) =
      (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) =
      (cm.val &&& conn.COLD_RX.val) := by
  have hn : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val = 243 := by
    unfold conn.COLD_DEFERRED conn.COLD_IW; decide
  have hd : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  have ht : conn.COLD_TX.val = 1 := by unfold conn.COLD_TX; decide
  have hr : conn.COLD_RX.val = 2 := by unfold conn.COLD_RX; decide
  rw [UScalar.val_and, hn, hd, ht, hr, Nat.and_assoc, Nat.and_assoc, Nat.and_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (243 : Nat) &&& 4 = 0 by decide, Nat.and_zero]
  · rw [show (243 : Nat) &&& 1 = 1 by decide]
  · rw [show (243 : Nat) &&& 2 = 2 by decide]

private theorem ringWf_clear {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (h : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨h1, _, _, _⟩ := h
  refine ⟨h1, by simp, fun hc => by simpa using hc, fun _ => ⟨by simp, by simp⟩⟩

/-- The row `close_row` makes of a LISTEN row `L` (`TcpLayerTopCloseSpec.close_row_spec`). -/
abbrev closeListenRow {Bf Rn : Type} (L : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  TcpLayerTopCloseSpec.closedRow L

/-- Closing a LISTEN row keeps the cold-mask summary bits its fields need. -/
theorem closeListenRow_cold {Bf Rn : Type} (L : conn.Conn Bf Rn) (hL : L.state = .Listen)
    (h : ColdMaskSound L) : ColdMaskSound (closeListenRow L) := by
  obtain ⟨_, htx1, hrx1⟩ := cold_mask_clear_deferred_iw_bits L.cold_mask
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · show ((L.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) ≠ 0
    rw [htx1]
    apply h.1
    simp only [coldTx, closeListenRow, TcpLayerTopCloseSpec.closedRow, hL, Bool.or_eq_true, Bool.and_eq_true] at ht ⊢
    simp only [Bool.false_eq_true, false_and, or_false] at ht ⊢
    tauto
  · show ((L.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) ≠ 0
    rw [hrx1]
    apply h.2
    simp only [coldRx, closeListenRow, TcpLayerTopCloseSpec.closedRow, TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_eq_true,
      Bool.false_eq_true, false_or, or_false] at hr ⊢
    tauto

open TcpLayerTopTimersTickSlot (SlotInv) in
open TcpLayerTopHandshakeSynRecvToListen (listenNext) in
/-- The returned listener preserves all native slot reads with its report
already set on the row. -/
theorem passive_reset_listen_slot {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {i : Usize}
    {clock eff : U64} {ro ao newAdvice : Bool} {row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (mask : U8) (rs : conn.ReopenState) (reports : conn.Reports)
    (old : SlotInv laws config key cs l clock ro ao i row)
    (state : row.state = .SynReceived)
    (clean : rs.from_tw = false ∧ rs.saved = none)
    (closeReport : reports.close = row.reports.close)
    (advice : newAdvice = false → row.retrans.negative_advice_owed = false) :
    let altered := { row with now := eff, reports := reports, changed := true }
    let listener := { listenRow altered rs with incarnation.cold_mask := mask }
    ColdMaskSound listener →
    (cs' (slotRecordId i row)).getLast? = some (listenNext inc x m) →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i row) listener (listenNext inc x m) →
    SlotInv laws config key cs' l' eff true newAdvice i listener := by
  intro altered listener cold last matched
  exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow_with_mask
    (l' := l') (X := altered) (ro' := true) mask old state clean rfl rfl closeReport rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (Nat.le_refl _) (fun impossible => by cases impossible) advice cold last matched

open TcpLayerTopTimersTickSlot (SlotInv) in
/-- Settling a listener conflict closes the rebuilt slot while keeping its
already queued abandoned SEND report. -/
theorem passive_reset_close_slot {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {i : Usize}
    {clock eff : U64} {ro ao newAdvice : Bool} {row : conn.Conn B E}
    (mask : U8) (rs : conn.ReopenState) (reports : conn.Reports)
    (old : SlotInv laws config key cs l clock ro ao i row)
    (state : row.state = .SynReceived) (clockLe : clock.val ≤ eff.val)
    (advice : newAdvice = false → row.retrans.negative_advice_owed = false) :
    let listener := { listenRow { row with now := eff, reports := reports } rs with
      incarnation.cold_mask := mask, changed := true }
    ColdMaskSound listener →
    SlotInv laws config key cs' l' eff true newAdvice i (closeListenRow listener) := by
  intro listener cold
  have advanced := TcpLayerTopTimersTickFrame.slotInv_host_mono old clockLe id id
  have four : HasFourTuple row.state := by rw [state]; trivial
  have recv := old.slot_wf.recv_ring
  have send := old.slot_wf.send_ring
  have sack := old.slot_wf.sack_board
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count
    advanced four rfl (Nat.le_refl _) (fun impossible => by cases impossible) advice
    (closeListenRow_cold listener rfl cold) rfl rfl rfl rfl
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared recv)
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared send) sack
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _) rfl rfl rfl (Nat.zero_le _)
    rfl rfl rfl rfl rfl rfl rfl (cold_mask_clear_deferred_iw_bits mask).1 rfl rfl rfl rfl

open TcpLayerTopTimersTickReads (extendMany_log) in
open TcpLayerTopTimersTickReturnReads (endIncWith) in
open TcpLayerTopTimersTickLogParts (ClosedIncOk) in
/-- A validated report leaves the ended reset record's protocol and timer
obligations closed. The timed checks read the actual post-arrival host log. -/
theorem passive_reset_closed_record {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} (octets : Nat)
    (action : x.d.action = .toListen)
    (endedOk : (endIncWith inc [.received x m] (.report x.t (.abandoned octets))).Ok
      (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (noPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m, .report x.t (.abandoned octets)]) inc.start.isReopened)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (named : nm ∈ names (toHostLog l))
    (member : endIncWith inc [.received x m] (.report x.t (.abandoned octets)) ∈ cs nm)
    (reopenClean : Uniq.AllReopenClean (cs nm)) (listenClean : Uniq.AllListenStartClean (cs nm))
    (time : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes key).latest l) :
    ClosedIncOk config key l nm (endIncWith inc [.received x m] (.report x.t (.abandoned octets))) := by
  let after := endIncWith inc [.received x m] (.report x.t (.abandoned octets))
  have afterLog : entries after.log = entries inc.log ++ [.received x m, .report x.t (.abandoned octets)] := by
    change entries (endIncWith inc [.received x m] (.report x.t (.abandoned octets))).log = _
    rw [endIncWith, extendMany_log, TcpLayerTopDataRfc.entries_append]
    rfl
  have afterProto : after.proto = inc.proto ++ [.received x] := by
    change proj (entries after.log) = _
    have tail : proj ([Entry.received x m, .report x.t (.abandoned octets)] : List (Entry Msg)) = [.received x] := rfl
    rw [afterLog, TcpLayerTopDataRfc.proj_append, tail]
    rfl
  have ended : TcpProtoSpec.ended after.proto = true := by
    rw [afterProto]
    exact TcpLayerTopHandshakeSynRecvToListen.ended_snoc_toListen _ _ action
  obtain ⟨net, network, _, trace⟩ := endedOk
  refine ⟨ended, ⟨net, network, trace, ?_, ?_, fun _ => ended, ?_,
    fun _ => Or.inr ended, fun _ => ended, fun _ _ _ _ _ => Or.inr (Or.inr ended),
    fun _ _ _ _ _ _ _ => Or.inr ended⟩, ?_⟩
  · change owedReplies inc.agreed after.proto = []
    rw [afterProto]
    exact TcpLayerTopHandshakeSynRecvToListen.owedReplies_snoc_toListen _ _ _ action
  · change pendingAbort inc.agreed after.proto = false
    rw [afterProto]
    exact TcpLayerTopHandshakeSynRecvToListen.pendingAbort_snoc_received _ _ _
  · change NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries after.log) inc.start.isReopened
    rw [afterLog]
    exact noPending
  · intro recoverable
    exact TcpLayerTopDataAlign.closed_inc_ackDeadlines_and_finished_of_recoverable
      recoverable reads named member ended reopenClean listenClean
      (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le reads time named after member)

variable {M Bf Rn Rw Ow : Type}

/-- The records step of a `CloseStep`: the witness `closeCs`, and the slot CLOSED after
the step keeps the other rows' records (`close_rowsInvPlus`). -/
theorem closeStep_recordsStep {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l) :
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s'
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) :=
  have hR' := TcpLayerTopHandshakeSynRecvCloseStep.close_hostReads H hR hrel.clock_inv
  have hclk' := close_clock H hrel.clock_inv
  ⟨_, hR', TcpLayerTopHandshakeSynRecvCloseRows.close_rowsInv H hR hRows hclk' hR',
    TcpLayerTopHandshakeSynRecvCloseRows.close_notBefore H hRows hNB,
    TcpLayerTopHandshakeSynRecvCloseRows.close_due H hRows hDue,
    fun hold => (TcpLayerTopRowsInvPlusSteps.close_rowsInvPlus H hR ⟨hRows, hold⟩ hclk' hR').2⟩

/-- The host step (`CloseStep`) of a passive SYN-RECEIVED row's `toListen` arrival
when another slot holds a LISTEN row on the same port with an overlapping bound. -/
theorem toListen_closeStep_cm {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max (callTime now) s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row2))
    (n' : U64) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    -- `settle_listen`'s close branch: another row listens on an overlapping bound of the
    -- port, and the LISTEN row `listen_again` made is closed in place.
    (hconflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (hclose : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
          { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } = ok row2)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    CloseStep mem laws config key s s' cs l now at_ row
      (closeListenRow { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
      init inc x m := by
  obtain ⟨hinc1_ok, hinc1_closed, hinc1_syns⟩ :=
    TcpLayerTopHandshakeSynRecvEndNextArrive.endNext_inc1 hR hRows hrel.clock_inv hslot hst
      (Or.inl hop) hcs_nm hm hact hxt hfits hretRoute hchallenge hrecv
  have hne_cl : row.state ≠ .Closed := by rw [hst]; intro h0; cases h0
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hrow2 : row2 = closeListenRow { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } := by
    have h2 := TcpLayerTopCloseSpec.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }
    rw [hclose] at h2
    exact TcpLayerArrive.ok_inj h2
  subst hrow2
  have hf := hm.syn_recv_listen_carried hst hop htw
  dsimp only at hf
  obtain ⟨_, _, _, _, haw, _, _⟩ := hf
  have hwf := hRows.slot_wf at_ row hslot
  exact
    { slot := hslot, syn_recv := hst, passive := hop, not_tw := htw, cs_nm := hcs_nm, match0 := hm,
      act := hact, xt := hxt, fits := hfits, dispatch := hdispatch,
      blocked := TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict hR hRows hconflict haw,
      inc1_ok := hinc1_ok, inc1_closed := hinc1_closed, inc1_syns_ws := hinc1_syns,
      clk := hclk', owed := howed, owed_start := hstart, owed_len := hlen, key_eq := hkey,
      turn := hturn, reports_owed := hrep, advice_owed := hadv, deferred_mask := hdm,
      deferred_at := hda, host_generation := hs'_gen, count := hcnt, other := hother, at_row := hat,
      closed := rfl, generation := rfl, reset := rfl,
      owes := by
        show TcpLayerTopCloseSpec.resetOwes row.reset =
          (match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true)
        rw [hlive_rst]; rfl,
      reports := rfl, retrans := rfl, timers := rfl, user_timeout_at := rfl, keep_alive_at := rfl,
      keep_alive_owed := rfl, rtt_config := rfl, user_timeout_ms := rfl, keep_alive_ms := rfl,
      idle := rfl, ack_delay_ms := rfl, challenge_count := rfl, tw_at_far := rfl,
      recv_edge := rfl, recv_next := rfl,
      rx_wf := ringWf_clear _ _ hwf.recv_ring,
      tx_wf := ringWf_clear _ _ hwf.send_ring,
      rx_storage := rfl, tx_storage := rfl, early_rows := rfl, early_len := rfl, sacked_rows := rfl,
      sack := hwf.sack_board,
      deferred_zero := (cold_mask_clear_deferred_iw_bits _).1,
      cold := closeListenRow_cold _ rfl hcold,
      now_le := hn' }

/-- A passive SYN-RECEIVED row's `toListen` arrival, when another slot holds a
LISTEN row on the same port with an overlapping bound: the row returns to
LISTEN and is closed in place, and the record's log ends with the arrival. -/
theorem arrive_toListen_close_step_rel_cm {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max (callTime now) s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row2))
    (n' : U64) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    -- `settle_listen`'s close branch: another row listens on an overlapping bound of the
    -- port, and the LISTEN row `listen_again` made is closed in place.
    (hconflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (hclose : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
          { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } = ok row2)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ [ev]) := by
  intro r t ev
  have H := toListen_closeStep_cm rs hrel hR hRows hslot hst hop htw hcs_nm hm hact hxt hfits
    hretRoute hdispatch hchallenge hrecv hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt
    hother hat n' hn' cm ch hcold hconflict hclose hs'_gen
  obtain ⟨rel', at', on'⟩ :=
    TcpLayerTopHandshakeSynRecvCloseStep.close_step_rel H hrel hR hRows hNB hDue hb
  exact ⟨rel', at', on', closeStep_recordsStep H hrel hR hRows hNB hDue⟩

#print axioms closeStep_recordsStep
#print axioms toListen_closeStep_cm
#print axioms arrive_toListen_close_step_rel_cm
end TcpLayerTopHandshakeSynRecvClose

namespace TcpLayerTopHandshakeSynRecvEndNextCases

open TcpLayerTopHandshakeSynRecvEndNextListenSlot
open TcpLayerTopHandshakeSynRecvEndNextArrive TcpLayerTopHandshakeSynRecvToListen TcpLayerTopDataRelOnTime

theorem listenNext_ack {l : List (CallsEv Msg)} {nm t : Nat} (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (hP : (listenNext inc x m).proto = []) :
    AckDeadlinesOkCalls l nm (listenNext inc x m).agreed (listenNext inc x m).proto ∧
    ∀ idx r, (listenNext inc x m).proto[idx]? = some (.received r) →
      needsAck (listenNext inc x m).agreed ((listenNext inc x m).proto.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (listenNext inc x m).proto.length ∧
        (listenNext inc x m).proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx (listenNext inc x m).agreed
          ((listenNext inc x m).proto.take idx) r tx = true) ∨
      AckDeferredBelow l nm r := by
  rw [hP]
  exact ⟨fun i _ _ _ hi => by simp at hi, fun idx _ hidx => by simp at hidx⟩

variable {M Bf Rn Rw Ow : Type}

/-- The records step of an `EndNextStep`: the witness `endCs`, the record's next log `d`
the slot's row's, its records from the SYN-RECEIVED row's against its last log (`hnew`,
`endNext_rowsInvPlus`). -/
theorem endNextStep_recordsStep {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {d : Inc Msg}
    (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hnew : TcpLayerTopRowsInvPlus.LastRecords (runsLaw laws) row (init ++ [inc]) →
      TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row' d)
    (saved : TcpLayerTopRowsInvPlus.SavedEst row' (init ++ [endInc inc x m, d])) :
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s'
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) :=
  have hR' := TcpLayerTopHandshakeSynRecvEndNextHost.endNext_hostReads H hR hrel.clock_inv
  have hclk' := TcpLayerTopHandshakeSynRecvEndNextHost.endNext_clock H hrel.clock_inv
  have hreop' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_reopClean H hRows
  ⟨_, hR', TcpLayerTopHandshakeSynRecvEndNextRows.endNext_rowsInv H hR hRows (fun _ hnm0 _ hinc0 hend =>
      TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hclk' hR' hreop'
        (TcpLayerTopHandshakeSynRecvEndNextRows.endNext_listenClean H hRows) hnm0 hinc0 hend),
    TcpLayerTopHandshakeSynRecvEndNextRows.endNext_notBefore H hRows hNB, TcpLayerTopHandshakeSynRecvEndNextRows.endNext_due H hRows hDue,
    fun hold => (TcpLayerTopRowsInvPlusSteps.endNext_rowsInvPlus H hR ⟨hRows, hold⟩
      (fun _ hnm0 _ hinc0 hend =>
        TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hclk' hR' hreop'
          (TcpLayerTopHandshakeSynRecvEndNextRows.endNext_listenClean H hRows) hnm0 hinc0 hend) hnew saved).2⟩

#print axioms endNextStep_recordsStep
end TcpLayerTopHandshakeSynRecvEndNextCases
