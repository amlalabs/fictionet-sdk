import TcpLayer.Lemmas.Handshake.SynRecv.Close.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Blocked
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Arrive
import TcpLayer.Lemmas.Close.Spec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Rel
import TcpLayer.Lemmas.Timers.Tick.Frame.Re
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Data.General.Go.React.Cong.NoPending
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.RowsInvPlus.Steps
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvCloseDefs
open TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClose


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


private theorem cold_mask_clear_deferred_bits (cm : U8) :
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) = (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) = (cm.val &&& conn.COLD_RX.val) := by
  have hand_val : ∀ a b : U8, (a.val &&& b.val) = (a.bv &&& b.bv).toNat := fun a b => by
    change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
    rw [BitVec.toNat_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv).toNat = 0
    rw [BitVec.and_assoc]
    have h0 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv = 0#8 := by
      simp only [conn.COLD_DEFERRED]; decide
    rw [h0, BitVec.and_zero]; rfl
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv).toNat = (cm.bv &&& conn.COLD_TX.bv).toNat
    rw [BitVec.and_assoc]
    have h1 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_TX]; decide
    rw [h1]
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv).toNat = (cm.bv &&& conn.COLD_RX.bv).toNat
    rw [BitVec.and_assoc]
    have h2 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_RX]; decide
    rw [h2]

private theorem cold_mask_clear_deferred_iw_bits (cm : U8) :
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

/-- The row `close_row` makes of `listenRow row rs`. -/
def closedRow {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState) : conn.Conn Bf Rn :=
  closeListenRow (listenRow row rs)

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

/-- The closed row keeps the cold-mask summary bits its fields need. -/
theorem closedRow_cold {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState)
    (hrs : rs.from_tw = false) (h : ColdMaskSound row) : ColdMaskSound (closedRow row rs) :=
  closeListenRow_cold _ rfl
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_cold row rs hrs h)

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

open TcpLayerTopTimersTickFrame (SlotUpdate) in
open TcpLayerTopTimersTickFrameRe (IncFacts) in
open TcpLayerTopTimersTickSlot (SlotInv slotInv_of_invs) in
open TcpLayerTopTimersTickLogParts (ClosedIncOk) in
open TcpLayerTopTimersTickReads (tickTag extendMany_log) in
open TcpLayerTopTimersTickReturnReads (endIncWith csEnd) in
open TcpLayerTopHandshakeSynRecvToListen in
open TcpLayerTopHandshakeSynRecvEndNextListenSlot in
/-- The positive pending-send arm validates and queues the report at the
selected passive reset, then preserves the arrival relation and timing
through either native listener settlement. -/
theorem arrive_passive_reset_report_rel {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {slot : Usize}
    {row after : conn.Conn B E} {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (oldSlot : SlotSome mem s slot row)
    (oldRecord : cs (slotRecordId slot row) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (state : row.state = .SynReceived) (passive : row.opened = .Passive) (noRestore : row.reopen.from_tw = false)
    (action : x.d.action = .toListen) (rst : x.seg.header.flags.rst = true)
    (maxSent : row.send.max.val ≤ row.send.iss.val + 1) (nonempty : 0 < row.send_buffer.len.val)
    (arrivalClock : s'.clock.val = max (callTime now) s.clock.val)
    (stamp : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (reportFlag : s'.reports_owed = (after.reports.pending || s.reports_owed))
    (adviceFlag : s'.advice_owed = s.advice_owed)
    (update : SlotUpdate mem { s with clock := s'.clock } s' slot after)
    (lower : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (fits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address)
    (dispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (receive : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (receivePending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (endInc inc x m).log) inc.start.isReopened)
    (syns : Uniq.SynsWsConsistent (endInc inc x m).proto)
    (rs : conn.ReopenState) (mask : U8) (clean : rs.from_tw = false ∧ rs.saved = none)
    (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    let pending := core.num.U64.saturating_add row.reports.abandoned (UScalar.cast .U64 row.send_buffer.len)
    let report := { row.reports with abandoned := pending, pending := true }
    let listener := { listenRow { row with now := s'.clock, reports := report } rs with
      incarnation.cold_mask := mask, changed := true }
    ColdMaskSound listener →
    (after = listener ∧ ¬ TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound ∨
      after = closeListenRow listener ∧
        TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound) →
    let es := [endEv (slotRecordId slot row) inc.pair x m,
      .queueReport (slotRecordId slot row) x.t (.abandoned pending.val)]
    let form := tcpHostForm config.receive_bytes key
    let t := form.clock l now
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
      form.At t es ∧ OnTime form l es t t ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ es) := by
  classical
  intro pending report listener cold disposition es form t
  let nm := slotRecordId slot row
  let reportEntry : Entry Msg := .report x.t (.abandoned pending.val)
  let ending := endIncWith inc [.received x m] reportEntry
  let next := listenNext inc x m
  have hclock : s.clock.val ≤ s'.clock.val := by rw [arrivalClock]; exact Nat.le_max_right _ _
  have stampActual : x.t = s'.clock.val := by
    rw [stamp, arrivalClock]
    change max (callTime now) (form.latest l) = max (callTime now) s.clock.val
    rw [← rel.clock_inv.clock_eq]
  have beforeTime : ∀ e ∈ toHostLog l, ∀ z, e.time = some z → z ≤ x.t := by
    intro e member z atTime
    rw [stampActual]
    exact (rel.clock_inv.host_time_le e member z atTime).trans hclock
  have hmember : inc ∈ cs nm := by rw [oldRecord]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have entryTime := TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le reads beforeTime
    matched.in_names inc hmember
  have queue := queued_of_synRecvMax matched state maxSent
  have endOk := endInc_passive_reset_report_ok inc x m pending.val action rst
    (queue.symm ▸ nonempty) (queue.symm ▸ abandoned_total_covers_queue row) entryTime receive receivePending
  have endLog : ending.log = (endInc inc x m).log ++ [.entry reportEntry] := by
    change (endIncWith inc [.received x m] reportEntry).log = _
    rw [endIncWith, extendMany_log]
    simp [endInc, Conn.log, List.append_assoc]
  have oldLog : (endInc inc x m).log = inc.log ++ [.entry (.received x m)] := by
    change inc.carried ++ (inc.own ++ _) = (inc.carried ++ inc.own) ++ _
    rw [List.append_assoc]
  have projected : ending.proto = (endInc inc x m).proto := by
    change proj (entries ending.log) = proj (entries (endInc inc x m).log)
    rw [endLog, TcpLayerTopDataRfc.entries_snoc_entry, TcpLayerTopDataRfc.proj_append,
      show proj [reportEntry] = [] from rfl, List.append_nil]
  have oldEntries : entries (endInc inc x m).log = entries inc.log ++ [.received x m] := by
    rw [oldLog, TcpLayerTopDataRfc.entries_snoc_entry]
  have endPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m, .report x.t (.abandoned pending.val)]) inc.start.isReopened := by
    have after := TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction
      (e := reportEntry) receivePending rfl
    rw [oldEntries, List.append_assoc] at after
    exact after
  obtain ⟨notReopened, _, _, listenerProto, awaits, _, _⟩ := matched.syn_recv_listen_carried state passive noRestore
  obtain ⟨net, network, _, trace⟩ := receive
  have localAddress := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local matched state passive noRestore net
    (entries (endInc inc x m).log)
    (by rw [oldEntries]; exact List.sublist_append_left _ _)
    (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace trace)
  have valid := validTraceUntimed_nil _ _ _ _ _ trace.2.2.2.2.1
  have nextOk := incOk_listenNext (tcpLocalConfigOf config.receive_bytes) key net
    matched state passive noRestore network x m rfl valid localAddress
  have oldReopens : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc]) := by
    rw [← oldRecord]
    exact (reads.1 nm matched.in_names).2.2.2.1
  have phaseOld : phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]; simp [rowPhase, state]
  have phaseReceived : phase inc.agreed (proj (entries (endInc inc x m).log)) ≠ .start := by
    rw [oldEntries, TcpLayerTopDataRfc.proj_append]
    exact phase_ne_start_of_synReceived _ _ _ phaseOld
  have endedFacts : IncFacts ending := by
    refine ⟨fun _ _ bad => (notReopened bad.1).elim, fun _ => ?_, ?_⟩
    · change proj (entries (startPrefix inc.agreed ending.log)) = []
      have phaseEnd : phase inc.agreed (proj (entries ((endInc inc x m).log ++ [.entry reportEntry]))) ≠ .start := by
        rw [← endLog]
        change phase inc.agreed ending.proto ≠ .start
        rw [projected]
        exact phaseReceived
      have fromReceive : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
        rwa [← oldLog]
      rw [endLog, startPrefix_snoc _ _ _ phaseEnd, oldLog, startPrefix_snoc _ _ _ fromReceive]
      unfold listenCarried at listenerProto
      dsimp only at listenerProto
      rw [Uniq.entries_append, Uniq.proj_append] at listenerProto
      exact (List.append_eq_nil_iff.mp listenerProto).1
    · change Uniq.SynsWsConsistent ending.proto
      rw [projected]
      exact syns
  have nextProto : next.proto = [] := listenNext_proto matched state passive noRestore x m
  have nextFacts : IncFacts next := by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ bad
      have impossible : Start.listen = .reopened := bad.1
      cases impossible
    · intro start
      unfold nextStart at start
      rw [show next.toConn.proto = [] from nextProto] at start
      cases start
    · change Uniq.SynsWsConsistent next.proto
      rw [nextProto]
      simp [Uniq.SynsWsConsistent, ourSyns, peerSyns, txs, rxs, withPrefix, withPrefixAux]
  have latest : form.latest (l ++ es) = x.t := by
    rw [Machines.Calls.latest_append, ← rel.clock_inv.clock_eq]
    change max s.clock.val (max x.t (max x.t 0)) = x.t
    rw [Nat.max_zero, Nat.max_self, Nat.max_eq_right (stampActual.symm ▸ hclock)]
  have tags : toHostLog es = [HostEv.conn nm (tickTag inc.pair (.received x m)),
      HostEv.conn nm (tickTag inc.pair reportEntry)] := rfl
  have times : ∀ e ∈ toHostLog (l ++ es), ∀ z, e.time = some z → z ≤ form.latest (l ++ es) := by
    intro e member z atTime
    rw [latest]
    rw [toHostLog_append, tags, List.mem_append] at member
    rcases member with old | new
    · exact beforeTime e old z atTime
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl <;> exact (Option.some.inj atTime).symm.le
  have newName : nm ∈ names (toHostLog (l ++ es)) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ matched.in_names
  have oldFacts (c : Inc Msg) (h : c ∈ init) : IncFacts c := by
    have hold : c ∈ cs nm := by rw [oldRecord]; exact List.mem_append_left _ h
    exact ⟨rows.reopen_no_syn_data nm matched.in_names c hold,
      rows.listen_start_clean nm matched.in_names c hold,
      rows.all_syns_ws nm matched.in_names c hold⟩
  have oldSlotInv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due oldSlot
  have afterAdvice : s'.advice_owed = false → row.retrans.negative_advice_owed = false := by
    intro off
    rw [adviceFlag] at off
    exact rel.host_queue.advice_owed_sound off _ _ oldSlot
  have hcloseReport : report.close = row.reports.close := rfl
  have reportStill : after.reports = report := by
    rcases disposition with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have newFlag : s'.reports_owed = true := by rw [reportFlag, reportStill]; rfl
  let withNext := if after.state = .Listen then [next] else []
  let final := csEnd cs nm init ending withNext
  let liveInc := if after.state = .Listen then next else ending
  have liveFacts : IncFacts liveInc := by
    by_cases hst : after.state = .Listen
    · simpa [liveInc, hst] using nextFacts
    · simpa [liveInc, hst] using endedFacts
  have recFinal : final nm = init ++ ending :: withNext := by simp [final, csEnd]
  have members (c : Inc Msg) (member : c ∈ final nm) : c ∈ init ∨ c = ending ∨ c = liveInc := by
    rw [recFinal, List.mem_append, List.mem_cons] at member
    rcases member with old | same | kept
    · exact Or.inl old
    · exact Or.inr (Or.inl same)
    · by_cases hst : after.state = .Listen
      · exact Or.inr (Or.inr (by simpa [withNext, liveInc, hst] using kept))
      · simp [withNext, hst] at kept
  have keepClosed : after.state = .Closed → liveInc = ending := by
    intro closed
    simp [liveInc, closed]
  have settleState : after.state = .Listen ∨ after.state = .Closed := by
    rcases disposition with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have freeSelected : after.state = .Listen → ∀ j r, j ≠ slot → SlotSome mem s j r →
      r.state = .Listen → after.ends.local_port = r.ends.local_port →
      bounds_overlap after.bound r.bound = ok false ∧ bounds_overlap r.bound after.bound = ok false := by
    intro listen j r ne rslot rs port
    rcases disposition with ⟨rfl, free⟩ | ⟨rfl, _⟩
    · exact TcpLayerTopHandshakeSynRecvSettle.no_conflict_both s slot row free j r ne rslot rs port
    · cases listen
  have slotRecords :
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) final ∧
      SlotInv laws config key final (l ++ es) s'.clock s'.reports_owed s'.advice_owed slot after ∧
      (after.state ≠ .Closed → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm after liveInc) := by
    rcases disposition with ⟨same, free⟩ | ⟨same, conflict⟩
    · have listening : after.state = .Listen := congrArg (·.state) same
      have nf := TcpLayerTopHandshakeSynRecvSettle.no_conflict_both s slot row free
      have notBlocked := TcpLayerTopHandshakeSynRecvListenRules.not_blocked_of_rows
        reads rows oldSlot state nf awaits
      have reopens := incReopens_end_next inc ending next init oldReopens
        (matched.syn_recv_not_resumed state) rfl (by change Start.listen ≠ .reopened; nofun)
        (fun _ _ impossible => (notReopened impossible).elim)
      have withReads := hostReads_passive_reset_listen pending.val reads oldRecord matched state passive noRestore
        action fits dispatch beforeTime (fun aw atAw overlap => notBlocked ⟨aw, atAw, overlap⟩)
        endOk nextOk reopens
      have awaitsAfter : awaitsAt nm (toHostLog (l ++ es)) =
          some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
        rw [toHostLog_append, tags]
        exact (TcpLayerTopTimersTickLogParts.awaitsAt_append_conns nm nm (toHostLog l)
          [tickTag inc.pair (.received x m), tickTag inc.pair reportEntry]
          (by
            intro tag member
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl <;> rfl)).trans awaits
      have rowClock : row.now.val ≤ s'.clock.val := oldSlotInv.row_now_le.trans hclock
      let altered := { row with now := s'.clock, reports := report }
      have alteredMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm altered inc := by
        have bumped := TcpLayerTopTimersTickRfc.rmi_now_bump matched rowClock
        cases bumped
        constructor <;> assumption
      have baseMatch := listenRow_match alteredMatch state passive noRestore x m rs newName awaitsAfter
        (tcpLocalConfigOf config.receive_bytes) key net rfl valid localAddress
      have listenerMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm listener next :=
        rmi_cold_changed (row := listenRow altered rs) mask true baseMatch
      have last : (final nm).getLast? = some next := by rw [recFinal]; simp [withNext, listening]
      refine ⟨by simpa [final, withNext, listening] using withReads, ?_, ?_⟩
      · rw [same, newFlag]
        exact passive_reset_listen_slot mask rs report oldSlotInv state clean hcloseReport afterAdvice cold last listenerMatch
      · intro _
        rw [same]
        simpa [liveInc, listening] using listenerMatch
    · have closing : after.state = .Closed := congrArg (·.state) same
      have blocked := TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict reads rows conflict awaits
      have reopens := TcpLayerTopHandshakeSynRecvCloseStep.incReopens_snoc_end inc ending init
        oldReopens (matched.syn_recv_not_resumed state) rfl notReopened
      have withReads := hostReads_passive_reset_closed pending.val reads oldRecord matched state notReopened
        action fits dispatch beforeTime blocked endOk reopens
      refine ⟨by simpa [final, withNext, closing] using withReads, ?_, fun notClosed => (notClosed closing).elim⟩
      rw [same, newFlag]
      exact passive_reset_close_slot mask rs report oldSlotInv state hclock afterAdvice cold
  have cleanReopen : Uniq.AllReopenClean (final nm) := by
    intro c member
    rcases members c member with old | rfl | rfl
    · exact (oldFacts c old).1
    · exact endedFacts.1
    · exact liveFacts.1
  have cleanListen : Uniq.AllListenStartClean (final nm) := by
    intro c member
    rcases members c member with old | rfl | rfl
    · exact (oldFacts c old).2.1
    · exact endedFacts.2.1
    · exact liveFacts.2.1
  have endClosed := passive_reset_closed_record pending.val action endOk endPending
    slotRecords.1 newName (by rw [recFinal]; exact List.mem_append_right _ List.mem_cons_self)
    cleanReopen cleanListen times
  have amount : after.reports.abandoned.val = pending.val :=
    congrArg (fun p : conn.Reports => p.abandoned.val) reportStill
  have events : [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)] = es := by
    rw [amount]
  rw [← events]
  refine passive_reset_report_step_rel (cs' := final) (endedInc := ending) (nextInc := liveInc) rel reads rows notBefore due oldSlot state oldRecord matched action
    update arrivalClock stampActual reportFlag (fun a => by rwa [adviceFlag]) ?_ ?_ ?_ ?_
    (by
      rcases disposition with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact clear
      · exact (cold_mask_clear_deferred_iw_bits mask).1)
    settleState freeSelected nonempty reportStill lower (by rw [amount]) keepClosed ?_ ?_
  · rcases disposition with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  · rcases disposition with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  · rcases disposition with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  · rcases disposition with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  · dsimp only
    rw [amount]
    exact ⟨slotRecords.1, fun n ne => by have hn : n ≠ nm := ne; simp [final, csEnd, hn],
      fun c member => (members c member).imp_left fun old => by rwa [oldRecord, List.dropLast_concat],
      endedFacts, liveFacts, slotRecords.2.1, endClosed, slotRecords.2.2,
      fun closed => (keepClosed closed).symm ▸ endClosed⟩
  · dsimp only
    rw [amount]
    intro n c old named member reopen listen _ time
    refine ⟨old.1, old.2.1, fun rec => ?_⟩
    exact TcpLayerTopDataAlign.closed_inc_ackDeadlines_and_finished_of_recoverable
      rec slotRecords.1 named member old.1 reopen listen
      (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le slotRecords.1 time named c member)

#print axioms arrive_passive_reset_report_rel

/-- The records step of a `CloseStep`: the witness `closeCs`, and the slot CLOSED after
the step keeps the other rows' records (`close_rowsInvPlus`). -/
theorem closeStep_recordsStep {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
theorem toListen_closeStep_cm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row2))
    (n' : U64) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    -- `settle_listen`'s close branch: another row listens on an overlapping bound of the
    -- port, and the LISTEN row `listen_again` made is closed in place.
    (hconflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (hclose : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
          { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } = ok row2) :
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
      deferred_at := hda, count := hcnt, other := hother, at_row := hat,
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
theorem arrive_toListen_close_step_rel_cm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row2))
    (n' : U64) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    -- `settle_listen`'s close branch: another row listens on an overlapping bound of the
    -- port, and the LISTEN row `listen_again` made is closed in place.
    (hconflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (hclose : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
          { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } = ok row2) :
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
    hother hat n' hn' cm ch hcold hconflict hclose
  obtain ⟨rel', at', on'⟩ :=
    TcpLayerTopHandshakeSynRecvCloseStep.close_step_rel H hrel hR hRows hNB hDue hb
  exact ⟨rel', at', on', closeStep_recordsStep H hrel hR hRows hNB hDue⟩

/-- `arrive_toListen_close_step_rel_cm` with the cold mask `listen_again` leaves. -/
theorem arrive_toListen_close_step_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row2))
    (n' : U64) (hn' : n'.val ≤ s'.clock.val)
    (hrs : rs.from_tw = false)
    -- `settle_listen`'s close branch: another row listens on an overlapping bound of the
    -- port, and the LISTEN row `listen_again` made is closed in place.
    (hconflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (hclose : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (listenRow { row with now := n' } rs) = ok row2) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ [ev]) :=
  arrive_toListen_close_step_rel_cm rs hrel hR hRows hNB hDue hslot hst hop htw hcs_nm hm hact hxt hb
    hfits hretRoute hdispatch hchallenge hrecv hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother hat
    n' hn' (listenRow { row with now := n' } rs).cold_mask (listenRow { row with now := n' } rs).changed
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_cold { row with now := n' } rs hrs
      (hRows.cold_mask_sound at_ row hslot)) hconflict hclose

#print axioms closeStep_recordsStep
#print axioms toListen_closeStep_cm
#print axioms arrive_toListen_close_step_rel_cm
#print axioms arrive_toListen_close_step_rel

end TcpLayerTopHandshakeSynRecvClose

namespace TcpLayerTopHandshakeSynRecvEndNextCases

open TcpLayerTopHandshakeSynRecvEndNextListenSlot TcpLayerTopHandshakeSynRecvEndNextRel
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

/-- The records step of an `EndNextStep`: the witness `endCs`, the record's next log `d`
the slot's row's, its records from the SYN-RECEIVED row's against its last log (`hnew`,
`endNext_rowsInvPlus`). -/
theorem endNextStep_recordsStep {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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

/-- A passive SYN-RECEIVED row's `toListen` arrival returns it to LISTEN, with the
LISTEN row's cold mask `cm` and `changed` flag as the row's step left them. -/
theorem arrive_toListen_listen_step_rel_cm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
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
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool) (hcm : (cm.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }))
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ [ev]) := by
  intro r t ev
  obtain ⟨h1, h2, h3⟩ := endNext_inc1 hR hRows hrel.clock_inv hslot hst (Or.inl hop) hcs_nm hm hact
    hxt hfits hretRoute hchallenge hrecv
  have H := endNextStep_listen_cm rs hR hRows hslot hst hop htw hcs_nm hm hact hxt hfits
    hdispatch h1 h2 h3 hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother n' hn hn' cm ch hcm hcold hat hrs
    hlisten
  obtain ⟨rel', at', on'⟩ := endNext_step_rel H hrel hR hRows hNB hDue hb
    (fun _ => listenNext_ack inc x m (listenNext_proto hm hst hop htw x m))
  -- The slot is LISTEN after the step: no records to carry.
  have gone : ¬ HasFourTuple
      ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } :
        conn.Conn Bf Rn).state := by
    show ¬ HasFourTuple conn.State.Listen; exact id
  exact ⟨rel', at', on', endNextStep_recordsStep H hrel hR hRows hNB hDue
    (fun _ => TcpLayerTopRowsInvPlus.rowRecords_of_not_four gone)
    (TcpLayerTopRowsInvPlus.SavedEst.of_not_four gone)⟩

/-- A passive SYN-RECEIVED row's `toListen` arrival returns it to LISTEN with the
cold mask `listen_again` leaves. -/
theorem arrive_toListen_listen_step_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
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
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some (listenRow { row with now := n' } rs)))
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ [ev]) :=
  arrive_toListen_listen_step_rel_cm rs hrel hR hRows hNB hDue hslot hst hop htw hcs_nm hm hact hxt hb
    hfits hretRoute hdispatch hchallenge hrecv hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother
    n' hn hn' (listenRow { row with now := n' } rs).cold_mask (listenRow { row with now := n' } rs).changed
    (listenRow_deferred _ rs)
    (listenRow_cold { row with now := n' } rs hrs.1 (hRows.cold_mask_sound at_ row hslot)) hat hrs hlisten

#print axioms endNextStep_recordsStep
#print axioms arrive_toListen_listen_step_rel_cm
#print axioms arrive_toListen_listen_step_rel

end TcpLayerTopHandshakeSynRecvEndNextCases
