import RfcFormTcpCalls.LastRules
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
import TcpLayer.Lemmas.Handshake.SynRecv.EndedLog
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Arrive
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Host
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Rows
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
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
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # A passive SYN-RECEIVED row's reset with queued SEND data: the `TcpTopRel` step

RFC 9293 §3.10.7.4 (second check): a passive SYN-RECEIVED row that takes a
reset returns to LISTEN (`arrive.Conn.listen_again`, the row `listenRow`),
beside any other listener on the port. SEND data still queued is reported
abandoned: the record's log ends with the arrival and the report, and its
next log listens.

`passive_reset_report_step_rel` concludes `TcpTopRel`, `At` and `OnTime`
after the arrival's host events, and the records step.
-/

open TcpLayerTopTimersTickFrame (SlotUpdate) in
open TcpLayerTopTimersTickFrameRe (IncFacts) in
open TcpLayerTopTimersTickLogParts (ClosedIncOk) in
open TcpLayerTopTimersTickSlot (SlotInv) in
open TcpLayerTopTimersTickReads (tickTag) in
/-- A positive abandoned SEND report is carried through the slot written back
after the arrival. -/
theorem passive_reset_report_step_rel {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {slot : Usize}
    {row after : conn.Conn B E} {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (oldSlot : SlotSome mem s slot row) (state : row.state = .SynReceived)
    (oldRecord : cs (slotRecordId slot row) = init ++ [inc])
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (action : x.d.action = .toListen)
    (update : SlotUpdate mem { s with clock := s'.clock } s' slot after)
    (arrivalClock : s'.clock.val = max (callTime now) s.clock.val) (stamp : x.t = s'.clock.val)
    (reportFlag : s'.reports_owed = (after.reports.pending || s.reports_owed))
    (adviceFlag : s.advice_owed = true → s'.advice_owed = true)
    (generation : after.generation = row.generation) (ends : after.ends = row.ends)
    (bound : after.bound = row.bound) (reset : after.reset = row.reset)
    (places : TcpLayerTopStart.placesOf laws after = TcpLayerTopStart.placesOf laws row)
    (deferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (settled : after.state = .Listen ∨ after.state = .Closed)
    (nonempty : 0 < row.send_buffer.len.val)
    (reports : after.reports = { row.reports with
      abandoned := core.num.U64.saturating_add row.reports.abandoned
        (UScalar.cast .U64 row.send_buffer.len), pending := true })
    (lower : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    {cs' : Nat → List (Inc Msg)} {endedInc nextInc : Inc Msg}
    (endedRecord : endedInc = TcpLayerTopTimersTickReturnReads.endIncWith inc [.received x m]
      (.report x.t (.abandoned after.reports.abandoned.val)))
    (nextAgreed : nextInc.agreed = inc.agreed)
    (closedRecord : after.state = .Closed → nextInc = endedInc)
    (closes : after.state = .Closed → RowEnd (bufLaw laws) after (cs' (slotRecordId slot row)))
    (history : TcpLayerTopTimersTickFrameRe.ReincarnationHistory (toHostLog l)
      (toHostLog [endEv (slotRecordId slot row) inc.pair x m,
        .queueReport (slotRecordId slot row) x.t (.abandoned after.reports.abandoned.val)])
      cs cs' (slotRecordId slot row))
    (histories :
      let nm := slotRecordId slot row
      let report := Report.abandoned after.reports.abandoned.val
      let es := [endEv nm inc.pair x m, .queueReport nm x.t report]
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      (∀ n, n ≠ nm → cs' n = cs n) ∧
      (∀ c ∈ cs' nm, c ∈ (cs nm).dropLast ∨ c = endedInc ∨ c = nextInc) ∧
      IncFacts endedInc ∧ IncFacts nextInc ∧
      SlotInv laws (config.places (slotRecordId slot row)) key cookieKey deviceMtu cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed slot after ∧
      ClosedIncOk config key cookieKey deviceMtu (l ++ es) nm endedInc ∧
      (after.state ≠ .Closed → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) nm after nextInc) ∧
      (after.state = .Closed → ClosedIncOk config key cookieKey deviceMtu (l ++ es) nm nextInc))
    (olderEnded :
      let es := [endEv (slotRecordId slot row) inc.pair x m,
        .queueReport (slotRecordId slot row) x.t (.abandoned after.reports.abandoned.val)]
      ∀ n c, ClosedIncOk config key cookieKey deviceMtu l n c → n ∈ names (toHostLog (l ++ es)) → c ∈ cs' n →
        Uniq.AllReopenClean (cs' n) → Uniq.AllListenStartClean (cs' n) → Uniq.SynsWsConsistent c.proto →
        (∀ e ∈ toHostLog (l ++ es), ∀ t, e.time = some t →
          t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) →
        ClosedIncOk config key cookieKey deviceMtu (l ++ es) n c) :
    let nm := slotRecordId slot row
    let es := [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)]
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := form.clock l now
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
      form.At t es ∧ OnTime form l es t t ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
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
  have unmatched : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es) (tcpCookieTags cookieKey) := by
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
  have used := rows.paws_used.of_last matched.in_names oldRecord
  have endedCovers : TcpProtoSpec.HostCalls.SendsCover endedInc.agreed endedInc.proto := by
    rw [endedRecord]
    exact TcpLayerTopTimersTickReads.sendsCover_extendMany
      (rows.sends_covered.of_last matched.in_names oldRecord)
  have nextCovers : TcpProtoSpec.HostCalls.SendsCover nextInc.agreed nextInc.proto := by
    rcases settled with listening | closed
    · have next := histories.2.2.2.2.2.2.2.1 (by rw [listening]; nofun)
      rw [(next.listen_sync listening).2.2.1]
      exact TcpProtoSpec.HostCalls.SendsCover.nil
    · rw [closedRecord closed]
      exact endedCovers
  have endedFirst : TakesFirst endedInc.agreed endedInc.proto := by
    have grown : endedInc.proto = inc.proto ++ [.received x] := by
      rw [endedRecord]; exact TcpLayerTopTimersTickReads.proto_extendMany inc _
    rw [grown, show endedInc.agreed = inc.agreed by rw [endedRecord]; rfl]
    exact (rows.first_values.of_last matched.in_names oldRecord).grow fun none_ =>
      (peerSyn_passed (.inr (by rw [action]; nofun))).trans none_
  have nextFirst : TakesFirst nextInc.agreed nextInc.proto := by
    rcases settled with listening | closed
    · have next := histories.2.2.2.2.2.2.2.1 (by rw [listening]; nofun)
      rw [(next.listen_sync listening).2.2.1]
      exact .nil
    · rw [closedRecord closed]
      exact endedFirst
  have out := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_arrival_clock
    (paws := ⟨by rw [endedRecord]; exact used, by rw [nextAgreed]; exact used⟩)
    (sends := ⟨endedCovers, nextCovers⟩)
    (firsts := ⟨endedFirst, nextFirst⟩)
    (xs := tags) (es := es) (next := h ++ [.below b]) (cs' := cs') (ie := endedInc) (cn := nextInc)
    (hdtw := fun _ _ hb => (hb deferred).elim) (none_ := by simp [es, endEv])
    (unanswered := (QueuesResets.of_refused (by simp [action])).cons (.of_none rfl) |>.unanswered) rel reads rows notBefore due oldSlot update clk latest
    (by rw [arrivalClock]; exact rel.clock_inv.call_max_lt_far now)
    (fun _ => flag) adviceFlag generation ends bound reset (by rw [state]; trivial)
    (settled.imp_right Or.inr) (fun _ impossible => (impossible deferred).elim) rfl
    (OnlyLogged.taggedList (tags := tags) fun tag member e shape => by
      change tag ∈ [_, _] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> cases shape
      · exact neverLogged_received (by simp [action])
      · rfl)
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
    pend history histories olderEnded unmatched
    (lastRulesOk_append rel.kept.allowed.2.2.2.2.2.2
      (by intro e he; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl)
      (by intro e he; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl))
    keep
  have atClock : t = s'.clock.val := by
    change max (callTime now) (form.latest l) = s'.clock.val
    rw [arrivalClock, ← rel.clock_inv.clock_eq]
  obtain ⟨post, postReads, postRows, postNotBefore, postDue, otherRecords⟩ := out
  -- The slot is LISTEN or CLOSED after the step: the other rows keep their records.
  have recordsStep : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) :=
    ⟨cs', postReads, postRows, postNotBefore, postDue, fun hold =>
      TcpLayerTopRowsInvPlus.recordsInv_gone hold update.count update.other oldSlot update.at_row
        (by rcases settled with h0 | h0 <;> rw [h0] <;> exact id) otherRecords
        (fun _ => by
          rw [show slotRecordId slot after = slotRecordId slot row by unfold slotRecordId; rw [generation]]
          exact settled.elim .of_listen closes)⟩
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
    exact TcpLayerTopHandshakeSynRecvEndedLog.ended_ack_of_arrival matched oldRecord action
      (stamp.trans atClock.symm) (fun _ member => List.mem_append_left _ member)
      reads rows rel.clock_inv recoverable
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
    rel.clock_inv reads rows post.clock_inv post.host_queue postReads postRows
    (fun _ member => List.mem_append_left _ member)
    (by rw [atClock]; exact rel.clock_inv.clock_eq.symm.le.trans clk)
    (by rw [atClock, latest]) ?_ ?_ unmatched
    (lastRulesOk_append (TcpLayerTopRecoverable.lastRulesOk_of_recoverable recoverable) (by intro e he; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl)
      (by intro e he; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl))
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
    have oldUnowned : ¬ ActiveRowOwns deviceMtu mem laws s l n current := by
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

open TcpLayerTopTimersTickSlot (SlotInv) in
open TcpLayerTopHandshakeSynRecvToListen (listenNext) in
/-- The returned listener preserves all native slot reads with its report
already set on the row. -/
theorem passive_reset_listen_slot {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {i : Usize}
    {clock eff : U64} {ro ao newAdvice : Bool} {row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (mask : U8) (changed : Bool) (rs : conn.ReopenState) (reports : conn.Reports)
    (old : SlotInv laws config key cookieKey deviceMtu cs l clock ro ao i row)
    (state : row.state = .SynReceived)
    (clean : rs.from_tw = false)
    (closeReport : reports.close = row.reports.close)
    (advice : newAdvice = false → row.retrans.negative_advice_owed = false) :
    let altered := { row with now := eff, reports := reports, changed := changed }
    let listener := { listenRow altered rs with incarnation.cold_mask := mask }
    ColdMaskSound listener →
    (cs' (slotRecordId i row)).getLast? = some (listenNext inc x m) →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId i row) listener (listenNext inc x m) →
    SlotInv laws config key cookieKey deviceMtu cs' l' eff true newAdvice i listener := by
  intro altered listener cold last matched
  exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow_with_mask
    (l' := l') (X := altered) (ro' := true) mask old state clean rfl rfl closeReport rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (fun impossible => by cases impossible) advice cold last matched

open TcpLayerTopTimersTickReads (extendMany_log) in
open TcpLayerTopTimersTickReturnReads (endIncWith) in
open TcpLayerTopTimersTickLogParts (ClosedIncOk) in
/-- A validated report leaves the ended reset record's protocol and timer
obligations closed. The timed checks read the actual post-arrival host log. -/
theorem passive_reset_closed_record {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} (octets : Nat)
    (action : x.d.action = .toListen)
    (noPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m, .report x.t (.abandoned octets)]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (named : nm ∈ names (toHostLog l))
    (member : endIncWith inc [.received x m] (.report x.t (.abandoned octets)) ∈ cs nm)
    (reopenClean : Uniq.AllReopenClean (cs nm)) (listenClean : Uniq.AllListenStartClean (cs nm))
    (time : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) :
    ClosedIncOk config key cookieKey deviceMtu l nm (endIncWith inc [.received x m] (.report x.t (.abandoned octets))) := by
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
  obtain ⟨net, network, _, _⟩ := (reads.1 nm named).incOk after member
  refine ClosedIncOk.of_ended ended network ?_ ?_ ?_ ?_
  · change owedReplies inc.agreed after.proto = []
    rw [afterProto]
    exact TcpLayerTopHandshakeSynRecvToListen.owedReplies_snoc_toListen _ _ _ action
  · change pendingAbort inc.agreed after.proto = false
    rw [afterProto]
    exact TcpLayerTopHandshakeSynRecvToListen.pendingAbort_snoc_received _ _ _
  · change NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries after.log) inc.start.isReopened
      (after.own.any Ev.isRebuilt)
    rw [afterLog]
    exact_flag noPending
  · intro recoverable
    exact TcpLayerTopDataAlign.closed_inc_ackDeadlines_and_finished_of_recoverable
      recoverable reads named member ended reopenClean listenClean
      (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le reads time named after member)

end TcpLayerTopHandshakeSynRecvClose

namespace TcpLayerTopHandshakeSynRecvEndNextCases

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {d : Inc Msg}
    (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hnew : TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) row (init ++ [inc]) →
      TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) row' d)
    (hretry : TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row' ((init ++ [endInc inc x m]) ++ [d])) :
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s'
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) :=
  have hR' := TcpLayerTopHandshakeSynRecvEndNextHost.endNext_hostReads H hR hRows.handOffs_complete hrel.clock_inv
  have hclk' := TcpLayerTopHandshakeSynRecvEndNextHost.endNext_clock H hrel.clock_inv
  have hreop' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_reopClean H hRows
  have hRows' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_rowsInv H hR hRows (fun _ hnm0 _ hinc0 hend =>
    TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hclk' hR' hreop'
      (TcpLayerTopHandshakeSynRecvEndNextRows.endNext_listenClean H hRows) hnm0 hinc0 hend)
  have hNB' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_notBefore H hRows hNB
  ⟨_, hR', hRows', hNB', TcpLayerTopHandshakeSynRecvEndNextRows.endNext_due H hRows hDue hR' hRows' hNB',
    fun hold => by
      refine TcpLayerTopRowsInvPlus.recordsInv_step hold H.count H.other
        (fun n different => by simp [endCs, different]) H.slot H.at_row ?_
        (fun _ => .of_open fun closed => H.next_state.elim
          (fun state => nomatch state.symm.trans closed)
          (fun state => nomatch state.symm.trans closed))
      intro old
      rw [H.cs_nm] at old
      rw [TcpLayerTopHandshakeSynRecvEndNextHost.endNext_recId H]
      rw [show endCs cs (slotRecordId at_ row) init inc x m d (slotRecordId at_ row) =
        (init ++ [endInc inc x m]) ++ [d] by simp [endCs]]
      exact TcpLayerTopRowsInvPlus.LastRecords.snoc (hnew old)
        (fun _ waiting => H.next_state.elim
          (fun state => by rw [state] at waiting; cases waiting)
          (fun state => by rw [state] at waiting; cases waiting)) (hretry old)
        (expiry := by
          intro silent _ listening
          have tw := H.next_state.resolve_left listening
          have four : HasFourTuple row'.state := by rw [tw]; trivial
          obtain ⟨c, last, matched, _⟩ := (H.slot_wf.connected four).matched
          obtain rfl : d = c := Option.some.inj last
          obtain ⟨_, _, _, trace⟩ := H.d_ok
          exact (H.not_syn_sent (TcpLayerTopRowsInvPlus.synSent_of_silent four trace.1 matched.phase_eq silent)).elim)⟩

#print axioms endNextStep_recordsStep
end TcpLayerTopHandshakeSynRecvEndNextCases
