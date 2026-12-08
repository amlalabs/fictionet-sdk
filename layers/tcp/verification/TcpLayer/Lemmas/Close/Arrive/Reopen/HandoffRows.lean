import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffHost
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Close.Arrive.Rfc.HostReadsHandoffDonor
import TcpLayer.Lemmas.Timers.Tick.Close.Inc

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRecoverable
open TcpLayerTopTimersTickReads (extendMany)
open TcpLayerTopHandshakeHostLog (incAt_append_left)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveHandoff

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv TcpLayerTopCloseArriveReopen
open TcpProtoSpec.HostCalls

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : memory.Config} {tcpKey : Array U8 32#usize}
  {host final : Tcp M B E R O} {donor listener : Usize}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
  {cs after : Nat → List (Inc Msg)} {l lf : List (CallsEv Msg)}

private theorem handoff_close_at_boundary
    {log : List (HostEv Msg)} {donorId listenerId reportTime : Nat}
    {close receive : Tagged Msg} {rx : Rx} {more : RecvMore}
    (received : receive.ev = .entry (.received rx more))
    (i n : Nat) (tag : Tagged Msg) (t : Nat) (new : log.length ≤ i)
    (atTag : (log ++ [.conn donorId close, .conn listenerId receive,
      .conn donorId (reportTag reportTime .closedNormally)])[i]? = some (.conn n tag))
    (closes : tag.ev = .entry (.wire (.closed t .handOff))) : i = log.length := by
  rw [List.getElem?_append_right new] at atTag
  have bound := (List.getElem?_eq_some_iff.mp atTag).1
  simp only [List.length_cons, List.length_nil] at bound
  by_cases first : i = log.length
  · exact first
  · by_cases second : i - log.length = 1
    · rw [second] at atTag
      have same : receive = tag := (HostEv.conn.inj (Option.some.inj atTag)).2
      subst tag
      rw [received] at closes
      cases closes
    · have third : i - log.length = 2 := by omega
      rw [third] at atTag
      have same : reportTag reportTime .closedNormally = tag :=
        (HostEv.conn.inj (Option.some.inj atTag)).2
      subst tag
      cases closes

/-- The final record map reads the donor's former sender state and the
listener's original SYN at the same host offsets after the report. -/
theorem handoff_reported_receipt
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs)
    {donorPre listenerPre : List (Inc Msg)} {prevInc waiting : Inc Msg}
    {bound : conn.Bound} {agreed : Agreed} (rx : Rx) (more : RecvMore)
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (donorRecord : cs (slotRecordId donor previous) = donorPre ++ [prevInc])
    (listenerRecord : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (selection : firstMatchingListener cs (toHostLog l) prevInc.pair = some (slotRecordId listener next))
    (quiet : waiting.proto = [])
    (listenerEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (passive : listens waiting.log = true)
    (process : rx.d.action = .process)
    (fresh : twSynMayReopen rx.d.timestampOffer prevInc.agreed prevInc.proto rx.seg = true) :
    let close := closeTag (Message := Msg) rx.t .handOff
    let receive : Tagged Msg := ⟨some prevInc.pair, none, .entry (.received rx more)⟩
    let report := reportTag rx.t .closedNormally
    let opened : Inc Msg := { waiting with
      pair := prevInc.pair, agreed := agreed, own := waiting.own ++ [receive.ev] }
    let donorFinal := extendMany prevInc [close.ev, report.ev]
    HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next) cs after l lf
      close receive report →
    after (slotRecordId donor previous) = donorPre ++ [donorFinal] →
    after (slotRecordId listener next) = listenerPre ++ [opened] →
    ∃ receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted)
      (total listenerPre) opened,
      receipt.index = (toHostLog l).length ∧ receipt.previous.agreed = prevInc.agreed ∧
        receipt.previousLog = prevInc.log := by
  dsimp only
  intro frame donorAfter listenerAfter
  have different : slotRecordId donor previous ≠ slotRecordId listener next :=
    TcpLayerTopFrameHost.other_id_ne (row := next) donor previous run.distinct.symm
  have records : after = fun n =>
      if n = slotRecordId listener next then listenerPre ++ [{ waiting with
        pair := prevInc.pair, agreed := agreed, own := waiting.own ++ [.entry (.received rx more)] }]
      else if n = slotRecordId donor previous then donorPre ++
        [extendMany prevInc [(closeTag rx.t .handOff).ev, (reportTag rx.t .closedNormally).ev]]
      else cs n := by
    funext n
    by_cases nl : n = slotRecordId listener next
    · subst n
      rw [ite_eq_left rfl]
      exact listenerAfter
    · rw [ite_eq_right nl]
      by_cases nd : n = slotRecordId donor previous
      · subst n
        rw [ite_eq_left rfl]
        exact donorAfter
      · rw [ite_eq_right nd]
        exact frame.other_records nd nl
  rw [frame.log_append, records, AcceptedHandoff.listener_record_id mem run]
  obtain ⟨receipt, boundary, donorRead, donorLog⟩ := handoff_pair_receipt (agreed := agreed)
    rx more bound reads donorNamed listenerNamed donorRecord listenerRecord different selection quiet listenerEntries
    passive process fresh [(reportTag rx.t .closedNormally).ev]
    [.conn (slotRecordId donor previous) (reportTag rx.t .closedNormally)]
  exact ⟨receipt, boundary, congrArg (·.agreed) donorRead, donorLog⟩

/-- The paired writes carry the earlier inherited sequence floors and install
the selected donor's floor on the newly accepted listener. -/
theorem handoff_floor_after
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey host cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs)
    {donorPre listenerPre : List (Inc Msg)} {prevInc waiting opened : Inc Msg}
    {close receive : Tagged Msg} {bound : conn.Bound} {reportTime : Nat}
    {rx : Rx} {more : RecvMore}
    (received : receive.ev = .entry (.received rx more))
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (donorRecord : cs (slotRecordId donor previous) = donorPre ++ [prevInc])
    (listenerRecord : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (listenerAfter : after (slotRecordId listener next) = listenerPre ++ [opened])
    (listenerEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive (reportTag reportTime .closedNormally))
    (donorAfter : after (slotRecordId donor previous) = donorPre ++
      [extendMany prevInc [close.ev, .entry (.report reportTime .closedNormally)]])
    (receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted)
      (total listenerPre) opened)
    (boundary : receipt.index = (toHostLog l).length)
    (donorFloor : UInt32.ofNat ((accepted.reopen.prev_max.val - 1) % 4294967296) =
      (sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1) :
    HandoffIsnFloor mem laws final after lf := by
  have append := frame.log_append
  refine handoffIsnFloor_append_cases rows.handoff_isn_floor rows.handOffs_complete append
    (fun _ _ _ _ atTag closes => handoff_prior_donor_current reads donorNamed listenerNamed donorRecord
      listenerRecord listenerAfter donorAfter (fun _ nd nl => frame.other_records nd nl)
      listenerEntries atTag closes)
    ?_ (AcceptedHandoff.floor_at_new_pair mem run receipt boundary
      (fun i n tag t new atTag closes => handoff_close_at_boundary received i n tag t new
        (append ▸ atTag) closes) donorFloor)
  intro j row inc active i donorId oldClose time oldReceive atTag closes paired chosen _
  rcases AcceptedHandoff.slot_cases mem run active.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨nd, nl, _⟩
  · exact (active.2.1 run.donor_closed).elim
  · rw [AcceptedHandoff.listener_record_id mem run] at paired chosen
    have earlier := handoff_prior_listener_index reads listenerNamed listenerRecord listenerEntries
      atTag closes paired
    rw [listenerAfter, incAt_append_left listenerPre [opened] earlier] at chosen
    have member := incAt_mem _ _ _ chosen
    have oldReads := (reads.1 _ listenerNamed).2.1
    rw [listenerRecord] at oldReads
    have endedBefore := Uniq.ended_of_mem_init_linked listenerPre waiting oldReads inc member
    exact (Bool.false_ne_true (active.2.2.2.not_ended.symm.trans endedBefore)).elim
  · have otherDonor := TcpLayerTopFrameHost.other_id_ne (row := previous) j row nd
    have otherListener := TcpLayerTopFrameHost.other_id_ne (row := next) j row nl
    have old := AcceptedHandoff.active_other_before mem run frame nd nl active
    rw [frame.other_records otherDonor otherListener] at chosen
    exact ⟨j, row, inc, old, rfl, rfl, id, chosen⟩

/-- The donor report leaves the peer-visible history at its handoff close. -/
theorem handoff_reported_proto (inc : Inc Msg) (t : Nat) :
    (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]).proto =
      inc.proto ++ [.closed t .handOff] := by
  rw [TcpLayerTopTimersTickReads.proto_extendMany]
  rfl

/-- The retired donor keeps the earlier SYN options and starts afresh if its
slot is opened again. -/
theorem handoff_donor_inc_facts {inc : Inc Msg} (t : Nat)
    (before : TcpLayerTopTimersTickFrameRe.IncFacts inc) :
    TcpLayerTopTimersTickFrameRe.IncFacts
      (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]) := by
  have proto := handoff_reported_proto inc t
  apply TcpLayerTopTimersTickCloseInc.incFacts_of_close (inc := inc)
    (terminal := extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev])
    before.1 before.2.2 proto
  unfold nextStart
  rw [show (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]).toConn.proto =
    inc.proto ++ [.closed t .handOff] from proto, List.getLast?_concat]
  rfl

/-- The donor's report discharges its terminal obligations in the final
host history. The timed read comes from the shared closed-record proof. -/
theorem handoff_donor_closed_inc
    {inc : Inc Msg} {n t : Nat}
    (clock : ClockInv mem laws config.receive_bytes tcpKey final lf)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog lf) after)
    (facts : ∀ n ∈ names (toHostLog lf), ∀ c ∈ after n,
      TcpLayerTopTimersTickFrameRe.IncFacts c)
    (named : n ∈ names (toHostLog lf))
    (member : extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev] ∈ after n)
    (done : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]).log)
      inc.start.isReopened) :
    TcpLayerTopTimersTickLogParts.ClosedIncOk config tcpKey lf n
      (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]) := by
  obtain ⟨net, route, _, _⟩ := (reads.1 n named).incOk _ member
  have terminal := handoff_reported_proto inc t
  have endedNow : ended (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]).proto =
      true := by
    rw [terminal]
    exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  refine TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended endedNow route ?_ ?_ done
    (fun _ _ _ _ _ => Or.inr (Or.inr endedNow)) (fun _ _ _ _ _ _ _ => Or.inr endedNow)
    (TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv clock reads
      (fun n seen c inRecord => (facts n seen c inRecord).1)
      (fun n seen c inRecord => (facts n seen c inRecord).2.1) named member endedNow)
  · rw [terminal]
    exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _
  · rw [terminal]
    exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _

/-- The paired row writes reuse the native terminal and passive-open slot
facts. The records supply only the history clauses they own. -/
theorem handoff_rows_body
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey host cs l)
    (donorSlot : SlotSome mem host donor previous)
    (donorTuple : HasFourTuple previous.state) (listenerEnds : accepted.ends = previous.ends)
    (donorFacts : TcpLayerTopTimersTickSlot.SlotInv laws config tcpKey after lf
      final.clock final.reports_owed final.advice_owed donor closed)
    (recipientClauses : RowClauses laws config tcpKey prepared)
    (recipientWf : RowSlotWf laws config (after (slotRecordId listener accepted)).getLast?
      lf (slotRecordId listener accepted) prepared)
    (recipientPassive : prepared.opened = .Passive)
    (issuance : prepared.incarnation.isn = .Due ∧ prepared.send.max = prepared.send.iss)
    {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive report)
    (recordFacts : ∀ n ∈ names (toHostLog lf), ∀ inc ∈ after n,
      TcpLayerTopTimersTickFrameRe.IncFacts inc)
    (closedFacts : ∀ n ∈ names (toHostLog lf), ∀ inc ∈ after n,
      ¬ ActiveRowOwns mem laws final lf n inc →
        TcpLayerTopTimersTickLogParts.ClosedIncOk config tcpKey lf n inc) :
    RowsBody mem laws config tcpKey final after lf := by
  refine
    { count_ok := ?_
      rows := ?_
      reopen_no_syn_data := fun n named inc member => (recordFacts n named inc member).1
      listen_start_clean := fun n named inc member => (recordFacts n named inc member).2.1
      all_syns_ws := fun n named inc member => (recordFacts n named inc member).2.2
      slot_wf := ?_
      closed_inc_ended := closedFacts
      unique_tcb := fun _ _ _ _ different a b fa fb =>
        AcceptedHandoff.unique_tcb mem run rows donorSlot donorTuple listenerEnds different a b fa fb
      reopen_saved_sync := ?_ }
  · obtain ⟨count, readCount, bound⟩ := rows.count_ok
    exact ⟨count, run.count.trans readCount, bound⟩
  · intro i row slot
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, _, other⟩
    · subst row
      exact donorFacts.toRowClauses
    · subst row
      exact AcceptedHandoff.listener_clauses mem run recipientClauses
    · exact rows.rows i row other
  · intro i row slot
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨isDonor, eq⟩ | ⟨isListener, eq⟩ | ⟨nd, nl, _⟩
    · subst i
      subst row
      exact donorFacts.slot_wf
    · subst i
      subst row
      exact AcceptedHandoff.listener_slot_wf mem run recipientWf
    · exact AcceptedHandoff.slot_wf_other mem run rows frame nd nl slot
  · intro i row inc active inherited
    rcases AcceptedHandoff.slot_cases mem run active.slot with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨nd, nl, _⟩
    · subst row
      exact (active.live run.donor_closed).elim
    · subst row
      obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ accepted run.listener_refresh
      exact ⟨run.listener_state, by rw [shape]; exact recipientPassive,
        Or.inl (by rw [shape]; exact issuance)⟩
    · exact rows.reopen_saved_sync i row inc (AcceptedHandoff.active_other_before mem run frame nd nl active) inherited

/-- The completed arrival marks only the accepted listener as the new recipient.
Earlier recipients keep their evidence after the donor report. -/
theorem handoff_rows_inv
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey host cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs)
    (body : RowsBody mem laws config tcpKey final after lf)
    {donorPre listenerPre : List (Inc Msg)} {prevInc waiting opened : Inc Msg}
    {close receive : Tagged Msg} {bound : conn.Bound} {agreed : Agreed} {rx : Rx} {more : RecvMore}
    {reportTime : Nat}
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (donorRecord : cs (slotRecordId donor previous) = donorPre ++ [prevInc])
    (listenerRecord : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (openedEq : opened = { waiting with
      pair := prevInc.pair, agreed := agreed, own := waiting.own ++ [receive.ev] })
    (listenerAfter : after (slotRecordId listener next) = listenerPre ++ [opened])
    (quiet : waiting.proto = [])
    (listenerEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (received : receive.ev = .entry (.received rx more))
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive (reportTag reportTime .closedNormally))
    (donorAfter : after (slotRecordId donor previous) = donorPre ++
      [extendMany prevInc [close.ev, .entry (.report reportTime .closedNormally)]])
    (receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted)
      (total listenerPre) opened)
    (boundary : receipt.index = (toHostLog l).length)
    (donorFloor : UInt32.ofNat ((accepted.reopen.prev_max.val - 1) % 4294967296) =
      (sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1) :
    RowsInv mem laws config tcpKey final after lf := by
  let log := toHostLog l
  let donorId := slotRecordId donor previous
  let listenerId := slotRecordId listener next
  let report := reportTag reportTime .closedNormally
  have append : toHostLog lf = log ++ [.conn donorId close, .conn listenerId receive, .conn donorId report] :=
    frame.log_append
  have oldName {n : Nat} (named : n ∈ names (toHostLog lf)) : n ∈ names log := by
    rw [append, TcpLayerTopFrameToListen.mem_names_append] at named
    rcases named with named | appended
    · exact named
    · simp only [names, List.mem_cons, List.not_mem_nil, or_false] at appended
      rcases appended with rfl | rfl | rfl
      · exact donorNamed
      · exact listenerNamed
      · exact donorNamed
  refine rows.keep (fun _ _ => oldName) body (gen := by rw [run.host_frame])
    (complete := by
      have pairedLog : toHostLog frame.receiveCalls = log ++ [.conn donorId close, .conn listenerId receive] := by
        rw [frame.receive_log, frame.close_log, List.append_assoc]
        rfl
      rw [frame.report_log, pairedLog]
      exact TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne
        (TcpLayerTopFrameToListen.handOffsComplete_append_pair
          rows.handOffs_complete donorId listenerId close receive rx more received)
        (fun _ impossible => by cases impossible))
    (recipient := ?_)
    (floor := handoff_floor_after run rows reads received donorNamed listenerNamed donorRecord listenerRecord
      listenerAfter listenerEntries frame donorAfter receipt boundary donorFloor)
  intro i row inc active reopened
  rcases AcceptedHandoff.slot_cases mem run active.slot with ⟨_, isClosed⟩ | ⟨isListener, isAccepted⟩ | ⟨nd, nl, _⟩
  · subst row
    exact (active.live run.donor_closed).elim
  · subst i
    subst row
    have listenerIdEq : slotRecordId listener accepted = listenerId := AcceptedHandoff.listener_record_id mem run
    have finalRecord : after (slotRecordId listener accepted) = listenerPre ++ [opened] := by
      rw [listenerIdEq]
      exact listenerAfter
    have latest := active.latest
    rw [finalRecord, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at latest
    have sameInc := Option.some.inj latest
    subst inc
    have oldReads := (reads.1 _ listenerNamed).linked
    rw [listenerRecord] at oldReads
    refine TcpLayerTopHandshakeSynRecvToListen.handoff_listener_observation finalRecord (fun member => ?_)
      (by simpa only [foldl_own_length_eq, Nat.zero_add, total] using receipt)
    have endedBefore := Uniq.ended_of_mem_init_linked listenerPre waiting oldReads opened member
    exact Bool.false_ne_true (active.matched.not_ended.symm.trans endedBefore)
  · have otherDonor := TcpLayerTopFrameHost.other_id_ne (row := previous) i row nd
    have otherListener := TcpLayerTopFrameHost.other_id_ne (row := next) i row nl
    have old := AcceptedHandoff.active_other_before mem run frame nd nl active
    have same := frame.other_records otherDonor otherListener
    rw [append, hostHandedOff_append_same same ?_ ?_ ?_ inc (List.mem_of_getLast? active.latest)]
    · exact rows.handoff_recipient i row inc old reopened
    · intro j n tag time recipient seen closes paired
      by_cases earlier : j < log.length
      · rw [List.getElem?_append_left earlier] at seen
        exact rows.handOffs_complete j n tag time seen closes
      · have atBoundary := handoff_close_at_boundary received j n tag time (Nat.le_of_not_lt earlier) seen closes
        rw [atBoundary, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at paired
        exact (otherListener (HostEv.conn.inj (Option.some.inj paired)).1.symm).elim
    · intro j n tag time _ seen closes
      exact handoffRead_eq_of_current_key (handoff_prior_donor_current reads donorNamed listenerNamed
        donorRecord listenerRecord listenerAfter donorAfter
        (fun _ nd nl => frame.other_records nd nl) listenerEntries seen closes)
    · intro j _ n _
      have reading := handoff_prefix_record reads donorNamed listenerNamed donorRecord listenerRecord
        (listenerAfter.trans (congrArg (fun opened => listenerPre ++ [opened]) openedEq))
        donorAfter (fun _ nd nl => frame.other_records nd nl) quiet listenerEntries j n
      exact congrArg (·.listening) reading

/-- The two slot writes keep the host clock and owed-ring geometry. The
changed slots supply their own clock facts, and all other slots read the old
clock invariant through the unchanged-slot frame. -/
theorem handoff_clock_inv {start : Tcp M B E R O}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : ClockInv mem laws config.receive_bytes tcpKey start l)
    (hostStep : host = { start with clock := host.clock, rows := host.rows })
    (sameRows : TcpLayerTopCloseArriveUntaken.SameRows mem host.rows start.rows)
    (advanced : start.clock.val ≤ host.clock.val)
    (recent : host.clock.val = (tcpHostForm config.receive_bytes tcpKey).latest lf)
    (ordered : NonDecreasing lf)
    (timestamp : ∀ e ∈ toHostLog lf, ∀ t, e.time = some t → t ≤ host.clock.val)
    (belowFar : host.clock.val < seq.FAR.val)
    (donorFacts : TcpLayerTopTimersTickSlot.SlotInv laws config tcpKey after lf
      final.clock final.reports_owed final.advice_owed donor closed)
    (acceptedNow : accepted.now.val ≤ host.clock.val)
    (acceptedHold : EcnHoldClock accepted host.clock) :
    ClockInv mem laws config.receive_bytes tcpKey final lf := by
  have closedClock : final.clock = host.clock := by rw [run.host_frame]
  have clocks : start.clock.val ≤ final.clock.val := by rwa [closedClock]
  have counts := run.count.trans sameRows.1
  have oldSlot {i : Usize} {row : conn.Conn B E}
      (slot : SlotSome mem host i row) : SlotSome mem start i row := by
    obtain ⟨count, readCount, bound, readRow⟩ := slot
    exact ⟨count, sameRows.1.symm.trans readCount, bound, (sameRows.2 i).symm.trans readRow⟩
  refine before.frame [.rows, .log, .clock] ?_ ?_
  · clock_same <;> rw [run.host_frame, hostStep]
  · clock_rest
    case non_decreasing => exact ordered
    case clock_eq => exact (congrArg UScalar.val closedClock).trans recent
    case host_time_le =>
      rw [closedClock]
      exact timestamp
    case row_now_le =>
      intro i row slot
      rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, other⟩
      · exact donorFacts.row_now_le
      · rwa [closedClock]
      · exact (before.row_now_le _ _ (oldSlot other)).trans clocks
    case row_ecn_hold_clock =>
      intro i row slot
      rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, other⟩
      · exact donorFacts.row_ecn_hold_clock
      · rw [closedClock]
        exact acceptedHold
      · exact (before.row_ecn_hold_clock _ _ (oldSlot other)).clock_mono clocks
    case row_fresh_isn =>
      intro i row slot
      rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, other⟩
      · exact donorFacts.row_fresh_isn
      · exact FreshIsnClock.of_reopened (congrArg conn.ReopenState.from_tw run.listener_inherits)
      · exact (before.row_fresh_isn _ _ (oldSlot other)).clock_mono clocks
    case clock_lt_far =>
      rw [closedClock]
      exact belowFar


/-- The concrete close, receive and report events share the call's clock. -/
theorem handoff_call_clock_inv {start : Tcp M B E R O}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : ClockInv mem laws config.receive_bytes tcpKey start l)
    (hostStep : host = { start with clock := host.clock, rows := host.rows })
    (sameRows : TcpLayerTopCloseArriveUntaken.SameRows mem host.rows start.rows)
    (advanced : start.clock.val ≤ host.clock.val)
    (rx : Rx) (more : RecvMore) (atClock : host.clock.val = rx.t)
    (belowFar : host.clock.val < seq.FAR.val)
    (donorFacts : TcpLayerTopTimersTickSlot.SlotInv laws config tcpKey after
      (l ++ handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
        (endsToPair accepted.ends) rx more) final.clock final.reports_owed final.advice_owed donor closed)
    (acceptedNow : accepted.now.val ≤ host.clock.val)
    (acceptedHold : EcnHoldClock accepted host.clock) :
    ClockInv mem laws config.receive_bytes tcpKey final
      (l ++ handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
        (endsToPair accepted.ends) rx more) := by
  let events := handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
    (endsToPair accepted.ends) rx more
  let form := tcpHostForm config.receive_bytes tcpKey
  have oldTime : form.latest l ≤ rx.t := by
    change (tcpHostForm config.receive_bytes tcpKey).latest l ≤ rx.t
    rw [← before.clock_eq, ← atClock]
    exact advanced
  have eventsTime : form.latest events = rx.t := by
    change max rx.t (max rx.t (max rx.t 0)) = rx.t
    simp
  have recent : host.clock.val = form.latest (l ++ events) := by
    rw [atClock, TcpLayerTopCloseLog.latest_append, eventsTime, Nat.max_eq_right oldTime]
  have ordered : NonDecreasing (l ++ events) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list before.non_decreasing
      (fun e member t time => (TcpLayerTopCloseLog.time_le_latest _ _ l e member t time).trans oldTime)
      (fun _ member => handoffEvents_time member)
  refine handoff_clock_inv run before hostStep sameRows advanced recent ordered ?_
    belowFar donorFacts acceptedNow acceptedHold
  intro e member t timestamp
  rw [toHostLog_append] at member
  rcases List.mem_append.mp member with prior | new
  · exact (before.host_time_le e prior t timestamp).trans advanced
  · rw [handoffEvents_log] at new
    simp only [List.mem_cons, List.not_mem_nil, or_false] at new
    rw [atClock]
    rcases new with rfl | rfl | rfl <;> exact (Option.some.inj timestamp).symm.le

end TcpLayerTopCloseArriveHandoff
