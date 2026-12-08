import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Close.Arrive.Rfc.HostReadsHandoffDonor
import TcpLayer.Lemmas.Timers.Tick.LogParts

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRecoverable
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
  {cs after : Nat → List (Inc Msg)} {l ld lf : List (CallsEv Msg)}

/-- The paired writes carry the earlier inherited sequence floors and install
the selected donor's floor on the newly accepted listener. -/
theorem handoff_floor_after
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey host cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs)
    {donorPre listenerPre : List (Inc Msg)} {prevInc waiting opened : Inc Msg}
    {close receive : Tagged Msg} {bound : conn.Bound}
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (donorRecord : cs (slotRecordId donor previous) = donorPre ++ [prevInc])
    (listenerRecord : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (listenerAfter : after (slotRecordId listener next) = listenerPre ++ [opened])
    (listenerEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (donorLog : toHostLog ld = toHostLog l ++ [.conn (slotRecordId donor previous) close])
    (listenerLog : toHostLog lf = toHostLog ld ++ [.conn (slotRecordId listener next) receive])
    (otherAfter : ∀ n, n ≠ slotRecordId listener next →
      after n = csSnoc cs (slotRecordId donor previous) donorPre prevInc close.ev n)
    (receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted)
      (total listenerPre) opened)
    (boundary : receipt.index = (toHostLog l).length)
    (donorFloor : UInt32.ofNat ((accepted.reopen.prev_max.val - 1) % 4294967296) =
      (sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1) :
    HandoffIsnFloor mem laws final after lf := by
  have append : toHostLog lf = toHostLog l ++
      [.conn (slotRecordId donor previous) close, .conn (slotRecordId listener next) receive] := by
    rw [listenerLog, donorLog, List.append_assoc]
    rfl
  have length : (toHostLog lf).length = (toHostLog l).length + 2 := by rw [append]; simp
  refine handoffIsnFloor_append_cases rows.handoff_isn_floor rows.handOffs_complete append
    (fun _ _ _ _ atTag closes => handoff_prior_donor_current reads donorNamed listenerNamed donorRecord
      listenerRecord listenerAfter otherAfter listenerEntries atTag closes)
    ?_ (AcceptedHandoff.floor_at_new_pair mem run receipt boundary length donorFloor)
  intro j row inc active i donorId oldClose time oldReceive atTag closes paired chosen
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
    have others (n : Nat) (ne : n ≠ slotRecordId donor previous) :
        csSnoc cs (slotRecordId donor previous) donorPre prevInc close.ev n = cs n :=
      ite_eq_right ne
    have old := AcceptedHandoff.active_other_before mem run donorLog listenerLog others otherAfter nd nl active
    rw [otherAfter _ otherListener, others _ otherDonor] at chosen
    exact ⟨j, row, inc, old, rfl, rfl, id, chosen⟩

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
    {close receive : Tagged Msg} {afterDonor : Nat → List (Inc Msg)}
    (donorLog : toHostLog ld = toHostLog l ++ [.conn (slotRecordId donor previous) close])
    (listenerLog : toHostLog lf = toHostLog ld ++ [.conn (slotRecordId listener next) receive])
    (donorRecords : ∀ n, n ≠ slotRecordId donor previous → afterDonor n = cs n)
    (listenerRecords : ∀ n, n ≠ slotRecordId listener next → after n = afterDonor n)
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
    · exact AcceptedHandoff.slot_wf_other mem run rows donorLog listenerLog donorRecords listenerRecords nd nl slot
  · intro i row inc active inherited
    rcases AcceptedHandoff.slot_cases mem run active.1 with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨nd, nl, _⟩
    · subst row
      exact (active.2.1 run.donor_closed).elim
    · subst row
      obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ accepted run.listener_refresh
      exact ⟨run.listener_state, by rw [shape]; exact recipientPassive,
        Or.inl (by rw [shape]; exact issuance)⟩
    · exact rows.reopen_saved_sync i row inc (AcceptedHandoff.active_other_before mem run donorLog
        listenerLog donorRecords listenerRecords nd nl active) inherited

/-- The two-event append gives no name and marks only the accepted listener
incarnation as the recipient. Earlier recipients keep their evidence. -/
theorem handoff_rows_inv
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey host cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs)
    (body : RowsBody mem laws config tcpKey final after lf)
    {donorPre listenerPre : List (Inc Msg)} {prevInc waiting opened : Inc Msg}
    {close receive : Tagged Msg} {bound : conn.Bound} {agreed : Agreed} {rx : Rx} {more : RecvMore}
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
    (donorLog : toHostLog ld = toHostLog l ++ [.conn (slotRecordId donor previous) close])
    (listenerLog : toHostLog lf = toHostLog ld ++ [.conn (slotRecordId listener next) receive])
    (otherAfter : ∀ n, n ≠ slotRecordId listener next →
      after n = csSnoc cs (slotRecordId donor previous) donorPre prevInc close.ev n)
    (receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted)
      (total listenerPre) opened)
    (boundary : receipt.index = (toHostLog l).length)
    (donorFloor : UInt32.ofNat ((accepted.reopen.prev_max.val - 1) % 4294967296) =
      (sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1) :
    RowsInv mem laws config tcpKey final after lf := by
  let log := toHostLog l
  let donorId := slotRecordId donor previous
  let listenerId := slotRecordId listener next
  have append : toHostLog lf = log ++ [.conn donorId close, .conn listenerId receive] := by
    rw [listenerLog, donorLog, List.append_assoc]
    rfl
  have different : donorId ≠ listenerId := TcpLayerTopFrameHost.other_id_ne
    (row := next) donor previous run.distinct.symm
  have oldName {n : Nat} (named : n ∈ names (toHostLog lf)) : n ∈ names log := by
    rw [append, TcpLayerTopFrameToListen.mem_names_append] at named
    rcases named with named | appended
    · exact named
    · simp only [names, List.mem_cons, List.not_mem_nil, or_false] at appended
      rcases appended with rfl | rfl
      · exact donorNamed
      · exact listenerNamed
  refine rows.keep (fun _ _ => oldName) body (gen := by rw [run.host_frame])
    (complete := append.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_pair
      rows.handOffs_complete donorId listenerId close receive rx more received)
    (recipient := ?_)
    (floor := handoff_floor_after run rows reads donorNamed listenerNamed donorRecord listenerRecord
      listenerAfter listenerEntries donorLog listenerLog otherAfter receipt boundary donorFloor)
  intro i row inc active reopened
  rcases AcceptedHandoff.slot_cases mem run active.1 with ⟨_, isClosed⟩ | ⟨isListener, isAccepted⟩ | ⟨nd, nl, _⟩
  · subst row
    exact (active.2.1 run.donor_closed).elim
  · subst i
    subst row
    have listenerIdEq : slotRecordId listener accepted = listenerId := AcceptedHandoff.listener_record_id mem run
    have finalRecord : after (slotRecordId listener accepted) = listenerPre ++ [opened] := by
      rw [listenerIdEq]
      exact listenerAfter
    have latest := active.2.2.1
    rw [finalRecord, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at latest
    have sameInc := Option.some.inj latest
    subst inc
    have oldReads := (reads.1 _ listenerNamed).2.1
    rw [listenerRecord] at oldReads
    refine TcpLayerTopHandshakeSynRecvToListen.handoff_listener_observation finalRecord (fun member => ?_)
      (by simpa only [foldl_own_length_eq, Nat.zero_add, total] using receipt)
    have endedBefore := Uniq.ended_of_mem_init_linked listenerPre waiting oldReads opened member
    exact Bool.false_ne_true (active.2.2.2.not_ended.symm.trans endedBefore)
  · have otherDonor := TcpLayerTopFrameHost.other_id_ne (row := previous) i row nd
    have otherListener := TcpLayerTopFrameHost.other_id_ne (row := next) i row nl
    have others (n : Nat) (ne : n ≠ donorId) :
        csSnoc cs donorId donorPre prevInc close.ev n = cs n :=
      ite_eq_right ne
    have old := AcceptedHandoff.active_other_before mem run donorLog listenerLog others otherAfter nd nl active
    have same := (otherAfter _ otherListener).trans (others _ otherDonor)
    rw [append, hostHandedOff_append_same same ?_ ?_ ?_ inc (List.mem_of_getLast? active.2.2.1)]
    · exact rows.handoff_recipient i row inc old reopened
    · intro j n tag time recipient seen closes paired
      by_cases earlier : j < log.length
      · rw [List.getElem?_append_left earlier] at seen
        exact rows.handOffs_complete j n tag time seen closes
      · have bound := (List.getElem?_eq_some_iff.mp paired).1
        simp only [List.length_append, List.length_cons, List.length_nil] at bound
        have position : j + 1 = log.length + 1 := by omega
        rw [position, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at paired
        exact (otherListener (HostEv.conn.inj (Option.some.inj paired)).1.symm).elim
    · intro j n tag time _ seen closes
      exact handoffRead_eq_of_current_key (handoff_prior_donor_current reads donorNamed listenerNamed
        donorRecord listenerRecord listenerAfter otherAfter listenerEntries seen closes)
    · intro j _ n _
      have reading := handoff_prefix_record reads donorNamed listenerNamed donorRecord listenerRecord different
        (listenerAfter.trans (congrArg (fun opened => listenerPre ++ [opened]) openedEq))
        otherAfter quiet listenerEntries j n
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

/-- The handoff keeps the reset ring and old reports and adds the donor's
normal close report. The accepted listener is ready without a deferred mark. -/
theorem handoff_host_queue
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey host cs l)
    (before : HostQueueInv mem laws host l)
    (donorSlot : SlotSome mem host donor previous)
    (listenerSlot : SlotSome mem host listener next)
    (donorLive : previous.state ≠ .Closed)
    (listenerLive : next.state ≠ .Closed)
    (recipientReset : accepted.reset = .None)
    (recipientDeferred : (accepted.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (recipientAdvice : accepted.retrans.negative_advice_owed = next.retrans.negative_advice_owed)
    (recipientReports : accepted.reports = next.reports)
    (keepsLog : ∀ e, e ∈ l → e ∈ lf)
    (keepsOwed : owedState lf = owedState l)
    (queued : ∀ prs, pendingReports l = some prs →
      pendingReports lf = some (prs ++ [(slotRecordId donor previous, .closedNormally)])) :
    HostQueueInv mem laws final lf := by
  let donorId := slotRecordId donor previous
  have donorIdEq : slotRecordId donor closed = donorId := by
    simp only [slotRecordId, run.donor_generation, donorId]
  have listenerIdEq := AcceptedHandoff.listener_record_id mem run
  have donorFinal : SlotSome mem final donor closed := by
    simpa only [↓reduceIte] using AcceptedHandoff.slot_after mem run donorSlot
  have listenerFinal : SlotSome mem final listener accepted := by
    simpa only [run.distinct, ↓reduceIte] using AcceptedHandoff.slot_after mem run listenerSlot
  have oldRow {i : Usize} {row original : conn.Conn B E}
      (slot : SlotSome mem host i row) (origin : SlotSome mem host i original) : row = original := by
    obtain ⟨_, _, _, read⟩ := origin
    exact TcpLayerTopRowsInvPlus.slotSome_eq_of_row slot read
  have unchanged {i : Usize} {row : conn.Conn B E} (nd : i ≠ donor) (nl : i ≠ listener)
      (slot : SlotSome mem host i row) : SlotSome mem final i row := by
    simpa only [nd, nl, ↓reduceIte] using AcceptedHandoff.slot_after mem run slot
  have oldDonorReset := rows.live_no_reset donor previous donorSlot donorLive
  have oldListenerReset := rows.live_no_reset listener next listenerSlot listenerLive
  have noClose := rows.live_no_close_report donor previous donorSlot donorLive
  have donorClosed := run.donor_end
  rw [TcpEffect.end_time_wait_eq, TcpLayerTopCloseSpec.close_row_spec] at donorClosed
  have donorShape := (Result.ok_injective donorClosed).symm
  have donorReset : closed.reset = .None := by rw [donorShape]; exact oldDonorReset
  have donorAdvice : closed.retrans.negative_advice_owed = previous.retrans.negative_advice_owed := by
    rw [donorShape]
  have donorReports : rowPendingReports closed = .closedNormally :: rowPendingReports previous := by
    rw [donorShape]
    simp [rowPendingReports, noClose]
  have sameReports : rowPendingReports accepted = rowPendingReports next := by
    simp only [rowPendingReports, recipientReports]
  obtain ⟨owed, owedHistory, owedLength, held, noDuplicates, findReset, readReset⟩ := before.owed_match
  obtain ⟨reports, reportHistory, reportNodup, reportSound, findReport⟩ := before.pending_reports_match
  have freshReport : (donorId, Report.closedNormally) ∉ reports := by
    intro member
    obtain ⟨i, row, slot, owner, pending⟩ := (findReport _ _).mp member
    by_cases selected : i = donor
    · subst i
      rw [oldRow slot donorSlot] at pending
      simp [rowPendingReports, noClose] at pending
    · exact TcpLayerTopFrameHost.other_id_ne i row selected owner
  have deferredBack (i : Usize) (row : conn.Conn B E)
      (slot : SlotSome mem final i row) (live : row.state ≠ .Closed)
      (marked : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) :
      SlotSome mem host i row := by
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, _, other⟩
    · subst row
      exact (live run.donor_closed).elim
    · subst row
      exact (marked recipientDeferred).elim
    · exact other
  refine
    { owed_match := ⟨owed, keepsOwed.trans owedHistory, by rw [run.host_frame]; exact owedLength,
        by rw [run.host_frame]; exact held, noDuplicates, ?_, ?_⟩
      deferred_rows_sync := ?_
      deferred_row_logged := ?_
      deferred_tw_live := ?_
      deferred_owed_imp := by rw [run.host_frame]; exact before.deferred_owed_imp
      deferred_mask_bits := by rw [run.host_frame]; exact before.deferred_mask_bits
      deferred_at_far := by rw [run.host_frame]; exact before.deferred_at_far
      reports_owed_sound := by rw [run.host_frame]; intro impossible; cases impossible
      advice_owed_sound := ?_
      pending_reports_match := ⟨reports ++ [(donorId, .closedNormally)], queued _ reportHistory,
        ?_, ?_, ?_⟩ }
  · intro nm entry member
    obtain ⟨i, row, ends, sequence, tos, hop, offer, ts, echo, slot, id, reset, matchesItem⟩ :=
      findReset nm entry member
    by_cases isDonor : i = donor
    · subst i
      rw [oldRow slot donorSlot, oldDonorReset] at reset
      cases reset
    · by_cases isListener : i = listener
      · subst i
        rw [oldRow slot listenerSlot, oldListenerReset] at reset
        cases reset
      · exact ⟨i, row, ends, sequence, tos, hop, offer, ts, echo,
          unchanged isDonor isListener slot, id, reset, matchesItem⟩
  · intro i row ends sequence tos hop offer ts echo slot reset
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, _, other⟩
    · subst row
      rw [donorReset] at reset
      cases reset
    · subst row
      rw [recipientReset] at reset
      cases reset
    · exact readReset i row ends sequence tos hop offer ts echo other reset
  · rintro ⟨i, row, slot, live, marked⟩
    rw [run.host_frame]
    exact before.deferred_rows_sync ⟨i, row, deferredBack i row slot live marked, live, marked⟩
  · intro i row slot live marked
    rw [show final.deferred_at = host.deferred_at by rw [run.host_frame]]
    exact keepsLog _ (before.deferred_row_logged i row (deferredBack i row slot live marked) live marked)
  · intro i row slot live marked
    rw [show final.deferred_at = host.deferred_at by rw [run.host_frame]]
    exact before.deferred_tw_live i row (deferredBack i row slot live marked) live marked
  · intro noAdvice i row slot
    have oldNoAdvice : host.advice_owed = false := by simpa only [run.host_frame] using noAdvice
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, _, other⟩
    · subst row
      rw [donorAdvice]
      exact before.advice_owed_sound oldNoAdvice donor previous donorSlot
    · subst row
      rw [recipientAdvice]
      exact before.advice_owed_sound oldNoAdvice listener next listenerSlot
    · exact before.advice_owed_sound oldNoAdvice i row other
  · refine List.nodup_append.mpr ⟨reportNodup, List.nodup_singleton _, ?_⟩
    intro earlier member later singleton equal
    obtain rfl := List.mem_singleton.mp singleton
    exact freshReport (equal ▸ member)
  · intro i row slot
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, _, other⟩
    · subst row
      simp [run.donor_pending, donorReports]
    · subst row
      rw [recipientReports, sameReports]
      exact reportSound listener next listenerSlot
    · exact reportSound i row other
  · intro nm report
    rw [List.mem_append, List.mem_singleton, findReport]
    constructor
    · rintro (⟨i, row, slot, id, member⟩ | added)
      · by_cases isDonor : i = donor
        · subst i
          obtain rfl := oldRow slot donorSlot
          exact ⟨donor, closed, donorFinal, donorIdEq.trans id,
            donorReports.symm ▸ List.mem_cons_of_mem _ member⟩
        · by_cases isListener : i = listener
          · subst i
            obtain rfl := oldRow slot listenerSlot
            exact ⟨listener, accepted, listenerFinal, listenerIdEq.trans id, sameReports.symm ▸ member⟩
          · exact ⟨i, row, unchanged isDonor isListener slot, id, member⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj added
        exact ⟨donor, closed, donorFinal, donorIdEq, donorReports.symm ▸ List.mem_cons_self⟩
    · rintro ⟨i, row, slot, id, member⟩
      rcases AcceptedHandoff.slot_cases mem run slot with ⟨isDonor, eq⟩ | ⟨isListener, eq⟩ | ⟨_, _, other⟩
      · subst i
        subst row
        rw [donorReports, List.mem_cons] at member
        rcases member with rfl | prior
        · exact Or.inr (Prod.ext (id.symm.trans donorIdEq) rfl)
        · exact Or.inl ⟨donor, previous, donorSlot, donorIdEq.symm.trans id, prior⟩
      · subst i
        subst row
        exact Or.inl ⟨listener, next, listenerSlot, listenerIdEq.symm.trans id, sameReports ▸ member⟩
      · exact Or.inl ⟨i, row, other, id, member⟩

end TcpLayerTopCloseArriveHandoff
