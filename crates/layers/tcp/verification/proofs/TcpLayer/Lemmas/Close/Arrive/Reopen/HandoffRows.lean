import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffRecords
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.TimersKept

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRecoverable
open TcpLayerTopTimersTickReads (extendMany)
open TcpLayerTopHandshakeHostLog (incAt_append_left)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveHandoff

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv TcpLayerTopCloseArriveReopen
open TcpProtoSpec.HostCalls

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {tcpKey : Array U8 32#usize}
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

/-- The paired writes carry the earlier inherited sequence floors and install
the selected donor's floor on the newly accepted listener. -/
theorem handoff_floor_after
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey cookieKey deviceMtu host cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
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
    (donorFloor : LastBefore accepted.reopen.prev_max ((sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1)) :
    HandoffIsnFloor deviceMtu mem laws final after lf := by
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

/-- The paired row writes reuse the native terminal and passive-open slot
facts. The records supply only the history clauses they own. -/
theorem handoff_rows_body
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey cookieKey deviceMtu host cs l)
    (donorSlot : SlotSome mem host donor previous) (listenerSlot : SlotSome mem host listener next)
    (listening : next.state = .Listen) (donorTuple : HasFourTuple previous.state) (listenerEnds : accepted.ends = previous.ends)
    (donorFacts : TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId donor closed)) tcpKey cookieKey deviceMtu after lf
      final.clock final.reports_owed final.advice_owed donor closed)
    (recipientClauses : RowClauses laws (config.places (slotRecordId listener accepted)) tcpKey prepared)
    (recipientWf : RowSlotWf deviceMtu laws (config.places (slotRecordId listener accepted)) (after (slotRecordId listener accepted)).getLast?
      lf (slotRecordId listener accepted) prepared)
    (recipientPassive : prepared.opened = .Passive)
    (issuance : prepared.incarnation.isn = .Due ∧ prepared.send.max = prepared.send.iss)
    {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive report)
    (recordFacts : ∀ n ∈ names (toHostLog lf), ∀ inc ∈ after n,
      TcpLayerTopTimersTickFrameRe.IncFacts inc)
    (closedFacts : ∀ n ∈ names (toHostLog lf), ∀ inc ∈ after n,
      ¬ ActiveRowOwns deviceMtu mem laws final lf n inc →
        TcpLayerTopTimersTickLogParts.ClosedIncOk config tcpKey cookieKey deviceMtu lf n inc) :
    RowsBody mem laws config tcpKey cookieKey deviceMtu final after lf := by
  refine
    { count_ok := ?_
      rows := ?_
      reopen_no_syn_data := fun n named inc member => (recordFacts n named inc member).1
      listen_start_clean := fun n named inc member => (recordFacts n named inc member).2.1
      all_syns_ws := fun n named inc member => (recordFacts n named inc member).2.2
      slot_wf := ?_
      closed_inc_ended := closedFacts
      ungiven_places := rows.ungiven_places.of_slots (fun i row slot => by
        rcases AcceptedHandoff.slot_cases mem run slot with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨-, -, other⟩
        · refine ⟨previous, donorSlot, ?_⟩
          have ended := run.donor_end
          rw [TcpEffect.end_time_wait_eq, TcpEffect.close_row_eq] at ended
          obtain rfl := Result.ok_injective ended
          rfl
        · subst i
          refine ⟨next, listenerSlot, ((AcceptedHandoff.listener_slot_wf mem run recipientWf).stored.held
            (LetGo.not_of_state run.listener_state)).trans ?_⟩
          rw [AcceptedHandoff.listener_record_id mem run]
          exact ((rows.slot_wf listener next listenerSlot).stored.held (LetGo.not_of_state listening)).symm
        · exact ⟨row, other, rfl⟩) (by rw [run.host_frame])
      unique_tcb := fun _ _ _ _ different a b fa fb =>
        AcceptedHandoff.unique_tcb mem run rows donorSlot donorTuple listenerEnds different a b fa fb
      reopen_saved_sync := ?_ }
  · obtain ⟨count, readCount, bound⟩ := rows.count_ok
    exact ⟨count, run.count.trans readCount, bound⟩
  · intro i row slot
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, other⟩
    · exact donorFacts.toRowClauses
    · exact AcceptedHandoff.listener_clauses mem run recipientClauses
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
    (rows : RowsInv mem laws config tcpKey cookieKey deviceMtu host cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (afterReads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) tcpKey 0 tcpEndpointConfig
      (toHostLog lf) after (tcpCookieTags cookieKey))
    (afterClock : ClockInv mem laws config tcpKey cookieKey deviceMtu final lf)
    (donorSlot : SlotSome mem host donor previous) (listenerSlot : SlotSome mem host listener next)
    (listening : next.state = .Listen) (donorTuple : HasFourTuple previous.state) (listenerEnds : accepted.ends = previous.ends)
    (donorFacts : TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId donor closed)) tcpKey cookieKey deviceMtu after lf
      final.clock final.reports_owed final.advice_owed donor closed)
    (recipientClauses : RowClauses laws (config.places (slotRecordId listener accepted)) tcpKey prepared)
    (recipientWf : RowSlotWf deviceMtu laws (config.places (slotRecordId listener accepted)) (after (slotRecordId listener accepted)).getLast?
      lf (slotRecordId listener accepted) prepared)
    (recipientPassive : prepared.opened = .Passive)
    (issuance : prepared.incarnation.isn = .Due ∧ prepared.send.max = prepared.send.iss)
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
    (process : rx.d.action = .process) (values : FirstOf agreed rx.seg)
    (endsDonor : close.ev = closeEv reportTime .handOff)
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive (reportTag reportTime .closedNormally))
    (donorAfter : after (slotRecordId donor previous) = donorPre ++
      [extendMany prevInc [close.ev, .entry (.report reportTime .closedNormally)]])
    (done : NoPendingEndpointObligations tcpEndpointConfig prevInc.agreed
      (entries (extendMany prevInc [close.ev, .entry (.report reportTime .closedNormally)]).log)
      prevInc.start.isReopened (cookie := prevInc.own.any Ev.isRebuilt))
    (receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted)
      (total listenerPre) opened)
    (boundary : receipt.index = (toHostLog l).length)
    (grows : TimerRunsWhileKept after l → TimerRunsWhileKept after lf)
    (donorFloor : LastBefore accepted.reopen.prev_max ((sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1)) :
    RowsInv mem laws config tcpKey cookieKey deviceMtu final after lf ∧
      ActiveRowOwns deviceMtu mem laws final lf (slotRecordId listener next) opened := by
  let log := toHostLog l
  let donorId := slotRecordId donor previous
  let listenerId := slotRecordId listener next
  let report := reportTag reportTime .closedNormally
  have append : toHostLog lf = log ++ [.conn donorId close, .conn listenerId receive, .conn donorId report] :=
    frame.log_append
  have waitingMember : waiting ∈ cs listenerId := by
    rw [listenerRecord]
    exact List.mem_append_right _ List.mem_cons_self
  have waitingFacts : TcpLayerTopTimersTickFrameRe.IncFacts waiting :=
    ⟨rows.reopen_no_syn_data listenerId listenerNamed waiting waitingMember,
      rows.listen_start_clean listenerId listenerNamed waiting waitingMember,
      rows.all_syns_ws listenerId listenerNamed waiting waitingMember⟩
  have openedFacts : TcpLayerTopTimersTickFrameRe.IncFacts opened := by
    rw [openedEq, received]
    exact handoff_opened_inc_facts _ agreed rx more waitingFacts quiet process
  let retired := extendMany prevInc [closeEv reportTime .handOff, (reportTag reportTime .closedNormally).ev]
  have donorRecordFinal : after donorId = donorPre ++ [retired] := by
    rwa [endsDonor] at donorAfter
  have facts := handoff_record_facts rows frame donorNamed listenerNamed donorRecord listenerRecord
    donorRecordFinal listenerAfter openedFacts
  have donorNamedAfter : donorId ∈ names (toHostLog lf) := by
    rw [append, TcpLayerTopFrameToListen.mem_names_append]
    exact Or.inl donorNamed
  have retiredMember : retired ∈ after donorId := by
    rw [donorRecordFinal]
    exact List.mem_append_right _ List.mem_cons_self
  have retiredOk := handoff_donor_closed_inc afterClock afterReads facts donorNamedAfter retiredMember
    (by rw [endsDonor] at done; exact done)
  have listenerIdEq : slotRecordId listener accepted = listenerId :=
    AcceptedHandoff.listener_record_id mem run
  have afterRecipient : after (slotRecordId listener accepted) = listenerPre ++ [opened] := by
    rw [listenerIdEq]
    exact listenerAfter
  have lastOpened : (after (slotRecordId listener accepted)).getLast? = some opened := by
    rw [afterRecipient]
    exact List.getLast?_concat
  have acceptedState : accepted.state = .SynReceived := run.listener_state
  have live : accepted.state ≠ .Closed := by rw [acceptedState]; nofun
  have connected : HasFourTuple accepted.state := by rw [acceptedState]; trivial
  obtain ⟨openedInc, records, matched, _⟩ :=
    ((AcceptedHandoff.listener_slot_wf mem run recipientWf).connected connected).matched
  have sameOpened := Option.some.inj (lastOpened.symm.trans records)
  subst openedInc
  have activeRecipient : ActiveRowOwns deviceMtu mem laws final lf listenerId opened := by
    have slot := AcceptedHandoff.slot_after mem run listenerSlot
    rw [ite_eq_right run.distinct, ite_eq_left rfl] at slot
    exact ⟨listener, accepted, slot, live, listenerIdEq, listenerIdEq ▸ matched⟩
  have body := handoff_rows_body run rows donorSlot listenerSlot listening donorTuple listenerEnds donorFacts recipientClauses
    recipientWf recipientPassive issuance frame facts
    (handoff_closed_inc_facts run rows reads afterReads afterClock donorSlot listenerSlot frame
      donorNamed listenerNamed donorRecord listenerRecord donorRecordFinal listenerAfter
      facts retiredOk activeRecipient)
  have openedUsed : opened.agreed.pawsEnabled = true :=
    (matched.agreed_sync connected (by rw [acceptedState]; nofun)).2.2.2.2.1
  have paws : PawsUsed after lf := rows.paws_used.step (fun n named c member => by
    have old := handoff_old_name frame donorNamed listenerNamed named
    by_cases nd : n = donorId
    · rw [nd, donorRecordFinal] at member
      rcases List.mem_append.mp member with prior | last
      · exact Or.inl ⟨_, donorNamed, c, by rw [donorRecord]; exact List.mem_append_left _ prior, rfl⟩
      · obtain rfl := List.mem_singleton.mp last
        exact Or.inl ⟨_, donorNamed, prevInc, by rw [donorRecord]; simp, rfl⟩
    · by_cases nl : n = listenerId
      · rw [nl, listenerAfter] at member
        rcases List.mem_append.mp member with prior | last
        · exact Or.inl ⟨_, listenerNamed, c, by rw [listenerRecord]; exact List.mem_append_left _ prior, rfl⟩
        · rw [List.mem_singleton.mp last]
          exact Or.inr openedUsed
      · rw [frame.other_records nd nl] at member
        exact Or.inl ⟨n, old, c, member, rfl⟩)
  have proto : opened.proto = [.received rx] := by
    rw [openedEq, received]
    change proj (entries (waiting.carried ++ (waiting.own ++ [.entry (.received rx more)]))) = _
    rw [← List.append_assoc, TcpProtoSpec.HostCalls.Uniq.entries_append,
      TcpProtoSpec.HostCalls.Uniq.proj_append]
    change waiting.proto ++ [.received rx] = _
    rw [quiet]
    rfl
  have openedFirst : TakesFirst opened.agreed opened.proto := by
    rw [proto, openedEq]
    exact TakesFirst.of_arrival (p := []) rfl values
  have openedCovers : TcpProtoSpec.HostCalls.SendsCover opened.agreed opened.proto := by
    rw [proto]
    exact TcpProtoSpec.HostCalls.SendsCover.nil.append_quiet (es := [.received rx])
  have sends : SendsCovered after lf := rows.sends_covered.step (fun n named c member => by
    have old := handoff_old_name frame donorNamed listenerNamed named
    by_cases nd : n = donorId
    · rw [nd, donorRecordFinal] at member
      rcases List.mem_append.mp member with prior | last
      · exact Or.inl ⟨_, donorNamed, c, by rw [donorRecord]; exact List.mem_append_left _ prior, rfl, rfl⟩
      · rw [List.mem_singleton.mp last]
        exact Or.inr (TcpLayerTopTimersTickReads.sendsCover_extendMany
          (rows.sends_covered.of_last donorNamed donorRecord))
    · by_cases nl : n = listenerId
      · rw [nl, listenerAfter] at member
        rcases List.mem_append.mp member with prior | last
        · exact Or.inl ⟨_, listenerNamed, c, by rw [listenerRecord]; exact List.mem_append_left _ prior,
            rfl, rfl⟩
        · rw [List.mem_singleton.mp last]
          exact Or.inr openedCovers
      · rw [frame.other_records nd nl] at member
        exact Or.inl ⟨n, old, c, member, rfl, rfl⟩)
  have firsts : FirstValues after lf := rows.first_values.step (fun n named c member => by
    have old := handoff_old_name frame donorNamed listenerNamed named
    by_cases nd : n = donorId
    · rw [nd, donorRecordFinal] at member
      rcases List.mem_append.mp member with prior | last
      · exact Or.inl ⟨_, donorNamed, c, by rw [donorRecord]; exact List.mem_append_left _ prior, rfl, rfl⟩
      · rw [List.mem_singleton.mp last]
        exact Or.inr (TcpLayerTopTimersTickReads.takesFirst_extendMany
          (rows.first_values.of_last donorNamed donorRecord))
    · by_cases nl : n = listenerId
      · rw [nl, listenerAfter] at member
        rcases List.mem_append.mp member with prior | last
        · exact Or.inl ⟨_, listenerNamed, c, by rw [listenerRecord]; exact List.mem_append_left _ prior,
            rfl, rfl⟩
        · rw [List.mem_singleton.mp last]
          exact Or.inr openedFirst
      · rw [frame.other_records nd nl] at member
        exact Or.inl ⟨n, old, c, member, rfl, rfl⟩)
  have apart : listenerId ≠ donorId := fun same =>
    run.distinct (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj same))
  -- first the donor's record closes, then the listener's opens
  have timers : TimerRunsWhileKept after l :=
    (rows.timers_kept.last (cs' := Function.update cs donorId (donorPre ++ [retired])) donorRecord
        (Function.update_self ..) (TcpLayerTopRecoverable.subLog_length_last reads donorNamed donorRecord) rfl rfl
        (fun _ _ => rfl) fun n ne _ => Function.update_of_ne ne ..).of_listen
      ((Function.update_of_ne apart ..).trans listenerRecord) listenerAfter
      (TcpLayerTopRecoverable.subLog_length_last reads listenerNamed listenerRecord) quiet (by rw [openedEq])
      (by rw [openedEq]) fun n ne _ => by
        by_cases same : n = donorId
        · rw [same, Function.update_self, donorRecordFinal]
        · rw [Function.update_of_ne same, frame.other_records same ne]
  have finalRows : RowsInv mem laws config tcpKey cookieKey deviceMtu final after lf := by
    refine rows.keep (fun _ => handoff_old_name frame donorNamed listenerNamed) body
      (gen := by rw [run.host_frame]) (kept := grows timers) (paws := paws) (sends := sends) (firsts := firsts)
      (grown := ⟨_, frame.log_append⟩)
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
      have sameInc := Option.some.inj (lastOpened.symm.trans active.latest)
      subst inc
      have oldReads := (reads.1 _ listenerNamed).linked
      rw [listenerRecord] at oldReads
      refine TcpLayerTopHandshakeSynRecvToListen.handoff_listener_observation afterRecipient (fun member => ?_)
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
  exact ⟨finalRows, activeRecipient⟩

/-- The two slot writes keep the host clock and owed-ring geometry. The
changed slots supply their own clock facts, and all other slots read the old
clock invariant through the unchanged-slot frame. -/
theorem handoff_clock_inv {start : Tcp M B E R O}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : ClockInv mem laws config tcpKey cookieKey deviceMtu start l)
    (hostStep : host = { start with clock := host.clock, rows := host.rows })
    (sameRows : TcpLayerTopCloseArriveUntaken.SameRows mem host.rows start.rows)
    (advanced : start.clock.val ≤ host.clock.val)
    (recent : host.clock.val = (tcpHostForm config.receive_bytes deviceMtu tcpKey (tcpCookieTags cookieKey)).latest lf)
    (ordered : NonDecreasing lf)
    (owes : LogOwes l → LogOwes lf)
    (timestamp : ∀ e ∈ toHostLog lf, ∀ t, e.time = some t → t ≤ host.clock.val)
    (belowFar : host.clock.val < seq.FAR.val)
    (donorFacts : TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId donor closed)) tcpKey cookieKey deviceMtu after lf
      final.clock final.reports_owed final.advice_owed donor closed)
    (acceptedNow : accepted.now.val ≤ host.clock.val)
    (acceptedHold : EcnHoldClock accepted host.clock) :
    ClockInv mem laws config tcpKey cookieKey deviceMtu final lf := by
  have closedClock : final.clock = host.clock := by rw [run.host_frame]
  have clocks : start.clock.val ≤ final.clock.val := by rwa [closedClock]
  have counts := run.count.trans sameRows.1
  have oldSlot {i : Usize} {row : conn.Conn B E}
      (slot : SlotSome mem host i row) : SlotSome mem start i row := by
    obtain ⟨count, readCount, bound, readRow⟩ := slot
    exact ⟨count, sameRows.1.symm.trans readCount, bound, (sameRows.2 i).symm.trans readRow⟩
  refine before.frame [.rows, .log, .clock] ?_ ?_
  · clock_same
    all_goals rw [run.host_frame, hostStep]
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
    (before : ClockInv mem laws config tcpKey cookieKey deviceMtu start l)
    (hostStep : host = { start with clock := host.clock, rows := host.rows })
    (sameRows : TcpLayerTopCloseArriveUntaken.SameRows mem host.rows start.rows)
    (advanced : start.clock.val ≤ host.clock.val)
    (rx : Rx) (more : RecvMore) (atClock : host.clock.val = rx.t)
    (belowFar : host.clock.val < seq.FAR.val)
    (donorFacts : TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId donor closed)) tcpKey cookieKey deviceMtu after
      (l ++ handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
        (endsToPair accepted.ends) rx more) final.clock final.reports_owed final.advice_owed donor closed)
    (acceptedNow : accepted.now.val ≤ host.clock.val)
    (acceptedHold : EcnHoldClock accepted host.clock) (apart : NoneOwed l (endsToPair accepted.ends)) :
    ClockInv mem laws config tcpKey cookieKey deviceMtu final
      (l ++ handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
        (endsToPair accepted.ends) rx more) := by
  let events := handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
    (endsToPair accepted.ends) rx more
  let form := tcpHostForm config.receive_bytes deviceMtu tcpKey (tcpCookieTags cookieKey)
  have oldTime : form.latest l ≤ rx.t := by
    change (tcpHostForm config.receive_bytes deviceMtu tcpKey (tcpCookieTags cookieKey)).latest l ≤ rx.t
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
  have owes : LogOwes l → LogOwes (l ++ events) := fun kept => by
    simpa [events, handoffEvents] using ((kept.append (.of_none rfl)).opened (nm := slotRecordId listener next)
      (x := ⟨some (endsToPair accepted.ends), none, .entry (.received rx more)⟩) rfl
      (apart.quiet (e := .host (.conn (slotRecordId donor previous) (closeTag rx.t .handOff))) fun _ => rfl)).append
      (.of_none (es := [.queueReport (slotRecordId donor previous) rx.t .closedNormally]) rfl)
  refine handoff_clock_inv run before hostStep sameRows advanced recent ordered owes ?_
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
