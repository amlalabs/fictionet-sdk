import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffHost
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Rfc.HostReadsHandoffDonor
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.HistoryFacts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRecoverable
open TcpLayerTopTimersTickReads (extendMany)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveHandoff

variable {cookieKey : Option TcpCookieKey}

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv TcpLayerTopCloseArriveReopen
open TcpProtoSpec.HostCalls

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : memory.Config} {tcpKey : Array U8 32#usize}
  {host final : Tcp M B E R O} {donor listener : Usize}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
  {cs after : Nat → List (Inc Msg)} {l lf : List (CallsEv Msg)}

/-- A handoff selected by the native row meets RFC 6191 for the exact
incoming SYN and the selected listener's timestamp offer. -/
theorem handoff_fresh_of_native
    {inc : Inc Msg} {wire : Segment}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (active : ActiveRowInc mem laws host cs l donor previous inc)
    (timeWait : previous.state = .TimeWait)
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (sequence : wire.header.seq = UInt32.ofNat seg.seq.val)
    (flags : wire.header.flags = Flags.ofNat seg.flags.val)
    (timestamps : wire.tsValues.head? = seg.stamps.map fun stamp =>
      (UInt32.ofNat stamp.1.val, UInt32.ofNat stamp.2.val)) :
    twSynMayReopen next.settings.offer_timestamps inc.agreed inc.proto wire = true := by
  obtain ⟨timeWaitOnWire, peerFin, oldTimestamp⟩ :=
    TcpLayerTopCloseArriveCommon.time_wait_freshness_history reads active timeWait
  have chosen := run.donor_fresh
  rw [TcpLayerTier1.may_hand_off_time_wait_eq] at chosen
  obtain ⟨scope, fresh⟩ := Bool.and_eq_true_iff.mp (Result.ok_injective chosen)
  obtain ⟨syn, noAck, noRst, _⟩ := TcpLayerTier1.timeWaitSynScope_flags scope
  have honor := TcpLayerTier1.timeWaitSynFresh_honor previous seg next.settings.offer_timestamps
    inc.agreed inc.proto wire rfl sequence peerFin timestamps oldTimestamp fresh
  simp [twSynMayReopen, Segment.isInitialSyn, timeWaitOnWire, flags, syn, noAck, noRst, honor]

theorem handoff_old_name
    {donorId listenerId : Nat} {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame donorId listenerId cs after l lf close receive report)
    (donorNamed : donorId ∈ names (toHostLog l))
    (listenerNamed : listenerId ∈ names (toHostLog l))
    {n : Nat} (named : n ∈ names (toHostLog lf)) : n ∈ names (toHostLog l) := by
  rw [frame.log_append, TcpLayerTopFrameToListen.mem_names_append] at named
  rcases named with prior | appended
  · exact prior
  · simp only [names, List.mem_cons, List.not_mem_nil, or_false] at appended
    rcases appended with rfl | rfl | rfl
    · exact donorNamed
    · exact listenerNamed
    · exact donorNamed

/-- The live donor's actual timer and endpoint read justify the closed
record at the handoff clock. -/
theorem handoff_close_donor [noCookie : NoCookieKey cookieKey]
    (clock : ClockInv mem laws config.receive_bytes tcpKey cookieKey host l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config tcpKey cookieKey host cs l)
    (timing : NotBeforeInv mem laws host cs l)
    {inc : Inc Msg} {pre : List (Inc Msg)}
    (active : ActiveRowInc mem laws host cs l donor previous inc)
    (record : cs (slotRecordId donor previous) = pre ++ [inc])
    (state : previous.state = .TimeWait)
    (notDue : TcpLayerTopCloseSpec.isTimeWaitDue previous host.clock = false)
    (listening : ∃ bound ∈ (held cs (toHostLog l)).listening, bound.takes inc.pair)
    {t : Nat} (atTime : host.clock.val = t) :
    HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l ++ [.conn (slotRecordId donor previous) (closeTag t .handOff)])
      (csSnoc cs (slotRecordId donor previous) pre inc (closeEv t .handOff)) (tcpCookieTags cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have four : HasFourTuple previous.state := by rw [state]; trivial
  have phase := active.matched.state_sync four
  rw [state] at phase
  have member := List.mem_of_getLast? active.latest
  have hostTime e seen k observed := (clock.host_time_le e seen k observed).trans (le_of_eq atTime)
  have time := entries_time_le_of_hostReads reads hostTime active.in_names inc member
  have beforeDeadline : t < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    by_contra missed
    have deadline := (timing.time_wait_exact donor previous inc active state).1
    have finite := clock.clock_lt_far
    have due : previous.timers.time_wait.val < seq.FAR.val ∧
        previous.timers.time_wait.val ≤ host.clock.val := by
      have bound := Nat.le_of_not_gt missed
      omega
    have armed := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff previous host.clock).mpr
      ⟨state, Or.inl due⟩
    rw [notDue] at armed
    cases armed
  exact hostReads_snoc_handoff_donor reads rows.handOffs_complete active.in_names record listening
    active.matched.no_pending_obl active.matched.no_abort_call time hostTime active.matched.not_ended
    active.matched.not_awaiting_rst active.matched.not_pending_abort phase.1 beforeDeadline

/-- Close the donor, append the recipient SYN and queue the donor's report
using one final record map. -/
theorem handoff_host_reads [noCookie : NoCookieKey cookieKey]
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (beforeClock : ClockInv mem laws config.receive_bytes tcpKey cookieKey host l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config tcpKey cookieKey host cs l)
    (timing : NotBeforeInv mem laws host cs l)
    {donorPre listenerPre : List (Inc Msg)} {priorDonor waiting : Inc Msg}
    (active : ActiveRowInc mem laws host cs l donor previous priorDonor)
    (donorRecord : cs (slotRecordId donor previous) = donorPre ++ [priorDonor])
    (listenerRecord : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (state : previous.state = .TimeWait)
    (notDue : TcpLayerTopCloseSpec.isTimeWaitDue previous host.clock = false)
    {rx : Rx} {more : RecvMore} {agreed : Agreed} {bound : conn.Bound}
    {address : Lookup.Awaits AddressesRoutes.Address}
    (atTime : host.clock.val = rx.t)
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (selection : firstMatchingListener cs (toHostLog l) priorDonor.pair = some (slotRecordId listener next))
    (donorHeld : priorDonor.pair ∈ (recordAt cs (toHostLog l) (slotRecordId donor previous)).tcbs)
    (listenerHeld : Holds cs (toHostLog l) (slotRecordId listener next) (.listen address))
    (takes : address.takes priorDonor.pair)
    (pair : pairOf priorDonor.pair rx = priorDonor.pair)
    (admitted : Lookup.discardsIngress rx.arrival = false)
    (logged : ListenLogged (tsForNewAt cs (toHostLog l) (slotRecordId listener next))
      rx (tcpLocalConfigOf config.receive_bytes tcpKey).dropListenSynFin)
    (clean : TcpLayerTopHandshakeListenSynTrace.ListenClean l (slotRecordId listener next) bound waiting)
    (passive : listens waiting.log = true)
    (fresh : twSynMayReopen rx.d.timestampOffer priorDonor.agreed priorDonor.proto rx.seg = true)
    (fits : TagOk priorDonor.pair (⟨some priorDonor.pair, none, .entry (.received rx more)⟩ : Tagged Msg))
    (openedOk : ({ waiting with
      pair := priorDonor.pair, agreed := agreed, own := waiting.own ++ [.entry (.received rx more)] } : Inc Msg).Ok
        (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig) :
    let donorId := slotRecordId donor previous
    let listenerId := slotRecordId listener next
    let report := reportTag rx.t .closedNormally
    let close := closeTag rx.t .handOff
    let receive : Tagged Msg := ⟨some priorDonor.pair, none, .entry (.received rx more)⟩
    let opened := { waiting with pair := priorDonor.pair, agreed := agreed, own := waiting.own ++ [receive.ev] }
    let retired := extendMany priorDonor [close.ev, report.ev]
    let lf := l ++ handoffEvents donorId listenerId priorDonor.pair rx more
    ∃ after, ∃ _frame : HandoffSlotFrame donorId listenerId cs after l lf close receive report,
      after donorId = donorPre ++ [retired] ∧ after listenerId = listenerPre ++ [opened] ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig (toHostLog lf) after (tcpCookieTags cookieKey) ∧
      NoPendingEndpointObligations tcpEndpointConfig retired.agreed (entries retired.log) retired.start.isReopened (retired.own.any Ev.isRebuilt) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro donorId listenerId report close receive opened retired lf
  have different : donorId ≠ listenerId :=
    TcpLayerTopFrameHost.other_id_ne (row := next) donor previous run.distinct.symm
  have named := active.in_names
  have listening : ∃ addr ∈ (held cs (toHostLog l)).listening, addr.takes priorDonor.pair := by
    refine ⟨address, ?_, takes⟩
    rw [held_eq]
    apply List.mem_flatMap.mpr
    refine ⟨listenerId, listenerNamed, ?_⟩
    rw [show (recordAt cs (toHostLog l) listenerId).listening = [address] from listenerHeld]
    exact List.mem_cons_self
  have donorClosed := handoff_close_donor beforeClock reads rows timing active donorRecord state notDue listening atTime
  have hostTime e seen t observed :=
    (beforeClock.host_time_le e seen t observed).trans (le_of_eq atTime)
  have paired := hostReads_finish_handoff (agreed := agreed) reads rows.handOffs_complete named listenerNamed
    donorRecord listenerRecord different selection donorHeld listenerHeld takes pair admitted logged clean passive
    fresh fits openedOk hostTime donorClosed
  let received := fun n => if n = listenerId then listenerPre ++ [opened] else
    csSnoc cs donorId donorPre priorDonor close.ev n
  have donorAfter : received donorId = donorPre ++ [extendLast priorDonor close.ev] := by
    simp only [received, different, ↓reduceIte, csSnoc]
  have reported := hostReads_handoff_normal_report rx more (paired := received) paired rows.handOffs_complete
    named donorAfter hostTime active.matched.no_pending_obl
    (entries_time_le_of_hostReads reads hostTime named priorDonor (List.mem_of_getLast? active.latest))
  let after := csSnoc received donorId donorPre (extendLast priorDonor close.ev) report.ev
  have frame : HandoffSlotFrame donorId listenerId cs after l lf close receive report :=
    handoff_slot_frame l cs donorId listenerId donorPre listenerPre priorDonor opened rx more
  have retiredEq : extendLast (extendLast priorDonor close.ev) report.ev = retired := by
    change extendMany (extendMany priorDonor [close.ev]) [report.ev] = retired
    exact TcpLayerTopTimersTickReads.extendMany_append _ _ _
  refine ⟨after, frame, ?_, ?_, reported.1, retiredEq ▸ reported.2⟩
  · simp only [after, csSnoc, ↓reduceIte, retiredEq]
  · simp only [after, csSnoc, different.symm, ↓reduceIte, received]

/-- The accepted SYN reads the same listener history with the donor's close
and report in the host log. -/
theorem handoff_listener_match
    {rx : Rx} {more : RecvMore} {inc : Inc Msg} {pair : Lookup.Pair AddressesRoutes.Address}
    {donorId listenerId : Nat} {row : conn.Conn B E}
    (distinct : listenerId ≠ donorId)
    (ordinary : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [.host (.conn listenerId ⟨some pair, none, .entry (.received rx more)⟩)]) listenerId row inc) :
    RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ handoffEvents donorId listenerId pair rx more) listenerId row inc := by
  apply TcpLayerTopCloseHelpers.rmi_of_subLog _ _ ordinary
  · apply mem_names_of_conn_mem (x := ⟨some pair, none, .entry (.received rx more)⟩)
    rw [toHostLog_append, handoffEvents_log]
    simp
  · let receive : Tagged Msg := ⟨some pair, none, .entry (.received rx more)⟩
    have singleton : toHostLog [CallsEv.host (.conn listenerId receive)] = [.conn listenerId receive] := rfl
    rw [toHostLog_append, handoffEvents_log, toHostLog_append, singleton, subLog_append, subLog_append]
    simp [subLog, distinct.symm, receive]

/-- The final record map reads the donor's former sender state and the
listener's original SYN at the same host offsets after the report. -/
theorem handoff_reported_receipt [noCookie : NoCookieKey cookieKey]
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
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
  have noCookieEq := noCookie.eq
  subst noCookieEq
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
  apply nextStart_of_handoff
  rw [show (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]).toConn.proto =
    inc.proto ++ [.closed t .handOff] from proto, List.getLast?_concat]

/-- The recipient extends its LISTEN record with an ordinary initial SYN. -/
theorem handoff_opened_inc_facts {waiting : Inc Msg} (pair : Lookup.Pair AddressesRoutes.Address)
    (agreed : Agreed) (rx : Rx) (more : RecvMore)
    (before : TcpLayerTopTimersTickFrameRe.IncFacts waiting) (quiet : waiting.proto = [])
    (initial : rx.seg.isInitialSyn = true) (process : rx.d.action = .process) :
    TcpLayerTopTimersTickFrameRe.IncFacts
      { waiting with pair := pair, agreed := agreed, own := waiting.own ++ [.entry (.received rx more)] } :=
  TcpLayerTopTimersTickFrameRe.IncFacts.of_listener_receive
    (TcpLayerTopHandshakeListenSynTrace.proto_accept_listen_syn waiting pair agreed rx more quiet)
    initial process before.1

/-- The final history adds exactly the reported donor and the accepted
listener incarnations. Both earlier prefixes keep their record facts. -/
theorem handoff_record_facts [noCookie : NoCookieKey cookieKey]
    (rows : RowsInv mem laws config tcpKey cookieKey host cs l)
    {donorId listenerId : Nat} {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame donorId listenerId cs after l lf close receive report)
    (donorNamed : donorId ∈ names (toHostLog l)) (listenerNamed : listenerId ∈ names (toHostLog l))
    {donorPre listenerPre : List (Inc Msg)} {priorDonor waiting opened : Inc Msg} {t : Nat}
    (donorBefore : cs donorId = donorPre ++ [priorDonor])
    (listenerBefore : cs listenerId = listenerPre ++ [waiting])
    (donorAfter : after donorId = donorPre ++
      [extendMany priorDonor [closeEv t .handOff, (reportTag t .closedNormally).ev]])
    (listenerAfter : after listenerId = listenerPre ++ [opened])
    (openedFacts : TcpLayerTopTimersTickFrameRe.IncFacts opened)
    (n : Nat) (named : n ∈ names (toHostLog lf)) (inc : Inc Msg) (member : inc ∈ after n) :
    TcpLayerTopTimersTickFrameRe.IncFacts inc := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have before : ∀ n ∈ names (toHostLog l), ∀ inc ∈ cs n,
      TcpLayerTopTimersTickFrameRe.IncFacts inc :=
    fun n named c member => ⟨rows.reopen_no_syn_data n named c member,
      rows.listen_start_clean n named c member, rows.all_syns_ws n named c member⟩
  by_cases nd : n = donorId
  · subst n
    rw [donorAfter] at member
    rcases List.mem_append.mp member with prior | last
    · apply before donorId donorNamed inc
      rw [donorBefore]
      exact List.mem_append_left _ prior
    · obtain rfl := List.mem_singleton.mp last
      apply handoff_donor_inc_facts t (before donorId donorNamed priorDonor ?_)
      rw [donorBefore]
      exact List.mem_append_right _ List.mem_cons_self
  · by_cases nl : n = listenerId
    · subst n
      rw [listenerAfter] at member
      rcases List.mem_append.mp member with prior | last
      · apply before listenerId listenerNamed inc
        rw [listenerBefore]
        exact List.mem_append_left _ prior
      · obtain rfl := List.mem_singleton.mp last
        exact openedFacts
    · rw [frame.other_records nd nl] at member
      exact before n (handoff_old_name frame donorNamed listenerNamed named) inc member

/-- The donor's report discharges its terminal obligations in the final
host history. The timed read comes from the shared closed-record proof. -/
theorem handoff_donor_closed_inc [noCookie : NoCookieKey cookieKey]
    {inc : Inc Msg} {n t : Nat}
    (clock : ClockInv mem laws config.receive_bytes tcpKey cookieKey final lf)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog lf) after (tcpCookieTags cookieKey))
    (facts : ∀ n ∈ names (toHostLog lf), ∀ c ∈ after n,
      TcpLayerTopTimersTickFrameRe.IncFacts c)
    (named : n ∈ names (toHostLog lf))
    (member : extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev] ∈ after n)
    (done : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]).log)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    TcpLayerTopTimersTickLogParts.ClosedIncOk config tcpKey cookieKey lf n
      (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨net, route, _, _⟩ := (reads.1 n named).incOk _ member
  have terminal := handoff_reported_proto inc t
  have endedNow : ended (extendMany inc [closeEv t .handOff, (reportTag t .closedNormally).ev]).proto =
      true := by
    rw [terminal]
    exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  refine TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended endedNow route ?_ ?_ (by exact_flag done)
    (fun _ _ _ _ _ => Or.inr (Or.inr endedNow)) (fun _ _ _ _ _ _ _ => Or.inr endedNow)
    (TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv clock reads
      (fun n seen c inRecord => (facts n seen c inRecord).1)
      (fun n seen c inRecord => (facts n seen c inRecord).2.1) named member endedNow)
  · rw [terminal]
    exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _
  · rw [terminal]
    exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _

/-- A closed final record was closed before the handoff or is the retired donor. -/
theorem handoff_closed_source [noCookie : NoCookieKey cookieKey]
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (donorSlot : SlotSome mem host donor previous) (listenerSlot : SlotSome mem host listener next)
    {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive report)
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    {donorPre listenerPre : List (Inc Msg)} {priorDonor waiting retired opened : Inc Msg}
    (donorBefore : cs (slotRecordId donor previous) = donorPre ++ [priorDonor])
    (listenerBefore : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (donorAfter : after (slotRecordId donor previous) = donorPre ++ [retired])
    (listenerAfter : after (slotRecordId listener next) = listenerPre ++ [opened])
    (recipient : ActiveRowOwns mem laws final lf (slotRecordId listener next) opened)
    (n : Nat) (named : n ∈ names (toHostLog lf)) (inc : Inc Msg) (member : inc ∈ after n)
    (unowned : ¬ ActiveRowOwns mem laws final lf n inc) :
    (n ∈ names (toHostLog l) ∧ inc ∈ cs n ∧ ¬ ActiveRowOwns mem laws host l n inc) ∨
      (n = slotRecordId donor previous ∧ inc = retired) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq

  have beforeNamed := handoff_old_name frame donorNamed listenerNamed named
  have carry (prior : inc ∈ cs n) (unownedBefore : ¬ ActiveRowOwns mem laws host l n inc) :
      (n ∈ names (toHostLog l) ∧ inc ∈ cs n ∧ ¬ ActiveRowOwns mem laws host l n inc) ∨
        (n = slotRecordId donor previous ∧ inc = retired) :=
    Or.inl ⟨beforeNamed, prior, unownedBefore⟩
  have carryEarlier {pre : List (Inc Msg)} {latest : Inc Msg} (record : cs n = pre ++ [latest])
      (prior : inc ∈ pre) : ¬ ActiveRowOwns mem laws host l n inc := by
    rintro ⟨_, _, _, _, _, matched⟩
    have linked := (reads.1 n beforeNamed).linked
    rw [record] at linked
    exact Bool.false_ne_true (matched.not_ended.symm.trans
      (TcpLayerTopDataRelOnTime.linked_init_ended linked inc prior))
  by_cases nd : n = slotRecordId donor previous
  · subst n
    rw [donorAfter] at member
    rcases List.mem_append.mp member with prior | last
    · exact carry (donorBefore.symm ▸ List.mem_append_left _ prior)
        (carryEarlier donorBefore prior)
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inr ⟨rfl, rfl⟩
  · by_cases nl : n = slotRecordId listener next
    · subst n
      rw [listenerAfter] at member
      rcases List.mem_append.mp member with prior | last
      · exact carry (listenerBefore.symm ▸ List.mem_append_left _ prior)
          (carryEarlier listenerBefore prior)
      · obtain rfl := List.mem_singleton.mp last
        exact (unowned recipient).elim
    · refine carry (frame.other_records nd nl ▸ member) ?_
      rintro ⟨i, row, slot, live, recordId, matched⟩
      have notDonor : i ≠ donor := by
        intro eq
        subst i
        obtain ⟨_, _, _, readDonor⟩ := donorSlot
        have same := TcpLayerTopRowsInvPlus.slotSome_eq_of_row slot readDonor
        subst row
        exact nd recordId.symm
      have notListener : i ≠ listener := by
        intro eq
        subst i
        obtain ⟨_, _, _, readListener⟩ := listenerSlot
        have same := TcpLayerTopRowsInvPlus.slotSome_eq_of_row slot readListener
        subst row
        exact nl recordId.symm
      have afterSlot := AcceptedHandoff.slot_after mem run slot
      rw [ite_eq_right notDonor, ite_eq_right notListener] at afterSlot
      have afterClose := TcpLayerTopCloseHelpers.rmi_other_slot (xs := [close]) nd frame.close_log matched
      have afterReceive := TcpLayerTopCloseHelpers.rmi_other_slot (xs := [receive]) nl frame.receive_log afterClose
      have afterReport := TcpLayerTopCloseHelpers.rmi_other_slot (xs := [report]) nd frame.report_log afterReceive
      exact unowned ⟨i, row, afterSlot, live, recordId, afterReport⟩

/-- The two changed histories have exact last incarnations. Other closed
records keep their terminal facts and read their timed clauses in the final log. -/
theorem handoff_closed_inc_facts [noCookie : NoCookieKey cookieKey]
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey cookieKey host cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (afterReads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog lf) after (tcpCookieTags cookieKey))
    (afterClock : ClockInv mem laws config.receive_bytes tcpKey cookieKey final lf)
    (donorSlot : SlotSome mem host donor previous) (listenerSlot : SlotSome mem host listener next)
    {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive report)
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    {donorPre listenerPre : List (Inc Msg)} {priorDonor waiting retired opened : Inc Msg}
    (donorBefore : cs (slotRecordId donor previous) = donorPre ++ [priorDonor])
    (listenerBefore : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (donorAfter : after (slotRecordId donor previous) = donorPre ++ [retired])
    (listenerAfter : after (slotRecordId listener next) = listenerPre ++ [opened])
    (facts : ∀ n ∈ names (toHostLog lf), ∀ c ∈ after n, TcpLayerTopTimersTickFrameRe.IncFacts c)
    (retiredOk : TcpLayerTopTimersTickLogParts.ClosedIncOk config tcpKey cookieKey lf
      (slotRecordId donor previous) retired)
    (recipient : ActiveRowOwns mem laws final lf (slotRecordId listener next) opened)
    (n : Nat) (named : n ∈ names (toHostLog lf)) (inc : Inc Msg) (member : inc ∈ after n)
    (unowned : ¬ ActiveRowOwns mem laws final lf n inc) :
    TcpLayerTopTimersTickLogParts.ClosedIncOk config tcpKey cookieKey lf n inc := by
  have noCookieEq := noCookie.eq
  subst noCookieEq

  rcases handoff_closed_source run reads donorSlot listenerSlot frame donorNamed listenerNamed
      donorBefore listenerBefore donorAfter listenerAfter recipient n named inc member unowned with
    ⟨beforeNamed, prior, unownedBefore⟩ | ⟨rfl, rfl⟩
  · obtain ⟨endedNow, untimed, _⟩ := rows.closed_inc_ended n beforeNamed inc prior unownedBefore
    exact ⟨endedNow, untimed, TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv afterClock afterReads
      (fun id seen c inRecord => (facts id seen c inRecord).1)
      (fun id seen c inRecord => (facts id seen c inRecord).2.1) named member endedNow⟩
  · exact retiredOk

end TcpLayerTopCloseArriveHandoff
