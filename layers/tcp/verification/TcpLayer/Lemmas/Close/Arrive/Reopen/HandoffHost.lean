import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Host.ReadsFinish
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopRecoverable TcpLayerTopInv TcpLayerTopCloseArriveReopen

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveHandoff

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The wire close queues a normal report and the original SYN starts the
listener's incarnation. -/
def handoffEvents (donor listener : Nat) (pair : Lookup.Pair AddressesRoutes.Address)
    (rx : Rx) (more : RecvMore) : List (CallsEv Msg) :=
  [.host (.conn donor (closeTag rx.t .handOff)),
    .host (.conn listener ⟨some pair, none, .entry (.received rx more)⟩),
    .queueReport donor rx.t .closedNormally]

theorem handoffEvents_log (donor listener : Nat) (pair : Lookup.Pair AddressesRoutes.Address)
    (rx : Rx) (more : RecvMore) :
    toHostLog (handoffEvents donor listener pair rx more) =
      [.conn donor (closeTag rx.t .handOff),
        .conn listener ⟨some pair, none, .entry (.received rx more)⟩,
        .conn donor (reportTag rx.t .closedNormally)] := rfl

theorem handoffEvents_time {donor listener : Nat} {pair : Lookup.Pair AddressesRoutes.Address}
    {rx : Rx} {more : RecvMore} {e : CallsEv Msg}
    (member : e ∈ handoffEvents donor listener pair rx more) : e.time = some rx.t := by
  simp only [handoffEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> rfl

theorem handoffEvents_owed (l : List (CallsEv Msg)) (donor listener : Nat)
    (pair : Lookup.Pair AddressesRoutes.Address) (rx : Rx) (more : RecvMore) :
    owedState (l ++ handoffEvents donor listener pair rx more) = owedState l := by
  rw [owedState_append]
  cases owedState l <;> rfl

theorem handoffEvents_reports {l : List (CallsEv Msg)} {prs : List (Nat × Report)}
    (donor listener : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (rx : Rx) (more : RecvMore)
    (history : pendingReports l = some prs) :
    pendingReports (l ++ handoffEvents donor listener pair rx more) =
      some (prs ++ [(donor, .closedNormally)]) := by
  rw [pendingReports_append, history, Option.bind_some]
  simp [handoffEvents, pendingReportsFrom, reportsStep,
    TcpLayerTopCloseHelpers.upsertReport_closedNormally]

/-- The three logged events use the same record writes as the donor close,
listener accept and report writers. -/
def handoff_slot_frame (l : List (CallsEv Msg)) (cs : Nat → List (Inc Msg))
    (donor listener : Nat) (donorPre listenerPre : List (Inc Msg))
    (previous opened : Inc Msg) (rx : Rx) (more : RecvMore) :
    let close := closeTag (Message := Msg) rx.t .handOff
    let receive : Tagged Msg := ⟨some previous.pair, none, .entry (.received rx more)⟩
    let report := reportTag rx.t .closedNormally
    let closed := extendLast previous close.ev
    let afterClose := csSnoc cs donor donorPre previous close.ev
    let afterReceive := fun n => if n = listener then listenerPre ++ [opened] else afterClose n
    let afterReport := csSnoc afterReceive donor donorPre closed report.ev
    HandoffSlotFrame donor listener cs afterReport l
      (l ++ handoffEvents donor listener previous.pair rx more) close receive report := by
  dsimp only
  let close := closeTag (Message := Msg) rx.t .handOff
  let receive : Tagged Msg := ⟨some previous.pair, none, .entry (.received rx more)⟩
  let ld := l ++ [CallsEv.host (.conn donor close)]
  let lm := ld ++ [CallsEv.host (.conn listener receive)]
  refine
    { closeCalls := ld
      receiveCalls := lm
      closedRecords := csSnoc cs donor donorPre previous close.ev
      receivedRecords := fun n => if n = listener then listenerPre ++ [opened]
        else csSnoc cs donor donorPre previous close.ev n
      close_log := toHostLog_append _ _
      receive_log := toHostLog_append _ _
      report_log := ?_
      close_records := fun _ nd => ite_eq_right nd
      receive_records := fun _ nl => ite_eq_right nl
      report_records := fun _ nd => ite_eq_right nd }
  have append : l ++ handoffEvents donor listener previous.pair rx more =
      lm ++ [.queueReport donor rx.t .closedNormally] := by
    simp only [lm, ld, close, receive, handoffEvents, List.append_assoc, List.singleton_append]
    rfl
  rw [append, toHostLog_append]
  rfl

/-- Append the donor's report after the recipient SYN while the donor's own
record still ends in its handoff close. -/
theorem hostReads_handoff_normal_report {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Msg)} {paired : Nat → List (Inc Msg)}
    {donor listener : Nat} {pre : List (Inc Msg)} {previous : Inc Msg}
    (rx : Rx) (more : RecvMore)
    (reads : HostReads cfgOf secret tolPpm cfg
      (toHostLog l ++ [.conn donor (closeTag rx.t .handOff),
        .conn listener ⟨some previous.pair, none, .entry (.received rx more)⟩]) paired cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (named : donor ∈ names (toHostLog l))
    (record : paired donor = pre ++ [extendLast previous (closeEv rx.t .handOff)])
    (time : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ rx.t)
    (quiet : NoPendingEndpointObligations cfg previous.agreed (entries previous.log) previous.start.isReopened (cookie := previous.own.any Ev.isRebuilt))
    (past : ∀ x ∈ entries previous.log, x.time ≤ rx.t) :
    let closed := extendLast previous (closeEv rx.t .handOff)
    let reported := extendLast closed (.entry (.report rx.t .closedNormally))
    HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ handoffEvents donor listener previous.pair rx more))
      (csSnoc paired donor pre closed (.entry (.report rx.t .closedNormally))) cookies ∧
    NoPendingEndpointObligations cfg reported.agreed (entries reported.log) reported.start.isReopened (cookie := reported.own.any Ev.isRebuilt) := by
  dsimp only
  rw [toHostLog_append, handoffEvents_log]
  have adjacent := TcpLayerTopFrameToListen.handOffsComplete_append_pair complete donor listener
    (closeTag rx.t .handOff) ⟨some previous.pair, none, .entry (.received rx more)⟩ rx more rfl
  have seen := (TcpLayerTopFrameToListen.mem_names_append
    (M := [.conn donor (closeTag rx.t .handOff),
      .conn listener ⟨some previous.pair, none, .entry (.received rx more)⟩])).mpr (Or.inl named)
  have upToReport : ∀ e ∈ (toHostLog l ++ [.conn donor (closeTag rx.t .handOff),
      .conn listener ⟨some previous.pair, none, .entry (.received rx more)⟩]), ∀ t,
      e.time = some t → t ≤ rx.t := by
    intro e member t actual
    rcases List.mem_append.mp member with old | pair
    · exact time e old t actual
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at pair
      rcases pair with rfl | rfl <;> exact (Option.some.inj actual).symm.le
  obtain ⟨full, done⟩ := hostReads_snoc_report_closedNormally reads seen (.inr (.inr rfl))
    record upToReport (by exact_flag quiet) past adjacent
  exact ⟨by simpa only [List.append_assoc, List.cons_append, List.nil_append] using full, done⟩

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : memory.Config} {tcpKey : Array U8 32#usize}
  {host final : Tcp M B E R O} {donor listener : Usize}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
  {cs : Nat → List (Inc Msg)} {l lf : List (CallsEv Msg)}

/-- The handoff keeps the reset ring and old reports and adds the donor's
normal close report. The accepted listener is ready without a deferred mark. -/
theorem handoff_host_queue
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey cookieKey deviceMtu host cs l)
    (before : HostQueueInv mem laws host l)
    (donorSlot : SlotSome mem host donor previous)
    (listenerSlot : SlotSome mem host listener next)
    (donorLive : previous.state ≠ .Closed)
    (listenerLive : next.state ≠ .Closed)
    (recipientReset : accepted.reset = .None)
    (recipientDeferred : (accepted.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (recipientAdvice : accepted.retrans.negative_advice_owed = false)
    (recipientReports : accepted.reports = next.reports)
    {rx : Rx} {more : RecvMore}
    (events : lf = l ++ handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
      (endsToPair accepted.ends) rx more) :
    HostQueueInv mem laws final lf := by
  let donorId := slotRecordId donor previous
  have keepsLog (e : CallsEv Msg) (member : e ∈ l) : e ∈ lf := by
    rw [events]
    exact List.mem_append_left _ member
  have keepsOwed : owedState lf = owedState l := by
    rw [events]
    exact handoffEvents_owed l _ _ _ rx more
  have queued (prs : List (Nat × Report)) (history : pendingReports l = some prs) :
      pendingReports lf = some (prs ++ [(donorId, .closedNormally)]) := by
    rw [events]
    exact handoffEvents_reports _ _ _ rx more history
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
    have oldNoAdvice : host.advice_owed = false := by rw [run.host_frame] at noAdvice; exact noAdvice
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, _, other⟩
    · subst row
      rw [donorAdvice]
      exact before.advice_owed_sound oldNoAdvice donor previous donorSlot
    · subst row
      exact recipientAdvice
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
