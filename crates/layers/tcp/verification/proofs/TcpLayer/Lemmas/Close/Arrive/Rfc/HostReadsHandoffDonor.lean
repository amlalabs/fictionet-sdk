import TcpLayer.Lemmas.Recoverable.EndpointFinish.EndpointTraceUntimedAndNoPendingSnocAbortRst
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.HostReadsSnocListenSyn
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Shared.IncReopensExtendLast
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRecoverable TcpLayerTopHandshakeReclaim
open TcpLayerTopTimersTickReads (extendMany current_key_extendMany)
open TcpLayerTopHandshakeHostLog (subLog_snoc_eq subLog_snoc_ne awaitsAt_snoc_ne
  current_append_own_extend_le current_append_left current_append_right current_end incAt_append_left
  totalOwn
  totalOwn_append totalOwn_cons totalOwn_nil)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveHandoff

variable {Secret Message : Type} {cfgOf : Secret → NamedConfig}
  {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- A TIME-WAIT donor closes before its ordinary deadline. It still owes its
normal close report. -/
private theorem endpointTraceUntimed_snoc_timeWaitHandoff {cfgOf : Secret → LocalConfig}     {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) (t : Nat)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (pending : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (noAbort : tr.any Entry.abortCall = false)
    (time : ∀ x ∈ tr, x.time ≤ t)
    (live : ended (proj tr) = false) (noReset : awaitingRstClose (proj tr) = false)
    (noAbortPending : pendingAbort a (proj tr) = false)
    (timeWaitNow : timeWait a (proj tr) = true) (beforeDeadline : t < twAnchor a (proj tr) + 2 * mslMs) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t .handOff)])
      reopened staleOffer handedOff cookie := by
  have valid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := by
    obtain ⟨_, _, _, _, valid, _⟩ := trace
    exact valid
  have active : activeClose a (proj tr) = true := ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp timeWaitNow).1).1
  have closedValid : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.wire (.closed t .handOff)])) := by
    rw [proj_snoc_closed]
    exact validTraceUntimed_snoc_closed net a (proj tr) t .handOff valid
      (entry_time_le_of_proj time) live noReset
      (by rw [noAbortPending]; intro impossible; cases impossible)
      (by simp [lastAck, active])
      (fun _ expired => (Nat.not_le_of_lt beforeDeadline expired).elim) timeWaitNow
  have normal : CloseCause.handOff = .finished ∨ CloseCause.handOff = .timeWaitDone ∨
      CloseCause.handOff = .handOff := Or.inr (Or.inr rfl)
  exact endpointTraceUntimed_snoc_closed_normal net a tr reopened t .handOff normal
    trace pending noAbort time closedValid

/-- The donor's TIME-WAIT handoff is a normal close before its deadline.
The intervening listener arrival belongs to the listener's own history. -/
theorem endpointTraceUntimed_and_noPending_append_timeWaitHandoff {cfgOf : Secret → LocalConfig}     {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) (t : Nat)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (pending : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (noAbort : tr.any Entry.abortCall = false)
    (time : ∀ x ∈ tr, x.time ≤ t)
    (live : ended (proj tr) = false) (noReset : awaitingRstClose (proj tr) = false)
    (noAbortPending : pendingAbort a (proj tr) = false)
    (timeWaitNow : timeWait a (proj tr) = true) (beforeDeadline : t < twAnchor a (proj tr) + 2 * mslMs) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t .handOff), .report t .closedNormally]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t .handOff), .report t .closedNormally]) reopened (cookie := cookie) := by
  have closed := endpointTraceUntimed_snoc_timeWaitHandoff net a tr reopened t trace pending
    noAbort time live noReset noAbortPending timeWaitNow beforeDeadline
  simpa only [List.append_assoc, List.singleton_append] using
    endpointTraceUntimed_and_noPending_snoc_report_closedNormally net a tr reopened t .handOff
      (Or.inr (Or.inr rfl)) closed pending time

/-- Append the donor's close before taking the SYN on the selected listener.
The completed handoff will use the recipient as the very next host event. -/
theorem hostReads_snoc_handoff_donor {cookies : Option TcpProtoSpec.Cookie.Tag}    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {donor : Nat} {pre : List (Inc Message)} {inc : Inc Message} {t : Nat}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (named : donor ∈ names log) (record : cs donor = pre ++ [inc])
    (listening : ∃ listener ∈ (held cs log).listening, listener.takes inc.pair)
    (pending : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (noAbort : (entries inc.log).any Entry.abortCall = false)
    (time : ∀ x ∈ entries inc.log, x.time ≤ t)
    (hostTime : ∀ x ∈ log, ∀ u, x.time = some u → u ≤ t)
    (live : ended inc.proto = false) (noReset : awaitingRstClose inc.proto = false)
    (noAbortPending : pendingAbort inc.agreed inc.proto = false)
    (timeWaitNow : timeWait inc.agreed inc.proto = true)
    (beforeDeadline : t < twAnchor inc.agreed inc.proto + 2 * mslMs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor (closeTag t .handOff)])
      (csSnoc cs donor pre inc (.entry (.wire (.closed t .handOff)))) cookies := by
  let x : Tagged Message := closeTag t .handOff
  let closed := extendLast inc x.ev
  have history := reads.1 donor named
  have present : inc ∈ cs donor := by rw [record]; simp
  obtain ⟨net, network, validEvents, trace⟩ := history.incOk inc present
  have entryLog : entries closed.log = entries inc.log ++ [.wire (.closed t .handOff)] :=
    TcpLayerTopCloseHelpers.entries_extendLast_entry inc (.wire (.closed t .handOff))
  have proto : closed.proto = inc.proto ++ [.closed t .handOff] := by
    change proj (entries closed.log) = _
    rw [entryLog, proj_snoc_closed]
    rfl
  have ended : TcpProtoSpec.ended closed.proto = true := by
    rw [proto]
    exact ended_snoc_closed _ _ _
  have closedTrace := endpointTraceUntimed_snoc_timeWaitHandoff net inc.agreed (entries inc.log)
    inc.start.isReopened t trace pending noAbort time live noReset noAbortPending timeWaitNow beforeDeadline
  have historical := history
  rw [record] at historical
  obtain ⟨_, linked, pairs, earlierReopens, _⟩ := historical
  have reopens := TcpLayerTopTimersTickShared.incReopens_extendLast
    (e := .wire (.closed t .handOff)) earlierReopens linked pairs
    (fun _ found => by
      obtain rfl := Option.some.inj found
      exact ⟨(fun _ impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩)
    (fun _ impossible => by cases impossible)
    (fun net' observed => by
      obtain rfl := Option.some.inj (network.symm.trans observed)
      change ValidTraceUntimed (ownConfig cfgOf donor) secret net tolPpm inc.agreed closed.proto
      change ValidTraceUntimed (ownConfig cfgOf donor) secret net tolPpm inc.agreed (proj (entries closed.log))
      rw [entryLog]
      exact closedTrace.valid_trace)
  have oldRead : closed.Ok (ownConfig cfgOf donor) secret tolPpm cfg (hostStaleOffer log cs donor inc)
      (hostHandedOff log cs donor inc) := by
    refine ⟨net, network, ?_, ?_⟩
    · intro e member
      change e ∈ inc.own ++ [x.ev] at member
      rcases List.mem_append.mp member with former | added
      · exact validEvents e former
      · obtain rfl := List.mem_singleton.mp added
        trivial
    · rw [entryLog]
      exact_flag closedTrace
  have ok := incOk_snoc_no_receive reads named record x
    (by simp [x, closeTag, closeEv, entries]) complete oldRead
  have count := subLog_length_last reads named record
  have iss : HandoffIssChange log cs donor inc closed :=
    HandoffIssChange.of_eq (by rw [proto, sndState_snoc_closed]; rfl)
  refine TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn reads donor x pre inc named record
    (fun _ => TcpLayerTopCloseHelpers.nextStart_of_closed inc t .handOff (by decide))
    reopens (tagOk_close inc.pair t .handOff) complete (fun _ _ => listening) iss ok trivial
    (fun _ _ impossible => nomatch impossible) ?_ ?_ (fun _ _ _ _ _ impossible => nomatch impossible)
  · intro e member oldTime newTime oldClock newClock
    have clock : t = newTime := Option.some.inj newClock
    rw [← clock]
    exact hostTime e member oldTime oldClock
  · intro _ p _ held
    change p ∈ (stateOf (pre ++ [closed]) ((subLog donor log).length + 1)
      (awaitsAt donor (log ++ [.conn donor x]))).tcbs at held
    rw [count, TcpLayerTopCloseHelpers.stateOf_end_tcbs_empty pre inc x.ev _ ended] at held
    cases held

/-- Closing the donor frees the matched tuple. The selected listener keeps
its held socket and Timestamp offer until the SYN is logged. -/
theorem handoff_recipient_dispatch
{cookies : Option TcpProtoSpec.Cookie.Tag}    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {donor listener : Nat} {pre : List (Inc Message)} {inc : Inc Message}
    {waiting : Lookup.Awaits AddressesRoutes.Address} (rx : Rx) (more : RecvMore)
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (donorNamed : donor ∈ names log) (listenerNamed : listener ∈ names log)
    (record : cs donor = pre ++ [inc]) (different : listener ≠ donor)
    (donorPair : inc.pair ∈ (recordAt cs log donor).tcbs)
    (listenerHolds : Holds cs log listener (.listen waiting))
    (takes : waiting.takes inc.pair) (pair : pairOf inc.pair rx = inc.pair)
    (admitted : Lookup.discardsIngress rx.arrival = false)
    (logged : ListenLogged rx (cfgOf secret).host.dropListenSynFin)
    (unmapped : mappedSource inc.pair.remoteSocket.address = false) :
    let x := closeTag (Message := Message) rx.t .handOff
    let after := csSnoc cs donor pre inc x.ev
    let afterClose := log ++ [HostEv.conn donor x]
    EvOk (cfgOf secret).host.mmsSAtOpen after afterClose (.conn listener ⟨some inc.pair, none, .entry (.received rx more)⟩)
      (cfgOf secret).host.dropListenSynFin ∧
    ∀ nm, inc.pair ∉ (recordAt after afterClose nm).tcbs := by
  let x := closeTag (Message := Message) rx.t .handOff
  let after := csSnoc cs donor pre inc x.ev
  let afterClose := log ++ [HostEv.conn donor x]
  have other (nm : Nat) (ne : nm ≠ donor) : recordAt after afterClose nm = recordAt cs log nm := by
    simp only [recordAt, after, afterClose, csSnoc, ne, ↓reduceIte, subLog_snoc_ne (Ne.symm ne),
      awaitsAt_snoc_ne (Ne.symm ne)]
  have noDonor : (recordAt after afterClose donor).tcbs = [] := by
    have layout : (recordAt after afterClose donor).tcbs =
        (stateOf (pre ++ [extendLast inc x.ev]) ((subLog donor log).length + 1)
          (awaitsAt donor afterClose)).tcbs := by
      simp only [recordAt, after, afterClose, csSnoc, ↓reduceIte, subLog_snoc_eq,
        List.length_append, List.length_singleton]
    rw [layout, subLog_length_last reads donorNamed record]
    apply TcpLayerTopCloseHelpers.stateOf_end_tcbs_empty
    exact ended_extend inc rx.t .handOff
  have noTuple (nm : Nat) : inc.pair ∉ (recordAt after afterClose nm).tcbs := by
    by_cases same : nm = donor
    · subst nm
      simp [noDonor]
    · rw [other nm same]
      obtain ⟨_, _, unique, _⟩ := reads.2
      have excluded := unique log.length donor nm inc.pair (Ne.symm same)
      simpa only [List.take_length] using excluded (by simpa only [List.take_length] using donorPair)
  have listening : Holds after afterClose listener (.listen waiting) := by
    change (recordAt after afterClose listener).listening = [waiting]
    rw [other listener different]
    exact listenerHolds
  refine ⟨⟨.listen waiting, ?_, listening, fun _ _ => ⟨logged, unmapped⟩⟩, noTuple⟩
  rw [pair]
  refine ⟨admitted, ?_, ?_, takes⟩
  · intro member
    obtain ⟨nm, _, active⟩ := List.mem_flatMap.mp member
    exact noTuple nm active
  · apply List.mem_flatMap.mpr
    refine ⟨listener, ?_, ?_⟩
    · rw [TcpLayerTopRecoverable.names_append]
      exact List.mem_append_left _ listenerNamed
    · change (recordAt after afterClose listener).listening = [waiting] at listening
      rw [listening]
      exact List.mem_singleton_self _

/-- Before either event of the pair, every record still holds the same
listener and TCB at each earlier index. -/
theorem handoff_prefix_record {cookies : Option TcpProtoSpec.Cookie.Tag} {log : List (HostEv Message)}
    {cs final : Nat → List (Inc Message)} {donor listener : Nat}
    {donorPre listenerPre : List (Inc Message)} {previous waiting : Inc Message}
    {donorEvents : List (Ev Message)} {receive : Ev Message} {agreed : Agreed} {bound : fictionet_layer_tcp.conn.Bound}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (donorNamed : donor ∈ names log) (listenerNamed : listener ∈ names log)
    (donorRecord : cs donor = donorPre ++ [previous])
    (listenerRecord : cs listener = listenerPre ++ [waiting])
    (listenerAfter : final listener = listenerPre ++
      [{ waiting with pair := previous.pair, agreed := agreed, own := waiting.own ++ [receive] }])
    (donorAfter : final donor = donorPre ++ [extendMany previous donorEvents])
    (otherAfter : ∀ n, n ≠ donor → n ≠ listener → final n = cs n)
    (quiet : waiting.proto = [])
    (listenEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (i n : Nat) : recordAt final (log.take i) n = recordAt cs (log.take i) n := by
  rw [recordAt_eq, recordAt_eq]
  have boundAt (nm : Nat) (pre : List (Inc Message)) (last : Inc Message)
      (named : nm ∈ names log) (records : cs nm = pre ++ [last]) :
      (subLog nm (log.take i)).length ≤ totalOwn (pre ++ [last]) := by
    rw [totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
    exact (subLog_take_length_le nm log i).trans (subLog_length_last reads named records).le
  by_cases isDonor : n = donor
  · subst n
    rw [donorAfter, donorRecord]
    apply stateOf_congr
    apply current_key_extendMany
    rw [← subLog_length_last reads donorNamed donorRecord]
    exact subLog_take_length_le donor log i
  · by_cases isListener : n = listener
    · subst n
      rw [listenerAfter, listenerRecord]
      exact TcpLayerTopHandshakeListenSynTrace.stateOf_snoc_listen_le
        listenerPre waiting previous.pair agreed receive quiet listenEntries
        (boundAt listener listenerPre waiting listenerNamed listenerRecord) _
    · rw [otherAfter n isDonor isListener]

/-- The two record updates preserve the listener selection on the original
prefix and expose the exact positions read by the paired host receipt. -/
theorem handoff_pair_receipt
{cookies : Option TcpProtoSpec.Cookie.Tag}    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {donor listener : Nat} {donorPre listenerPre : List (Inc Message)}
    {previous waiting : Inc Message} {agreed : Agreed}
    (rx : Rx) (more : RecvMore) (bound : fictionet_layer_tcp.conn.Bound)
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (donorNamed : donor ∈ names log) (listenerNamed : listener ∈ names log)
    (donorRecord : cs donor = donorPre ++ [previous])
    (listenerRecord : cs listener = listenerPre ++ [waiting])
    (different : donor ≠ listener)
    (selection : firstMatchingListener cs log previous.pair = some listener)
    (quiet : waiting.proto = [])
    (listenEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (passive : listens waiting.log = true) (process : rx.d.action = .process)
    (fresh : twSynMayReopen rx.d.timestampOffer previous.agreed previous.proto rx.seg = true)
    (donorSuffix : List (Ev Message) := []) (suffix : List (HostEv Message) := []) :
    let close := closeTag (Message := Message) rx.t .handOff
    let received : Tagged Message := ⟨some previous.pair, none, .entry (.received rx more)⟩
    let listenerOpened : Inc Message := { waiting with
      pair := previous.pair, agreed := agreed, own := waiting.own ++ [received.ev] }
    let donorFinal := extendMany previous (close.ev :: donorSuffix)
    let final := fun n => if n = listener then listenerPre ++ [listenerOpened]
      else if n = donor then donorPre ++ [donorFinal] else cs n
    ∃ receipt : HostHandoffAtOffset (log ++ .conn donor close :: .conn listener received :: suffix)
      final listener (total listenerPre) listenerOpened,
      receipt.index = log.length ∧ receipt.previous = donorFinal ∧ receipt.previousLog = previous.log := by
  let close := closeTag (Message := Message) rx.t .handOff
  let received : Tagged Message := ⟨some previous.pair, none, .entry (.received rx more)⟩
  let listenerOpened : Inc Message := { waiting with
    pair := previous.pair, agreed := agreed, own := waiting.own ++ [received.ev] }
  let donorFinal := extendMany previous (close.ev :: donorSuffix)
  let final := fun n => if n = listener then listenerPre ++ [listenerOpened]
    else if n = donor then donorPre ++ [donorFinal] else cs n
  have donorCount := subLog_length_last reads donorNamed donorRecord
  have listenerCount := subLog_length_last reads listenerNamed listenerRecord
  have donorLength : (subLog donor log).length = totalOwn (donorPre ++ [previous]) := by
    rw [donorCount, totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
    rfl
  have atDonor : final donor = donorPre ++ [donorFinal] := by
    simp only [final, different, ↓reduceIte]
  have atListener : final listener = listenerPre ++ [listenerOpened] := ite_eq_left rfl
  have selection' : firstMatchingListener final log previous.pair = some listener := by
    rw [firstMatchingListener_congr (cs₂ := cs)]
    · exact selection
    · intro n _
      have same := handoff_prefix_record (donorEvents := close.ev :: donorSuffix) (receive := received.ev)
        reads donorNamed listenerNamed donorRecord listenerRecord atListener atDonor
        (fun _ nd nl => by simp only [final, nd, nl, ↓reduceIte])
        quiet listenEntries log.length n
      simpa only [List.take_length] using congrArg (·.listening) same
  have donorCurrent : current (final donor) (subLog donor log).length =
      some (donorFinal, previous.log) := by
    rw [atDonor, donorLength]
    change current (donorPre ++ [{ previous with own := previous.own ++ (close.ev :: donorSuffix) }]) _ = _
    rw [current_append_own_extend_le donorPre previous (close.ev :: donorSuffix) (Nat.le_refl _), current_end]
    have beforeLast : ¬ totalOwn (donorPre ++ [previous]) < totalOwn donorPre := by
      rw [totalOwn_append]
      omega
    simp [beforeLast, donorFinal, extendMany, Conn.log_eq]
  have nextEvent : listenerOpened.own[waiting.own.length]? = some received.ev := by
    change (waiting.own ++ [received.ev])[waiting.own.length]? = _
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have listenerCurrent : current (final listener) (total listenerPre + waiting.own.length) =
      some (listenerOpened, waiting.log) := by
    rw [atListener, current_append_right listenerPre [listenerOpened] (by simp)
      (by exact Nat.le_add_right _ _)]
    have position : total listenerPre + waiting.own.length - totalOwn listenerPre =
        waiting.own.length := by
      change total listenerPre + waiting.own.length - total listenerPre = _
      omega
    simp [position, current, listenerOpened, Conn.log_eq]
  have empty : proj (entries waiting.log) = [] := quiet
  exact TcpLayerTopHandshakeSynRecvToListen.handoff_append_receipt
    (previous := donorFinal) (connection := listenerOpened) rx more different close rfl
    donorCurrent selection' rfl process fresh listenerCount nextEvent listenerCurrent
    (by rw [empty]; rfl) (by rw [empty]; rfl) passive suffix

/-- Append the recipient SYN to the prefix ending in its donor close.
The listener uses the ordinary SYN writer and completes the exact handoff. -/
theorem hostReads_snoc_handoff_listener {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv TcpLayerTopInv.Msg)} {cs : Nat → List (Inc TcpLayerTopInv.Msg)}
    {donor listener : Nat} {tag : Tagged TcpLayerTopInv.Msg} {init : List (Inc TcpLayerTopInv.Msg)}
    {inc : Inc TcpLayerTopInv.Msg} {rx : Rx} {more : RecvMore}
    {pair : Lookup.Pair AddressesRoutes.Address} {agreed : Agreed}
    (bound : fictionet_layer_tcp.conn.Bound)
    (reads : HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor tag]) cs cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (named : listener ∈ names (log ++ [.conn donor tag]))
    (record : cs listener = init ++ [inc])
    (quiet : inc.proto = [])
    (unaddressed : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (listenEntries : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (noPair : ∀ y ∈ (subLog listener (log ++ [.conn donor tag])).drop
      ((subLog listener (log ++ [.conn donor tag])).length - inc.own.length), y.pair = none)
    (live : ended (({ inc with
      pair := pair, agreed := agreed, own := inc.own ++ [.entry (.received rx more)] } :
      Inc TcpLayerTopInv.Msg).proto) = false)
    (fits : TagOk pair (⟨some pair, none, .entry (.received rx more)⟩ : Tagged TcpLayerTopInv.Msg))
    (ok : ({ inc with
      pair := pair, agreed := agreed, own := inc.own ++ [.entry (.received rx more)] } :
      Inc TcpLayerTopInv.Msg).Ok (ownConfig cfgOf listener) secret tolPpm cfg)
    (receive : EvOk (cfgOf secret).host.mmsSAtOpen cs (log ++ [.conn donor tag])
      (.conn listener ⟨some pair, none, .entry (.received rx more)⟩) (cfgOf secret).host.dropListenSynFin)
    (time : ∀ a ∈ log ++ [.conn donor tag], ∀ t, a.time = some t → t ≤ rx.t)
    (unique : ∀ other, other ≠ listener →
      pair ∉ (recordAt cs (log ++ [.conn donor tag]) other).tcbs) :
    let received : Tagged TcpLayerTopInv.Msg := ⟨some pair, none, .entry (.received rx more)⟩
    let opened : Inc TcpLayerTopInv.Msg := { inc with
      pair := pair, agreed := agreed, own := inc.own ++ [received.ev] }
    let records := fun n => if n = listener then init ++ [opened] else cs n
    (∃ receipt : HostHandoffAtOffset (log ++ [.conn donor tag, .conn listener received])
        records listener (total init) opened,
      receipt.index = log.length) →
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor tag, .conn listener received]) records cookies := by
  dsimp only
  rintro ⟨receipt, boundary⟩
  let opened : Inc TcpLayerTopInv.Msg := { inc with
    pair := pair, agreed := agreed, own := inc.own ++ [.entry (.received rx more)] }
  have proto := TcpLayerTopHandshakeListenSynTrace.proto_accept_listen_syn inc pair agreed rx more quiet
  have unsent : (sndState opened.agreed opened.proto).iss = none := by
    change opened.proto = _ at proto
    rw [proto]
    simp [sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  rw [← List.singleton_append, ← List.append_assoc]
  exact TcpLayerTopHandshakeListenSynTrace.hostReads_snoc_listen_syn reads listener bound pair agreed
    rx more init inc named record quiet unaddressed listenEntries noPair live fits ok
    (fun before => by
      rw [List.append_assoc, List.singleton_append]
      refine TcpLayerTopFrameToListen.handOffsOk_append_pair
        (TcpLayerTopFrameToListen.handOffsOk_prefix before) complete receipt boundary ?_
      intro next atNext iss assigned
      have ownBound : receipt.ownIndex < opened.own.length := receipt.ownBound
      have bound : total init + receipt.ownIndex < total init + opened.own.length := by omega
      have atOwner := incAt_snoc_of_lt init opened _ bound
      rw [ite_eq_right (by omega)] at atOwner
      simp only [↓reduceIte] at atNext
      change incAt (init ++ [opened]) (total init + receipt.ownIndex) = some next at atNext
      obtain rfl := Option.some.inj (atOwner.symm.trans atNext)
      rw [unsent] at assigned
      cases assigned)
    receive time unique

/-- Both record writes preserve the agreed options and the log read at any
earlier donor event. The listener's current incarnation contains no close. -/
theorem handoff_prior_donor_current {cookies : Option TcpProtoSpec.Cookie.Tag} {log : List (HostEv Message)}
    {cs final : Nat → List (Inc Message)} {donor listener : Nat}
    {donorPre listenerPre : List (Inc Message)} {previous waiting opened : Inc Message}
    {donorEvents : List (Ev Message)} {bound : fictionet_layer_tcp.conn.Bound}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (donorNamed : donor ∈ names log) (listenerNamed : listener ∈ names log)
    (donorRecord : cs donor = donorPre ++ [previous])
    (listenerRecord : cs listener = listenerPre ++ [waiting])
    (listenerAfter : final listener = listenerPre ++ [opened])
    (donorAfter : final donor = donorPre ++ [extendMany previous donorEvents])
    (otherAfter : ∀ n, n ≠ donor → n ≠ listener → final n = cs n)
    (listenerEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    {i n : Nat} {tag : Tagged Message} {t : Nat}
    (atTag : log[i]? = some (.conn n tag)) (closes : tag.ev = .entry (.wire (.closed t .handOff))) :
    (current (final n) (subLog n (log.take i)).length).map key =
      (current (cs n) (subLog n (log.take i)).length).map key := by
  by_cases selected : n = listener
  · subst n
    have events := (reads.1 listener listenerNamed).ownEvents
    rw [listenerRecord] at events
    have before := TcpLayerTopHandshakeListenSynTrace.entry_before_last_listen
      events listenerEntries atTag closes id
    rw [listenerAfter, listenerRecord, current_append_left listenerPre [opened] before,
      current_append_left listenerPre [waiting] before]
  · by_cases isDonor : n = donor
    · subst n
      rw [donorAfter, donorRecord]
      apply current_key_extendMany
      rw [← subLog_length_last reads donorNamed donorRecord]
      exact subLog_take_length_le donor log i
    · rw [otherAfter n isDonor selected]

/-- A completed handoff in the prefix cannot have used the incarnation
currently waiting for a SYN on the selected listener. -/
theorem handoff_prior_listener_index {cookies : Option TcpProtoSpec.Cookie.Tag} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {listener : Nat}
    {listenerPre : List (Inc Message)} {waiting : Inc Message} {bound : fictionet_layer_tcp.conn.Bound}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (listenerNamed : listener ∈ names log) (records : cs listener = listenerPre ++ [waiting])
    (listenerEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    {i n t : Nat} {tag receive : Tagged Message}
    (atTag : log[i]? = some (.conn n tag)) (closes : tag.ev = .entry (.wire (.closed t .handOff)))
    (atNext : log[i + 1]? = some (.conn listener receive)) :
    (subLog listener (log.take (i + 1))).length < totalOwn listenerPre := by
  have events := (reads.1 listener listenerNamed).ownEvents
  rw [records] at events
  obtain ⟨_, _, _, _, successor⟩ := reads.2.handOffsOk i n tag t atTag closes
  obtain ⟨_, _, _, _, _, atRecv, receives, _, _, _, _⟩ :=
    successor (List.getElem?_eq_some_iff.mp atNext).1
  obtain ⟨_, sameTag⟩ := HostEv.conn.inj (Option.some.inj (atNext.symm.trans atRecv))
  subst receive
  exact TcpLayerTopHandshakeListenSynTrace.entry_before_last_listen events listenerEntries atNext receives id

/-- The native handoff writer uses the donor close prefix and the ordinary
listener acceptance. All old records are read at their original offsets. -/
theorem hostReads_finish_handoff {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (TcpProtoSpec.HostCalls.CallsEv TcpLayerTopInv.Msg)}
    {cs : Nat → List (Inc TcpLayerTopInv.Msg)}
    {donor listener : Nat} {donorPre listenerPre : List (Inc TcpLayerTopInv.Msg)}
    {previous waiting : Inc TcpLayerTopInv.Msg} {rx : Rx} {more : RecvMore} {agreed : Agreed}
    {bound : fictionet_layer_tcp.conn.Bound} {address : Lookup.Awaits AddressesRoutes.Address}
    (reads : HostReads cfgOf secret tolPpm cfg (TcpProtoSpec.HostCalls.toHostLog l) cs cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (TcpProtoSpec.HostCalls.toHostLog l))
    (donorNamed : donor ∈ names (TcpProtoSpec.HostCalls.toHostLog l))
    (listenerNamed : listener ∈ names (TcpProtoSpec.HostCalls.toHostLog l))
    (donorRecord : cs donor = donorPre ++ [previous])
    (listenerRecord : cs listener = listenerPre ++ [waiting])
    (different : donor ≠ listener)
    (selection : firstMatchingListener cs (TcpProtoSpec.HostCalls.toHostLog l) previous.pair = some listener)
    (donorPair : previous.pair ∈ (recordAt cs (TcpProtoSpec.HostCalls.toHostLog l) donor).tcbs)
    (listenerHolds : Holds cs (TcpProtoSpec.HostCalls.toHostLog l) listener (.listen address))
    (takes : address.takes previous.pair)
    (pair : pairOf previous.pair rx = previous.pair)
    (admitted : Lookup.discardsIngress rx.arrival = false)
    (logged : ListenLogged
      rx (cfgOf secret).host.dropListenSynFin)
    (unmapped : mappedSource previous.pair.remoteSocket.address = false)
    (clean : TcpLayerTopHandshakeListenSynTrace.ListenClean l listener bound waiting)
    (passive : listens waiting.log = true)
    (fresh : twSynMayReopen rx.d.timestampOffer previous.agreed previous.proto rx.seg = true)
    (fits : TagOk previous.pair (⟨some previous.pair, none, .entry (.received rx more)⟩ :
      Tagged TcpLayerTopInv.Msg))
    (ok : ({ waiting with
      pair := previous.pair, agreed := agreed, own := waiting.own ++ [.entry (.received rx more)] } :
      Inc TcpLayerTopInv.Msg).Ok (ownConfig cfgOf listener) secret tolPpm cfg)
    (time : ∀ a ∈ TcpProtoSpec.HostCalls.toHostLog l, ∀ t, a.time = some t → t ≤ rx.t) :
    let log := TcpProtoSpec.HostCalls.toHostLog l
    let close := closeTag (Message := TcpLayerTopInv.Msg) rx.t .handOff
    let received : Tagged TcpLayerTopInv.Msg := ⟨some previous.pair, none, .entry (.received rx more)⟩
    let opened : Inc TcpLayerTopInv.Msg := { waiting with
      pair := previous.pair, agreed := agreed, own := waiting.own ++ [received.ev] }
    let afterDonor := csSnoc cs donor donorPre previous close.ev
    let final := fun n => if n = listener then listenerPre ++ [opened] else afterDonor n
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor close]) afterDonor cookies →
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor close, .conn listener received]) final cookies := by
  dsimp only
  intro mid
  obtain ⟨quiet, unaddressed, entriesOk, noPair⟩ := clean
  obtain ⟨dispatch, unique⟩ := handoff_recipient_dispatch rx more reads donorNamed listenerNamed
    donorRecord different.symm donorPair listenerHolds takes pair admitted logged unmapped
  have receipt := handoff_pair_receipt (agreed := agreed) rx more bound reads donorNamed listenerNamed donorRecord
    listenerRecord different selection quiet entriesOk passive logged.1 fresh
  have proto := TcpLayerTopHandshakeListenSynTrace.proto_accept_listen_syn waiting previous.pair agreed rx more quiet
  refine hostReads_snoc_handoff_listener (donor := donor) (listener := listener) bound mid complete
    (TcpLayerTopFrameToListen.mem_names_append.mpr (Or.inl listenerNamed))
    (by simp only [csSnoc, different.symm, ↓reduceIte]; exact listenerRecord)
    quiet unaddressed entriesOk (by rwa [subLog_snoc_ne different])
    (by rw [proto]; simp [ended, withPrefix, withPrefixAux, logged.1])
    fits ok dispatch ?_ (fun n _ => unique n) (receipt.imp fun _ exactReceipt => exactReceipt.1)
  intro e member timestamp clockRead
  rcases List.mem_append.mp member with old | donorClose
  · exact time e old timestamp clockRead
  · obtain rfl := List.mem_singleton.mp donorClose
    exact (Option.some.inj clockRead).symm.le

end TcpLayerTopCloseArriveHandoff
