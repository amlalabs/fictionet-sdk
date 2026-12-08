import TcpLayer.Lemmas.Recoverable.EndpointFinish.EndpointTraceUntimedAndNoPendingSnocAbortRst
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.HostReadsSnocListenSyn
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Inv.TopInv.RowsInvKeep

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRecoverable TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeHostLog (subLog_snoc_eq subLog_snoc_ne awaitsAt_snoc_ne
  current_snoc_own_extend_le current_append_left current_append_right current_end incAt_append_left
  stateOf_snoc_own_extend_le totalOwn
  totalOwn_append totalOwn_cons totalOwn_nil)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveHandoff

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig}
  {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- A TIME-WAIT donor closes before its ordinary deadline. It still owes its
normal close report. -/
private theorem endpointTraceUntimed_snoc_timeWaitHandoff
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) (t : Nat)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff)
    (pending : NoPendingEndpointObligations cfg a tr reopened)
    (noAbort : tr.any Entry.abortCall = false)
    (time : ∀ x ∈ tr, x.time ≤ t)
    (live : ended (proj tr) = false) (noReset : awaitingRstClose (proj tr) = false)
    (noAbortPending : pendingAbort a (proj tr) = false)
    (timeWaitNow : timeWait a (proj tr) = true) (beforeDeadline : t < twAnchor a (proj tr) + 2 * mslMs) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t .handOff)])
      reopened staleOffer handedOff := by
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
theorem endpointTraceUntimed_and_noPending_append_timeWaitHandoff
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) (t : Nat)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff)
    (pending : NoPendingEndpointObligations cfg a tr reopened)
    (noAbort : tr.any Entry.abortCall = false)
    (time : ∀ x ∈ tr, x.time ≤ t)
    (live : ended (proj tr) = false) (noReset : awaitingRstClose (proj tr) = false)
    (noAbortPending : pendingAbort a (proj tr) = false)
    (timeWaitNow : timeWait a (proj tr) = true) (beforeDeadline : t < twAnchor a (proj tr) + 2 * mslMs) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t .handOff), .report t .closedNormally]) reopened staleOffer handedOff ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t .handOff), .report t .closedNormally]) reopened := by
  have closed := endpointTraceUntimed_snoc_timeWaitHandoff net a tr reopened t trace pending
    noAbort time live noReset noAbortPending timeWaitNow beforeDeadline
  simpa only [List.append_assoc, List.singleton_append] using
    endpointTraceUntimed_and_noPending_snoc_report_closedNormally net a tr reopened t .handOff
      (Or.inr (Or.inr rfl)) closed pending time

/-- Append the donor's close before taking the SYN on the selected listener.
The completed handoff will use the recipient as the very next host event. -/
theorem hostReads_snoc_handoff_donor
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {donor : Nat} {pre : List (Inc Message)} {inc : Inc Message} {t : Nat}
    (reads : HostReads cfgOf secret tolPpm cfg log cs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (named : donor ∈ names log) (record : cs donor = pre ++ [inc])
    (listening : ∃ listener ∈ (held cs log).listening, listener.takes inc.pair)
    (reopens : IncReopens cfgOf secret tolPpm (pre ++ [extendLast inc (.entry (.wire (.closed t .handOff)))]))
    (pending : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) inc.start.isReopened)
    (noAbort : (entries inc.log).any Entry.abortCall = false)
    (time : ∀ x ∈ entries inc.log, x.time ≤ t)
    (hostTime : ∀ x ∈ log, ∀ u, x.time = some u → u ≤ t)
    (live : ended inc.proto = false) (noReset : awaitingRstClose inc.proto = false)
    (noAbortPending : pendingAbort inc.agreed inc.proto = false)
    (timeWaitNow : timeWait inc.agreed inc.proto = true)
    (beforeDeadline : t < twAnchor inc.agreed inc.proto + 2 * mslMs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor (closeTag t .handOff)])
      (csSnoc cs donor pre inc (.entry (.wire (.closed t .handOff)))) := by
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
  have oldRead : closed.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs donor inc)
      (hostHandedOff log cs donor inc) := by
    refine ⟨net, network, ?_, ?_⟩
    · intro e member
      change e ∈ inc.own ++ [x.ev] at member
      rcases List.mem_append.mp member with former | added
      · exact validEvents e former
      · obtain rfl := List.mem_singleton.mp added
        trivial
    · rw [entryLog]
      exact endpointTraceUntimed_snoc_timeWaitHandoff net inc.agreed (entries inc.log)
        inc.start.isReopened t trace pending noAbort time live noReset noAbortPending
        timeWaitNow beforeDeadline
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
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {donor listener : Nat} {pre : List (Inc Message)} {inc : Inc Message}
    {waiting : Lookup.Awaits AddressesRoutes.Address} (rx : Rx) (more : RecvMore)
    (reads : HostReads cfgOf secret tolPpm cfg log cs)
    (donorNamed : donor ∈ names log) (listenerNamed : listener ∈ names log)
    (record : cs donor = pre ++ [inc]) (different : listener ≠ donor)
    (donorPair : inc.pair ∈ (recordAt cs log donor).tcbs)
    (listenerHolds : Holds cs log listener (.listen waiting))
    (takes : waiting.takes inc.pair) (pair : pairOf inc.pair rx = inc.pair)
    (admitted : Lookup.discardsIngress rx.arrival = false)
    (logged : ListenLogged (tsForNewAt cs log listener) rx (cfgOf secret).dropListenSynFin) :
    let x := closeTag (Message := Message) rx.t .handOff
    let after := csSnoc cs donor pre inc x.ev
    let afterClose := log ++ [HostEv.conn donor x]
    EvOk after afterClose (.conn listener ⟨some inc.pair, none, .entry (.received rx more)⟩)
      (cfgOf secret).dropListenSynFin ∧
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
  have offers : tsForNewAt after afterClose listener = tsForNewAt cs log listener := by
    simp only [tsForNewAt, after, afterClose, csSnoc, different, ↓reduceIte, subLog_snoc_ne (Ne.symm different)]
  refine ⟨⟨.listen waiting, ?_, listening, fun _ _ => offers.symm ▸ logged⟩, noTuple⟩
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
theorem handoff_prefix_record {log : List (HostEv Message)}
    {cs final : Nat → List (Inc Message)} {donor listener : Nat}
    {donorPre listenerPre : List (Inc Message)} {previous waiting : Inc Message}
    {close receive : Ev Message} {agreed : Agreed} {bound : fictionet_layer_tcp.conn.Bound}
    (reads : HostReads cfgOf secret tolPpm cfg log cs)
    (donorNamed : donor ∈ names log) (listenerNamed : listener ∈ names log)
    (donorRecord : cs donor = donorPre ++ [previous])
    (listenerRecord : cs listener = listenerPre ++ [waiting])
    (different : donor ≠ listener)
    (listenerAfter : final listener = listenerPre ++
      [{ waiting with pair := previous.pair, agreed := agreed, own := waiting.own ++ [receive] }])
    (otherAfter : ∀ n, n ≠ listener → final n = csSnoc cs donor donorPre previous close n)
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
    rw [otherAfter donor different, donorRecord]
    simpa only [csSnoc, ↓reduceIte, extendLast] using
      stateOf_snoc_own_extend_le donorPre previous close (boundAt donor donorPre previous donorNamed donorRecord)
        (awaitsAt donor (log.take i))
  · by_cases isListener : n = listener
    · subst n
      rw [listenerAfter, listenerRecord]
      exact TcpLayerTopHandshakeListenSynTrace.stateOf_snoc_listen_le
        listenerPre waiting previous.pair agreed receive quiet listenEntries
        (boundAt listener listenerPre waiting listenerNamed listenerRecord) _
    · rw [otherAfter n isListener, show csSnoc cs donor donorPre previous close n = cs n from ite_eq_right isDonor]

/-- The two record updates preserve the listener selection on the original
prefix and expose the exact positions read by the paired host receipt. -/
theorem handoff_pair_receipt
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {donor listener : Nat} {donorPre listenerPre : List (Inc Message)}
    {previous waiting : Inc Message} {agreed : Agreed}
    (rx : Rx) (more : RecvMore) (bound : fictionet_layer_tcp.conn.Bound)
    (reads : HostReads cfgOf secret tolPpm cfg log cs)
    (donorNamed : donor ∈ names log) (listenerNamed : listener ∈ names log)
    (donorRecord : cs donor = donorPre ++ [previous])
    (listenerRecord : cs listener = listenerPre ++ [waiting])
    (different : donor ≠ listener)
    (selection : firstMatchingListener cs log previous.pair = some listener)
    (quiet : waiting.proto = [])
    (listenEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (passive : listens waiting.log = true) (process : rx.d.action = .process)
    (fresh : twSynMayReopen rx.d.timestampOffer previous.agreed previous.proto rx.seg = true) :
    let close := closeTag (Message := Message) rx.t .handOff
    let received : Tagged Message := ⟨some previous.pair, none, .entry (.received rx more)⟩
    let listenerOpened : Inc Message := { waiting with
      pair := previous.pair, agreed := agreed, own := waiting.own ++ [received.ev] }
    let afterDonor := csSnoc cs donor donorPre previous close.ev
    let final := fun n => if n = listener then listenerPre ++ [listenerOpened] else afterDonor n
    ∃ receipt : HostHandoffAtOffset (log ++ [.conn donor close, .conn listener received])
      final listener (total listenerPre) listenerOpened, receipt.index = log.length := by
  let close := closeTag (Message := Message) rx.t .handOff
  let received : Tagged Message := ⟨some previous.pair, none, .entry (.received rx more)⟩
  let listenerOpened : Inc Message := { waiting with
    pair := previous.pair, agreed := agreed, own := waiting.own ++ [received.ev] }
  let afterDonor := csSnoc cs donor donorPre previous close.ev
  let final := fun n => if n = listener then listenerPre ++ [listenerOpened] else afterDonor n
  have donorCount := subLog_length_last reads donorNamed donorRecord
  have listenerCount := subLog_length_last reads listenerNamed listenerRecord
  have donorLength : (subLog donor log).length = totalOwn (donorPre ++ [previous]) := by
    rw [donorCount, totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
    rfl
  have atDonor : final donor = donorPre ++ [extendLast previous close.ev] := by
    simp only [final, afterDonor, different, ↓reduceIte, csSnoc]
  have atListener : final listener = listenerPre ++ [listenerOpened] := ite_eq_left rfl
  have selection' : firstMatchingListener final log previous.pair = some listener := by
    rw [firstMatchingListener_congr (cs₂ := cs)]
    · exact selection
    · intro n _
      have same := handoff_prefix_record (close := close.ev) (receive := received.ev)
        reads donorNamed listenerNamed donorRecord listenerRecord different atListener
        (fun k different => ite_eq_right different) quiet listenEntries log.length n
      simpa only [List.take_length] using congrArg (·.listening) same
  have donorCurrent : current (final donor) (subLog donor log).length =
      some (extendLast previous close.ev, previous.log) := by
    rw [atDonor, donorLength]
    change current (donorPre ++ [{ previous with own := previous.own ++ [close.ev] }]) _ = _
    rw [current_snoc_own_extend_le donorPre previous close.ev (Nat.le_refl _), current_end]
    have beforeLast : ¬ totalOwn (donorPre ++ [previous]) < totalOwn donorPre := by
      rw [totalOwn_append]
      omega
    simp [beforeLast, extendLast, Conn.log_eq]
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
    (previous := extendLast previous close.ev) rx more different close rfl
    donorCurrent selection' rfl process fresh listenerCount nextEvent listenerCurrent
    (by rw [empty]; rfl) (by rw [empty]; rfl) passive

/-- Append the recipient SYN to the prefix ending in its donor close.
The listener uses the ordinary SYN writer and completes the exact handoff. -/
theorem hostReads_snoc_handoff_listener {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv TcpLayerTopInv.Msg)} {cs : Nat → List (Inc TcpLayerTopInv.Msg)}
    {donor listener : Nat} {tag : Tagged TcpLayerTopInv.Msg} {init : List (Inc TcpLayerTopInv.Msg)}
    {inc : Inc TcpLayerTopInv.Msg} {rx : Rx} {more : RecvMore}
    {pair : Lookup.Pair AddressesRoutes.Address} {agreed : Agreed}
    (bound : fictionet_layer_tcp.conn.Bound)
    (reads : HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor tag]) cs)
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
      Inc TcpLayerTopInv.Msg).Ok cfgOf secret tolPpm cfg)
    (receive : EvOk cs (log ++ [.conn donor tag])
      (.conn listener ⟨some pair, none, .entry (.received rx more)⟩) (cfgOf secret).dropListenSynFin)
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
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor tag, .conn listener received]) records := by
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
theorem handoff_prior_donor_current {log : List (HostEv Message)}
    {cs final : Nat → List (Inc Message)} {donor listener : Nat}
    {donorPre listenerPre : List (Inc Message)} {previous waiting opened : Inc Message}
    {close : Ev Message} {bound : fictionet_layer_tcp.conn.Bound}
    (reads : HostReads cfgOf secret tolPpm cfg log cs)
    (donorNamed : donor ∈ names log) (listenerNamed : listener ∈ names log)
    (donorRecord : cs donor = donorPre ++ [previous])
    (listenerRecord : cs listener = listenerPre ++ [waiting])
    (listenerAfter : final listener = listenerPre ++ [opened])
    (otherAfter : ∀ n, n ≠ listener → final n = csSnoc cs donor donorPre previous close n)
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
  · rw [otherAfter _ selected]
    exact current_key_csSnoc_prefix donorRecord (subLog_length_last reads donorNamed donorRecord) close i n

/-- A completed handoff in the prefix cannot have used the incarnation
currently waiting for a SYN on the selected listener. -/
theorem handoff_prior_listener_index {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {listener : Nat}
    {listenerPre : List (Inc Message)} {waiting : Inc Message} {bound : fictionet_layer_tcp.conn.Bound}
    (reads : HostReads cfgOf secret tolPpm cfg log cs)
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
theorem hostReads_finish_handoff {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (TcpProtoSpec.HostCalls.CallsEv TcpLayerTopInv.Msg)}
    {cs : Nat → List (Inc TcpLayerTopInv.Msg)}
    {donor listener : Nat} {donorPre listenerPre : List (Inc TcpLayerTopInv.Msg)}
    {previous waiting : Inc TcpLayerTopInv.Msg} {rx : Rx} {more : RecvMore} {agreed : Agreed}
    {bound : fictionet_layer_tcp.conn.Bound} {address : Lookup.Awaits AddressesRoutes.Address}
    (reads : HostReads cfgOf secret tolPpm cfg (TcpProtoSpec.HostCalls.toHostLog l) cs)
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
    (logged : ListenLogged (tsForNewAt cs (TcpProtoSpec.HostCalls.toHostLog l) listener)
      rx (cfgOf secret).dropListenSynFin)
    (clean : TcpLayerTopHandshakeListenSynTrace.ListenClean l listener bound waiting)
    (passive : listens waiting.log = true)
    (fresh : twSynMayReopen rx.d.timestampOffer previous.agreed previous.proto rx.seg = true)
    (fits : TagOk previous.pair (⟨some previous.pair, none, .entry (.received rx more)⟩ :
      Tagged TcpLayerTopInv.Msg))
    (ok : ({ waiting with
      pair := previous.pair, agreed := agreed, own := waiting.own ++ [.entry (.received rx more)] } :
      Inc TcpLayerTopInv.Msg).Ok cfgOf secret tolPpm cfg)
    (time : ∀ a ∈ TcpProtoSpec.HostCalls.toHostLog l, ∀ t, a.time = some t → t ≤ rx.t) :
    let log := TcpProtoSpec.HostCalls.toHostLog l
    let close := closeTag (Message := TcpLayerTopInv.Msg) rx.t .handOff
    let received : Tagged TcpLayerTopInv.Msg := ⟨some previous.pair, none, .entry (.received rx more)⟩
    let opened : Inc TcpLayerTopInv.Msg := { waiting with
      pair := previous.pair, agreed := agreed, own := waiting.own ++ [received.ev] }
    let afterDonor := csSnoc cs donor donorPre previous close.ev
    let final := fun n => if n = listener then listenerPre ++ [opened] else afterDonor n
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor close]) afterDonor →
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn donor close, .conn listener received]) final := by
  dsimp only
  intro mid
  obtain ⟨quiet, unaddressed, entriesOk, noPair⟩ := clean
  obtain ⟨dispatch, unique⟩ := handoff_recipient_dispatch rx more reads donorNamed listenerNamed
    donorRecord different.symm donorPair listenerHolds takes pair admitted logged
  have receipt := handoff_pair_receipt (agreed := agreed) rx more bound reads donorNamed listenerNamed donorRecord
    listenerRecord different selection quiet entriesOk passive logged.1 fresh
  have proto := TcpLayerTopHandshakeListenSynTrace.proto_accept_listen_syn waiting previous.pair agreed rx more quiet
  refine hostReads_snoc_handoff_listener (donor := donor) (listener := listener) bound mid complete
    (TcpLayerTopFrameToListen.mem_names_append.mpr (Or.inl listenerNamed))
    (by simp only [csSnoc, different.symm, ↓reduceIte]; exact listenerRecord)
    quiet unaddressed entriesOk (by rwa [subLog_snoc_ne different])
    (by rw [proto]; simp [ended, withPrefix, withPrefixAux, logged.1])
    fits ok dispatch ?_ (fun n _ => unique n) receipt
  intro e member timestamp clockRead
  rcases List.mem_append.mp member with old | donorClose
  · exact time e old timestamp clockRead
  · obtain rfl := List.mem_singleton.mp donorClose
    exact (Option.some.inj clockRead).symm.le

section Rows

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

end Rows

end TcpLayerTopCloseArriveHandoff
