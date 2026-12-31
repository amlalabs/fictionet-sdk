import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceivedOfTcb

/-! # A received segment recorded with the offer the host read

`incOk_snoc_received_non_stale` reads a received segment that is no silent
TIME-WAIT SYN drop. A bare SYN silently dropped in TIME-WAIT is recorded with
the Timestamps offer of the listener the host found for it (RFC 6191 section 2,
`hostStaleOffer`), or with the record's own setting when no listener matches.
`incOk_snoc_received_host_offer` reads either kind of arrival under the host
observations of the grown log.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopHandshakeHostLog
open TcpLayerTopRecoverable (subLog_length_last csSnoc extendLast
  current_key_csSnoc_prefix stateOf_congr handoffRead_eq_of_current_key tsForNewAt_eq_of_current_key)

set_option autoImplicit false

namespace TcpLayerTopDataRfcHostRx

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {Message : Type}

/-- Read a received packet under the host observations of the grown log. A
silently dropped TIME-WAIT SYN carries the offer of the first matching listener
before it, or the record's own setting when none matches; any other arrival
carries the record's own setting. The record's log before the packet is read
under any offers `anyOffer`. -/
theorem incOk_snoc_received_host_offer {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    {anyOffer : Nat → List (Option Bool)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (named : nm ∈ names log) (records : cs nm = init ++ [last])
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (fresh : extendLast last (.entry (.received x m)) ∉ init)
    (offered :
      (timeWait last.agreed last.proto = true ∨
        (phase last.agreed last.proto = .start ∧ x.seg.isInitialSyn = true ∧
          x.d.action = .replyRst)) →
      if isTwSynDrop last.agreed last.proto x then
        x.d.timestampOffer = ((firstMatchingListener cs log last.pair).map (tsForNewAt cs log)).getD
          (tsOfferSetting last.agreed (entries last.log) last.start.isReopened)
      else x.d.timestampOffer = tsOfferSetting last.agreed (entries last.log) last.start.isReopened)
    (before : (extendLast last (.entry (.received x m))).Ok (ownConfig cfgOf nm) secret tolPpm cfg anyOffer
      (hostHandedOff log cs nm last)) :
    let tag : Tagged Message := ⟨some last.pair, none, .entry (.received x m)⟩
    let after := extendLast last tag.ev
    let next := csSnoc cs nm init last tag.ev
    after.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer (log ++ [.conn nm tag]) next nm after)
      (hostHandedOff (log ++ [.conn nm tag]) next nm after) := by
  intro tag after next
  have old := reads.1 nm named
  have atLength := subLog_length_last reads named records
  have freshRecords : next nm = init ++ [after] := ite_eq_left rfl
  have frame := current_key_csSnoc_prefix records atLength tag.ev
  have listening (i n : Nat) :
      (recordAt next (log.take i) n).listening = (recordAt cs (log.take i) n).listening :=
    congrArg (·.listening) (stateOf_congr (awaitsAt n (log.take i)) (frame i n))
  have handed := incOk_replace_handedOff_extendLast
    (suf := [.conn nm tag]) (tail' := []) records freshRecords (by simp)
    old.ownEvents rfl rfl rfl rfl old.incOk before complete
    (by
      intro i _ _ _ _ outside _ _ successor
      have bound := (List.getElem?_eq_some_iff.mp successor).1
      simp only [List.length_append, List.length_singleton] at bound
      omega)
    (fun i n _ _ _ _ _ => handoffRead_eq_of_current_key (frame i n))
    (fun i _ n _ => listening i n)
  obtain ⟨net, networkRead, events, trace⟩ := handed
  obtain ⟨_, _, _, priorTrace⟩ := before
  have appended : entries after.log = entries last.log ++ [.received x m] := by
    change entries (last.carried ++ (last.own ++ [.entry (.received x m)])) = _
    rw [← List.append_assoc, entries_snoc_entry]
    rfl
  have prior : TimestampOfferOkWith anyOffer last.agreed (entries after.log) last.start.isReopened :=
    priorTrace.timestampOfferOk
  have oldAll : ∀ d ∈ cs nm, TimestampOfferOkWith (hostStaleOffer log cs nm d) d.agreed
      (entries d.log) d.start.isReopened := fun d member => by
    obtain ⟨_, _, _, earlier⟩ := old.incOk d member
    exact earlier.timestampOfferOk
  have recordsSame : ∀ hIdx, hIdx < log.length → ∀ n ∈ names (log.take hIdx),
      (recordAt next (log.take hIdx) n).listening = (recordAt cs (log.take hIdx) n).listening ∧
      tsForNewAt next (log.take hIdx) n = tsForNewAt cs (log.take hIdx) n :=
    fun i _ n _ => ⟨listening i n, tsForNewAt_eq_of_current_key (frame i n)⟩
  refine ⟨net, networkRead, events, trace.replace_timestampOfferOk ⟨prior.1, ?_⟩⟩
  intro i r more got relevant
  have agreed : after.agreed = last.agreed := rfl
  have start : after.start = last.start := rfl
  rw [agreed, start]
  by_cases inside : i < (entries last.log).length
  · by_cases dropped : isTwSynDrop last.agreed (proj ((entries after.log).take i)) r = true
    · simp only [dropped, ↓reduceIte]
      have agree := hostStaleOffer_extendLast_old_agree (suf := [.conn nm tag]) (tail := [tag.ev])
        records freshRecords old.ownEvents rfl rfl rfl rfl rfl oldAll recordsSame i r more inside
        got dropped
      cases offers : hostStaleOffer (log ++ [.conn nm tag]) next nm after i with
      | nil =>
        exfalso
        unfold hostStaleOffer at offers
        rw [freshRecords, incPriorLens_last_of_not_mem fresh] at offers
        cases offers
      | cons first rest =>
        intro o member
        exact agree o (by rw [offers]; exact member)
    · have earlier := prior.2 i r more got relevant
      simp only [dropped, Bool.false_eq_true, ↓reduceIte] at earlier ⊢
      exact earlier
  · rw [appended, List.getElem?_append_right (Nat.le_of_not_lt inside)] at got
    have atEnd : i = (entries last.log).length := by
      have bound := (List.getElem?_eq_some_iff.mp got).1
      simp only [List.length_singleton] at bound
      omega
    subst i
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at got
    obtain ⟨rfl, rfl⟩ := got
    have entryPrefix : (entries after.log).take (entries last.log).length = entries last.log := by
      rw [appended, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    rw [entryPrefix] at relevant ⊢
    have read := offered relevant
    change (if isTwSynDrop last.agreed (proj (entries last.log)) x then _ else _) at read
    have offers : hostStaleOffer (log ++ [.conn nm tag]) next nm after (entries last.log).length =
        [(firstMatchingListener cs log last.pair).map (tsForNewAt cs log)] :=
      hostStaleOffer_snoc_new_entry (log := log) (cs := cs) (cs' := next) (nm := nm)
      (init := init) (inc := last) (t := tag) (x := x) (m := m) rfl records freshRecords
      old.ownEvents fresh
      (fun n _ => ⟨by have same := listening log.length n; rwa [List.take_length] at same,
        by have same := tsForNewAt_eq_of_current_key (frame log.length n)
           rwa [List.take_length] at same⟩)
    by_cases dropped : isTwSynDrop last.agreed (proj (entries last.log)) x = true
    · simp only [dropped, ↓reduceIte] at read ⊢
      rw [offers]
      intro o member
      rw [List.mem_singleton.mp member]
      exact read
    · simp only [dropped, Bool.false_eq_true, ↓reduceIte] at read ⊢
      exact read

#print axioms incOk_snoc_received_host_offer

end TcpLayerTopDataRfcHostRx
