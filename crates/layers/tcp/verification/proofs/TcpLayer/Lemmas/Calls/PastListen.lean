import RfcFormTcpHeldReadings
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Stream.OpenRefused
import TcpProtoSpec.SendStream

/-! # A connection a record holds is past LISTEN, in every reading of the log

A record holds a pair when its connection log is past `Phase.start` or its last OPEN was active (`stateOf`).
Past `Phase.start` the peer's SYN has come, or this side sent a SYN before it: such a SYN has no ACK
(`SendRules`), so it answers an active OPEN (`SynRequiresOpenOk`, RFC 9293 3.10.1). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream

set_option autoImplicit false

namespace TcpLayerCalls

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

private theorem event_of_split {cfgOf : Secret → LocalConfig} {net : Network} {a : Agreed} {before after : List Event} {e : Event}
    (valid : ValidTraceUntimed cfgOf secret net tolPpm a (before ++ e :: after)) :
    EventOk net (cfgOf secret) a (before, e) := by
  refine valid.2.2.2.2.2.2.2.2.2.2 (before, e) ?_
  rw [List.append_cons]
  refine withPrefix_append_mem ?_
  rw [Progress.withPrefix_append]
  exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem opened_of_split {a : Agreed} {before after : List (Entry Message)} {x : Tx} {m : SendMore}
    {reopened : Bool} (rule : SynRequiresOpenOk a (before ++ .sent x m :: after) reopened)
    (initial : x.seg.isInitialSyn = true) : openedActively before = true := by
  refine rule (before, .sent x m) ?_ initial
  rw [List.append_cons]
  refine prefixes_append _ _ ?_
  rw [prefixes_append_singleton]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- A log past `Phase.start` has the peer's SYN or an active OPEN. -/
theorem past_listen_of_phase {cfgOf : Secret → LocalConfig} {net : Network} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (begun : phase a (proj tr) ≠ .start) :
    (peerSyn (proj tr)).isSome = true ∨ ∃ t la b r, Entry.user t (.openActive la b r) ∈ tr := by
  by_cases known : (peerSyn (proj tr)).isSome = true
  · exact .inl known
  refine .inr ?_
  have sent : ourSyns (proj tr) ≠ [] := fun none_ => begun (by
    simp [phase, established, Bool.eq_false_iff.mpr known, none_])
  obtain ⟨seg, member⟩ := List.exists_mem_of_ne_nil _ sent
  obtain ⟨inside, syn⟩ := List.mem_filter.mp member
  obtain ⟨x, inTxs, rfl⟩ := List.mem_map.mp inside
  obtain ⟨event, inProj, is⟩ := List.mem_filterMap.mp inTxs
  obtain rfl : event = .sent x := by
    cases event <;> simp [Event.tx?] at is
    rw [is]
  obtain ⟨entry, inLog, shows⟩ := List.mem_filterMap.mp inProj
  obtain ⟨m, rfl⟩ : ∃ m, entry = .sent x m := by
    have shape := trace.1 entry inLog
    cases entry with
    | wire e => cases Option.some.inj shows; exact shape.elim
    | sent y m => cases Option.some.inj shows; exact ⟨m, rfl⟩
    | user t call => cases call <;> cases shows
    | _ => cases shows
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inLog
  have valid := trace.valid_trace
  have split : proj (before ++ .sent x m :: after) = proj before ++ .sent x :: proj after := by
    rw [proj_append]; rfl
  rw [split] at valid known
  have rules : SendRules net (cfgOf secret) a (proj before) x :=
    (event_of_split valid).2.2.2.2.2.2.2.1
  have noAck : x.seg.header.flags.ack = false := by
    by_contra ack
    have early := (rules.2.2.2.2.2.1 syn (Bool.eq_true_of_not_eq_false ack)).1
    refine known (Option.isSome_iff_ne_none.mpr fun none_ => ?_)
    rw [TcpLayerTopHandshakeHostLog.peerSyn_none_of_append none_] at early
    cases early
  have active := opened_of_split trace.syn_requires_open (by
    unfold Segment.isInitialSyn; rw [noAck]; simpa [Segment.isSyn] using syn)
  obtain ⟨_, t, la, b, r, -, at_⟩ := TcpLayerTopStreamOpenRefused.openActive_of_openedActively _ active
  exact ⟨t, la, b, r, List.mem_append_left _ (List.mem_of_getElem? at_)⟩

/-- The connection log of a pair a record holds has the peer's SYN or an active OPEN. -/
theorem past_listen_of_tcb {whole : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {cookies : Option Cookie.Tag} (reads : HostReads cfgOf secret tolPpm cfg whole cs cookies) {nm : Nat}
    (named : nm ∈ names whole) (holds : (recordAt cs whole nm).tcbs ≠ []) {c : Inc Message}
    {l : List (Ev Message)} (now : current (cs nm) (subLog nm whole).length = some (c, l)) :
    (peerSyn (proj (entries l))).isSome = true ∨
      ∃ t la b r, Entry.user t (.openActive la b r) ∈ entries l := by
  have record := reads.1 nm named
  obtain ⟨last, isLast⟩ : ∃ last, (cs nm).getLast? = some last := by
    obtain ⟨⟨_, _, is, -⟩, -⟩ := record
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have length : (subLog nm whole).length = ((cs nm).map fun z => z.own).flatten.length := by
    have := congrArg List.length record.2.2.2.2.2.1
    simpa using this
  rw [length, Uniq.current_last _ _ isLast] at now
  cases now
  rw [Uniq.recordAt_tcbs record isLast] at holds
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 _ (List.mem_of_getLast? isLast)
  by_cases start : phase c.agreed c.proto = .start
  · unfold Uniq.tcbsOf at holds
    rw [start] at holds
    have active : openedActively (entries c.log) = true := by
      by_contra no
      have : activeOpen c.log = false := Bool.eq_false_iff.mpr no
      simp [this] at holds
    obtain ⟨_, t, la, b, r, -, at_⟩ := TcpLayerTopStreamOpenRefused.openActive_of_openedActively _ active
    exact .inr ⟨t, la, b, r, List.mem_of_getElem? at_⟩
  · exact past_listen_of_phase trace start

/-- The record of a released name is given up: no OPEN is in it after the RELEASE. -/
theorem given_up_of_release {whole : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {cookies : Option Cookie.Tag} (reads : HostReads cfgOf secret tolPpm cfg whole cs cookies) {nm : Nat}
    (named : nm ∈ names whole) (openFirst : Uniq.OpenFirst (subLog nm whole)) {x : Tagged Message}
    (inside : x ∈ subLog nm whole) {t : Nat} (is : x.ev = .entry (.user t .release)) :
    RecordGivenUp (subLog nm whole) := by
  obtain ⟨before, after, split⟩ := List.append_of_mem inside
  refine ⟨before, x, after, split, ⟨_, is, rfl⟩, fun y later => ?_⟩
  by_contra open_
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp later
  have at_ : (subLog nm whole)[before.length + (j + 1)]? = some y := by
    rw [split, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ, atJ]
  have := Uniq.open_index_zero (reads.1 nm named) openFirst (Uniq.passiveFirst_of_hostRules reads.2 nm) at_
    (Bool.eq_true_of_not_eq_false open_)
  omega

end TcpLayerCalls
