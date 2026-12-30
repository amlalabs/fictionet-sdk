import TcpLayer.Lemmas.Late.HalfOpenStays
import TcpLayer.Lemmas.ReceiveGives.LogOfCall
import TcpLayer.Top.Calls.Begun
import TcpLayer.Top.Calls.ListenerSyn
import TcpLayer.Top.Join.RecordSyn

/-! # The SYN of ours that answers a listener's SYN

A record that has no active OPEN sends a SYN only in answer to one that it took.

* `syn_of_open`: where such a SYN goes in a call that takes nothing, the connection was open before the call and had the SYN
  that it answers.
* `syn_answers`: the connection took one SYN, before it.
* `untaken_after_syn`: after it the connection takes no other SYN. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {tl tl₁ tl₂ : List (Tagged Message)} {xs ys : List (Inc Message)} {s s₂ : Inc Message → Nat → List (Option Bool)}
  {h h₂ : Inc Message → Bool} {x : Tagged Message} {tx : Tx} {more : SendMore}

/-- No active OPEN is in the logs. -/
def Undialled (zs : List (Inc Message)) : Prop := ∀ z ∈ zs, ∀ t here b route, .user t (.openActive here b route) ∉ entries z.log

private theorem heard_append (es ds : List (Ev Message)) :
    rxs (proj (entries (es ++ ds))) = rxs (proj (entries es)) ++ rxs (proj (entries ds)) := by
  rw [entries_append, proj_append]; exact List.filterMap_append

private theorem syn_append (es ds : List (Ev Message)) :
    peerSyn (proj (entries (es ++ ds))) = (peerSyn (proj (entries es))).or (peerSyn (proj (entries ds))) := by
  unfold peerSyn; rw [heard_append, List.find?_append]

private theorem entry_of_event {es : List (Entry Message)} (shape : ShapeOk es) {e : Event} (inside : e ∈ proj es) :
    (∀ tx, e = .sent tx → ∃ more, .sent tx more ∈ es) ∧ ∀ rx, e = .received rx → ∃ m, .received rx m ∈ es := by
  obtain ⟨x, inside, shows⟩ := List.mem_filterMap.mp inside
  have shape := shape x inside
  constructor <;> rintro _ rfl <;> cases x with
    | user _ call => cases call <;> cases shows
    | wire => cases shows; exact shape.elim
    | sent _ more | received _ more =>
      cases shows
      all_goals exact ⟨more, inside⟩
    | _ => cases shows

/-- An entry of a connection is an event of it, if a cookie rebuilt none. -/
private theorem event_of_entry {es : List (Ev Message)} (plain : es.any Ev.isRebuilt = false) {e : Entry Message} (inside : e ∈ entries es)
    (kind : (∃ tx more, e = .sent tx more) ∨ ∃ rx m, e = .received rx m) : .entry e ∈ es := by
  obtain ⟨v, there, of_⟩ := TcpLayerReceiveGives.mem_entries.mp inside
  have fresh := List.any_eq_false.mp plain v there
  rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases v <;> simp_all [entries, Ev.isRebuilt]

/-- A part of what brought nothing brings nothing. -/
private theorem deaf_part {es ds : List (Ev Message)} (deaf : rxs (proj (entries es)) = []) (part : ds ⊆ es) :
    rxs (proj (entries ds)) = [] :=
  List.eq_nil_of_subset_nil (deaf ▸ List.filterMap_subset _ (List.filterMap_subset _ fun e here => by
    obtain ⟨v, inside, of_⟩ := TcpLayerReceiveGives.mem_entries.mp here
    exact TcpLayerReceiveGives.mem_entries.mpr ⟨v, part inside, of_⟩))

/-- The connection that sent a segment, and its events before that segment. -/
private theorem sender {p r : List (Tagged Message)} (reads : RecReads cfgOf secret tolPpm tcpEndpointConfig (p ++ x :: r) ys s h)
    (sent : x.ev = .entry (.sent tx more)) :
    ∃ front c back bs cs, ys = front ++ c :: back ∧ c.own = bs ++ .entry (.sent tx more) :: cs ∧
      p.map Tagged.ev = (front.map fun z => z.own).flatten ++ bs ∧ r.map Tagged.ev = cs ++ (back.map fun z => z.own).flatten ∧
      x.pair = some c.pair := by
  have events := reads.2.2.2.2.2.1
  have at_ : (ys.map fun z => z.own).flatten[p.length]? = some x.ev := by rw [← events]; simp
  obtain ⟨front, c, back, j, rfl, count, own, there⟩ := TcpLayerTopJoin.split_at at_
  obtain ⟨_, there', tag⟩ := reads.2.2.2.2.2.2.2.1 p.length x (by simp)
  obtain rfl := Option.some.inj (there.symm.trans there')
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp own
  have split : c.own = c.own.take j ++ x.ev :: c.own.drop (j + 1) := by
    rw [← is, List.getElem_cons_drop, List.take_append_drop]
  have parts : p.map Tagged.ev ++ x.ev :: r.map Tagged.ev = ((front.map fun z => z.own).flatten ++ c.own.take j) ++
      x.ev :: (c.own.drop (j + 1) ++ (back.map fun z => z.own).flatten) := by
    rw [List.map_append, List.map_cons, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, split] at events
    simpa using events
  obtain ⟨before, after⟩ := List.append_inj parts (by
    rw [List.length_map, List.length_append, List.length_take, Nat.min_eq_left inside.le]; exact count)
  exact ⟨front, c, back, _, _, rfl, sent ▸ split, before, (List.cons.inj after).2, tag.2.1 (by rw [sent]; rfl)⟩

/-- A connection that no active OPEN opened took a SYN before the first one that it sent. -/
private theorem taken_before {net : Network} {a : Agreed} {before after : List (Entry Message)} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)} (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a
      (before ++ .sent tx more :: after) reopened staleOffer handedOff cookie)
    (passive : ∀ t here b route, .user t (.openActive here b route) ∉ before) (syn : tx.seg.header.flags.syn = true) :
    ∃ rx m, .received rx m ∈ before ∧ rx.seg.isInitialSyn = true ∧ rx.d.action = .process := by
  have started : isStartPhase (proj before) = false := by
    by_contra start
    obtain ⟨t, here, b, route, active⟩ := TcpLayerTopJoin.active_mem
      (TcpLayerReceiveGives.active_of_syn trace (Bool.of_not_eq_false start) syn)
    exact passive t here b route active
  exact (begun_of_left trace started).resolve_left fun ⟨t, here, b, route, active⟩ => passive t here b route active

private theorem known_of_heard {p : List Event} {rx : Rx} (heard : rx ∈ rxs p) (initial : rx.seg.isInitialSyn = true)
    (process : rx.d.action = .process) : (peerSyn p).isSome = true :=
  List.find?_isSome.mpr ⟨rx, heard, by simp_all [Segment.isInitialSyn, Segment.isSyn]⟩

private theorem heard_of_mem {log : List (Entry Message)} {rx : Rx} {m : RecvMore} (taken : .received rx m ∈ log) : rx ∈ rxs (proj log) :=
  List.mem_filterMap.mpr ⟨.received rx, List.mem_filterMap.mpr ⟨_, taken, rfl⟩, rfl⟩

/-- What the record of a peer's SYN says of the OPEN, where none was active. -/
theorem passive_of_undialled {net : Network} {a : Agreed} {log : List (Entry Message)} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a log reopened staleOffer handedOff cookie)
    (passive : ∀ t here b route, .user t (.openActive here b route) ∉ log) : passiveOpen (proj log) = true := by
  unfold passiveOpen
  cases first : peerSyn (proj log) with
  | none => rfl
  | some rx =>
    obtain ⟨before, more, after, rfl, unknown⟩ := first_syn trace.1 first
    have is : rx.seg.isSyn = true ∧ rx.d.action = .process := by simpa using List.find?_some first
    have marked := ((trace.syn_requires_open _ (mem_prefixes_split _ _ _)).2 (by rw [unknown]; rfl) is.1 is.2).1
    have idle : openedActively before = false := Bool.eq_false_iff.mpr fun active =>
      let ⟨t, here, b, route, there⟩ := TcpLayerTopJoin.active_mem active
      passive t here b route (List.mem_append_left _ there)
    simp [marked, idle]

theorem syn_of_open (one : tl₁ ≠ [] → ∃ s₁ h₁, CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁)
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂)
    (deaf : rxs (proj (entries (tl₂.map Tagged.ev))) = []) (passive : Undialled ys) (inside : x ∈ tl₂)
    (sent : x.ev = .entry (.sent tx more)) (syn : tx.seg.header.flags.syn = true) :
    tl₁ ≠ [] ∧ ∃ c₀, xs.getLast? = some c₀ ∧ ended c₀.proto = false ∧ (peerSyn c₀.proto).isSome = true ∧
      ∀ c, ys.getLast? = some c → isStartPhase c.proto = false → tx ∈ txs c.proto ∧ x.pair = some c.pair := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem inside
  have reads := two.reads
  rw [← List.append_assoc] at reads
  rw [List.map_append, List.map_cons, sent] at deaf
  obtain ⟨front, c, back, bs, cs, rfl, own, before, after, ends⟩ := sender reads sent
  have atC : (front ++ c :: back)[front.length]? = some c := by simp
  have quiet {k z} (at_ : (front ++ c :: back)[k]? = some z) := carried_quiet two.reads two.stays two.cleanListen at_
  obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? atC)
  have log : c.log = (c.carried ++ bs) ++ .entry (.sent tx more) :: cs := by unfold Conn.log; rw [own, List.append_assoc]
  have whole : entries c.log = entries (c.carried ++ bs) ++ .sent tx more :: entries cs := by rw [log, entries_append]; rfl
  -- It answers a SYN of `tl₁`.
  obtain ⟨rx, m, taken, initial, process⟩ := taken_before (whole ▸ trace) (fun t here b route active =>
    passive c (List.mem_of_getElem? atC) t here b route (whole ▸ List.mem_append_left _ active)) syn
  have came := heard_of_mem taken
  rw [heard_append, quiet atC] at came
  rw [List.map_append] at before
  obtain ⟨a, first, rfl⟩ : ∃ a, tl₁.map Tagged.ev = (front.map fun z => z.own).flatten ++ a ∧ bs = a ++ u.map Tagged.ev := by
    rcases List.append_eq_append_iff.mp before with ⟨a, -, late⟩ | ⟨a, first, own⟩
    · rw [deaf_part deaf fun v here => by simp [late, here]] at came
      cases came
    · exact ⟨a, first, own⟩
  rw [heard_append a, deaf_part deaf (List.subset_append_left _ _), List.append_nil] at came
  have part : c.own.take a.length = a := by rw [own, List.append_assoc]; exact List.take_left' rfl
  have proto : c.proto = proj (entries (c.carried ++ a)) ++ proj (entries (u.map Tagged.ev ++ .entry (.sent tx more) :: cs)) := by
    rw [← proj_append, ← entries_append]
    show proj (entries c.log) = _
    rw [log]; simp
  have heard : rx ∈ rxs (proj (entries (c.carried ++ a))) := heard_append c.carried a ▸ List.mem_append_right _ came
  have known : (peerSyn (proj (entries (c.carried ++ a)))).isSome = true := known_of_heard heard initial process
  have open_ : ended (proj (entries (c.carried ++ a))) = false :=
    ended_prefix_false (q := proj (entries (u.map Tagged.ev ++ .entry (.sent tx more) :: cs)))
      (by rw [← proto]; exact trace.valid_trace) (by simp [entries_append, proj, entries, Entry.event?])
  have some_ : tl₁ ≠ [] := fun none_ => by
    rw [none_, List.map_nil] at first
    rw [(List.append_eq_nil_iff.mp first.symm).2] at came
    cases came
  obtain ⟨_, _, one⟩ := one some_
  obtain ⟨c₀, last₀, proto₀, -⟩ := events_before_at one.reads two.reads two.stays one.cleanReopen one.cleanListen two.cleanListen atC
    (i := a.length) (by rw [part, List.take_left' rfl]; exact first) (by rw [part]; exact open_)
    (by rw [part]; intro no; rw [no] at heard; cases heard)
  rw [part] at proto₀
  refine ⟨some_, c₀, last₀, proto₀ ▸ open_, proto₀ ▸ known, fun d last started => ?_⟩
  obtain rfl | later : d = c ∨ d ∈ back := List.mem_cons.mp (List.mem_of_getLast? (by simpa [List.getLast?_append] using last))
  · refine ⟨List.mem_filterMap.mpr ⟨.sent tx, List.mem_filterMap.mpr ⟨.sent tx more, ?_, rfl⟩, rfl⟩, ends⟩
    exact whole ▸ List.mem_append_right _ List.mem_cons_self
  · -- A later connection took no SYN, so it is in the start.
    exfalso
    have member := List.mem_append_right front (List.mem_cons_of_mem c later)
    obtain ⟨k, atD⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨_, _, _, traceD⟩ := reads.2.2.2.2.2.2.2.2 d member
    have nothing : rxs d.proto = [] := by
      rw [proto_eq_carried_append_pevs, quiet atD, List.nil_append]
      refine deaf_part deaf fun v here => ?_
      rw [after]
      simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map]
      exact .inr (.inr (.inr ⟨_, ⟨d, later, rfl⟩, here⟩))
    rcases begun_of_left (post := []) (by rwa [List.append_nil]) started with ⟨t, here, b, route, active⟩ | ⟨rx, m, taken, -⟩
    · exact passive d member t here b route active
    · exact nomatch (nothing ▸ heard_of_mem taken : rx ∈ [])

/-- The first SYN of the peer that a connection processed is an event of it. -/
private theorem first_event {es : List (Ev Message)} (shape : ShapeOk (entries es)) (plain : es.any Ev.isRebuilt = false) {rx : Rx}
    (first : peerSyn (proj (entries es)) = some rx) :
    ∃ u m w, es = u ++ .entry (.received rx m) :: w ∧ peerSyn (proj (entries u)) = none := by
  induction es using List.reverseRecOn with
  | nil => cases first
  | append_singleton es v ih =>
    rw [entries_append] at shape
    rw [syn_append] at first
    rw [List.any_append, Bool.or_eq_false_iff] at plain
    cases was : peerSyn (proj (entries es)) with
    | some =>
      obtain ⟨u, m, w, rfl, unknown⟩ := ih (fun e inside => shape e (List.mem_append_left _ inside)) plain.1
        (was.trans (by simpa [was] using first))
      exact ⟨u, m, w ++ [v], by simp, unknown⟩
    | none =>
      rw [was, Option.none_or] at first
      obtain ⟨before, more, after, split, -⟩ := first_syn (fun e inside => shape e (List.mem_append_right _ inside)) first
      refine ⟨es, more, [], ?_, was⟩
      cases v <;> simp_all [entries, Ev.isRebuilt, List.singleton_eq_append_iff]

/-- After a connection processed a SYN it takes none without an ACK. -/
private theorem untaken_after_heard {net : Network} {a : Agreed} {es ds : List (Ev Message)} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)} {rx : Rx} {m : RecvMore}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a (entries (es ++ .entry (.received rx m) :: ds)) reopened
      staleOffer handedOff cookie)
    (known : (peerSyn (proj (entries es))).isSome = true) (process : rx.d.action = .process) : rx.seg.isInitialSyn = false := by
  have ok := trace.events_ok (proj (entries es), .received rx) (by
    rw [entries_append, proj_append]; exact mem_withPrefix_split _ _ _)
  simp [Segment.isInitialSyn, TcpLayerPeerFirstSyn.ack_of_processed known ok.recv_ok process]

/-- A connection takes one SYN. -/
theorem untaken_twice {net : Network} {c : Inc Message} {reopened handedOff cookie : Bool} {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig c.agreed (entries c.log) reopened staleOffer handedOff cookie)
    {i j : Nat} (lt : i < j) {rx rx' : Rx} {m m' : RecvMore} (first : c.own[i]? = some (.entry (.received rx m)))
    (initial : rx.seg.isInitialSyn = true) (process : rx.d.action = .process) (again : c.own[j]? = some (.entry (.received rx' m')))
    (process' : rx'.d.action = .process) : rx'.seg.isInitialSyn = false := by
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp again
  have log : c.log = c.carried ++ c.own.take j ++ .entry (.received rx' m') :: c.own.drop (j + 1) := by
    rw [← is, List.append_assoc, List.getElem_cons_drop, List.take_append_drop]; rfl
  rw [log] at trace
  exact untaken_after_heard trace (known_of_heard (heard_of_mem (TcpLayerReceiveGives.mem_entries.mpr
    ⟨_, List.mem_append_right _ (List.mem_of_getElem? ((List.getElem?_take_of_lt lt).trans first)), List.mem_singleton_self _⟩))
    initial process) process'

/-- The log of a connection shows the first SYN that it took from the event of that SYN on. -/
theorem syn_shown {zs : List (Inc Message)} {k : Nat} {c : Inc Message} {u w : List (Ev Message)} {rx : Rx} {m : RecvMore}
    (shape : ShapeOk (entries c.carried)) (quiet : ∀ rx m, .received rx m ∈ entries c.carried → rx.d.action ≠ .process)
    (own : c.own = u ++ .entry (.received rx m) :: w)
    (unheard : peerSyn (proj (entries u)) = none) (initial : rx.seg.isInitialSyn = true) (process : rx.d.action = .process) (n : Nat) :
    peerSyn (proj (TcpLayerReceiveGives.logTo zs k c n)) = if TcpLayerReceiveGives.startAt zs k + u.length < n then some rx else none := by
  have carried : peerSyn (proj (entries c.carried)) = none := List.find?_eq_none.mpr fun rx inside => by
    obtain ⟨e, there, is⟩ := List.mem_filterMap.mp inside
    obtain ⟨m, there⟩ := (entry_of_event shape there).2 rx (by cases e <;> cases is; rfl)
    simp [quiet rx m there]
  unfold TcpLayerReceiveGives.logTo
  split
  · rw [syn_append, carried, Option.none_or, own]
    split
    · next past =>
      obtain ⟨d, is⟩ := Nat.exists_eq_add_of_lt past
      rw [show n - TcpLayerReceiveGives.startAt zs k = u.length + (d + 1) by omega, List.take_length_add_append,
        List.take_succ_cons, syn_append, unheard,
        Option.none_or]
      exact List.find?_cons_of_pos (by simp_all [Segment.isInitialSyn, Segment.isSyn])
    · next early =>
      rw [List.take_append_of_le_length (by omega)]
      refine Option.not_isSome_iff_eq_none.mp fun some_ => ?_
      have := congrArg Option.isSome
        (syn_append (u.take (n - TcpLayerReceiveGives.startAt zs k)) (u.drop (n - TcpLayerReceiveGives.startAt zs k)))
      rw [List.take_append_drop, unheard, Option.isSome_or, some_] at this
      cases this
  · rw [ite_eq_right (by omega)]; rfl

/-- **A SYN of a connection that no active OPEN opened answers the one SYN that it took**, `rx`. -/
theorem syn_answers {net : Network} {c : Inc Message} {reopened handedOff cookie : Bool} {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig c.agreed (entries c.log) reopened staleOffer handedOff cookie)
    (quiet : ∀ rx m, .received rx m ∈ entries c.carried → rx.d.action ≠ .process)
    (passive : ∀ t here b route, .user t (.openActive here b route) ∉ entries c.log) (plain : c.own.any Ev.isRebuilt = false)
    {seg : Segment} (syn : seg ∈ ourSyns c.proto) :
    ∃ u rx m q tx more w, c.own = u ++ .entry (.received rx m) :: (q ++ .entry (.sent tx more) :: w) ∧ tx.seg = seg ∧
      peerSyn (proj (entries u)) = none ∧ rx.seg.isInitialSyn = true ∧ rx.d.action = .process ∧
      ∀ v ∈ q ++ .entry (.sent tx more) :: w, ∀ rx' m', v = .entry (.received rx' m') → rx'.d.action = .process →
        rx'.seg.isInitialSyn = false := by
  have both : entries c.log = entries c.carried ++ entries c.own := entries_append _ _
  have shape {e} (inside : e ∈ entries c.own) := trace.1 e (both ▸ List.mem_append_right _ inside)
  -- It answers a SYN, so it is an event of the connection's own.
  obtain ⟨among, syn⟩ := List.mem_filter.mp syn
  obtain ⟨tx, sent, rfl⟩ := List.mem_map.mp among
  obtain ⟨event, inside, is⟩ := List.mem_filterMap.mp sent
  obtain ⟨more, inside⟩ := (entry_of_event trace.1 inside).1 tx (by cases event <;> cases is; rfl)
  have answers {before after} (split : entries c.log = before ++ .sent tx more :: after) := taken_before (split ▸ trace)
    (fun t here b route active => passive t here b route (split ▸ List.mem_append_left _ active)) syn
  have own : .entry (.sent tx more) ∈ c.own := by
    refine event_of_entry plain ((List.mem_append.mp (both ▸ inside)).resolve_left fun carried => ?_) (.inl ⟨_, _, rfl⟩)
    obtain ⟨a, b, split⟩ := List.append_of_mem carried
    obtain ⟨rx, m, taken, -, process⟩ := answers (by rw [both, split, List.append_assoc]; rfl)
    exact quiet rx m (split ▸ List.mem_append_left _ taken) process
  obtain ⟨bs, w, own⟩ := List.append_of_mem own
  obtain ⟨rx₀, m₀, taken, initial₀, process₀⟩ := answers (before := entries c.carried ++ entries bs) (after := entries w) (by
    rw [both, own, entries_append, List.append_assoc]; rfl)
  have taken := (List.mem_append.mp taken).resolve_left fun carried => quiet _ _ carried process₀
  obtain ⟨rx, found⟩ := Option.isSome_iff_exists.mp (known_of_heard (heard_of_mem taken) initial₀ process₀)
  obtain ⟨u, m, q, rfl, unknown⟩ := first_event (fun e inside => shape (by rw [own, entries_append]; exact List.mem_append_left _ inside))
    (by rw [own, List.any_append, Bool.or_eq_false_iff] at plain; exact plain.1) found
  have is : rx.seg.isSyn = true ∧ rx.d.action = .process := by simpa using List.find?_some found
  rw [List.append_assoc, List.cons_append] at own
  have later : ∀ v ∈ q ++ .entry (.sent tx more) :: w, ∀ rx' m', v = .entry (.received rx' m') → rx'.d.action = .process →
      rx'.seg.isInitialSyn = false := by
    rintro _ inside rx' m' rfl process
    obtain ⟨a, b, split⟩ := List.append_of_mem inside
    have log : c.log = c.carried ++ (u ++ .entry (.received rx m) :: a) ++ .entry (.received rx' m') :: b := by
      unfold Conn.log; rw [own, split]; simp
    rw [show entries c.log = _ from congrArg entries log] at trace
    exact untaken_after_heard trace (List.find?_isSome.mpr ⟨rx,
      heard_append c.carried _ ▸ List.mem_append_right _ (heard_append u _ ▸ List.mem_append_right _ List.mem_cons_self), by simpa
        using is⟩) process
  refine ⟨u, rx, m, q, tx, more, w, own, rfl, unknown, ?_, is.2, later⟩
  -- The SYN that it took first is the one that has no ACK.
  rw [entries_append] at taken
  rcases List.mem_append.mp taken with no | taken
  · have known := known_of_heard (heard_of_mem no) initial₀ process₀
    rw [unknown] at known; cases known
  rcases List.mem_cons.mp taken with same | taken
  · cases same; exact initial₀
  · rw [own, List.any_append, Bool.or_eq_false_iff] at plain
    have there := event_of_entry (es := q) (by simp_all) taken (.inr ⟨_, _, rfl⟩)
    exact nomatch initial₀.symm.trans (later _ (List.mem_append_left _ there) rx₀ m₀ rfl process₀)

theorem untaken_after_syn (read : CodeRead cfgOf secret tolPpm tl ys s h) (passive : Undialled ys) {c : Inc Message}
    (last : ys.getLast? = some c) (plain : c.own.any Ev.isRebuilt = false) {seg : Segment} (syn : seg ∈ ourSyns c.proto) :
    ∃ p x r tx more, tl = p ++ x :: r ∧ x.ev = .entry (.sent tx more) ∧ tx.seg = seg ∧ x.pair = some c.pair ∧
      ∀ y ∈ r, ∀ rx, ¬ TakenSyn rx y := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  have atC : (front ++ [c])[front.length]? = some c := by simp
  have inside := List.mem_of_getElem? atC
  obtain ⟨_, _, _, trace⟩ := read.reads.2.2.2.2.2.2.2.2 c inside
  obtain ⟨u, rx, m, q, tx, more, w, own, rfl, -, -, -, later⟩ := syn_answers trace (fun rx m carried _ => by
    have none_ := List.filterMap_eq_nil_iff.mp (carried_quiet read.reads read.stays read.cleanListen atC) _ carried
    cases none_) (passive c inside) plain syn
  have events := read.reads.2.2.2.2.2.1
  rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton, own, ← List.cons_append, ← List.append_assoc,
    ← List.append_assoc] at events
  obtain ⟨p, r, rfl, before, rest⟩ := List.map_eq_append_iff.mp events
  obtain ⟨x, r, rfl, is, rfl⟩ := List.map_eq_cons_iff.mp rest
  refine ⟨p, x, r, tx, more, rfl, is, rfl, ?_, fun y here rx ⟨⟨m, came⟩, initial, process⟩ => ?_⟩
  · obtain ⟨_, there, tag⟩ := read.reads.2.2.2.2.2.2.2.1 p.length x (by simp)
    have count := congrArg List.length before
    rw [List.length_map, List.append_assoc, List.length_append] at count
    rw [count, TcpLayerTopJoin.incAt_split front [] c (by rw [own]; simp)] at there
    obtain rfl := Option.some.inj there
    exact tag.2.1 (by rw [is]; rfl)
  · exact Bool.false_ne_true
      ((later _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem here))) rx m came process).symm.trans
      initial)

end TcpTop
