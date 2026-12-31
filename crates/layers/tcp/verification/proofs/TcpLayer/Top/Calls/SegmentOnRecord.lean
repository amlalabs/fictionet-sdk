import TcpLayer.Lemmas.Cookie.OwnRebuilt
import TcpLayer.Top.Join.RecordPair
import TcpProtoSpec.ResetProgress

/-! # A segment that arrives for a connection is on the record of the connection

"A segment that arrives for a pair of sockets goes to the TCB of the pair" (RFC 9293 3.10.7, `Lookup.Dispatch`), and two
records never hold one pair (`HostRules`). So a sound segment whose pair the record `nm` holds is a received segment of
`nm` (`segment_on_record`), whichever event of the log took it. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}

/-- Octets that are a segment without options have no error. -/
theorem no_error {net : Network} {bs : Bytes} {seg : Segment} (accept : Received net bs (.accept seg))
    (plain : optionArea bs = []) (e : DecodeError) : ¬ HasError net bs e := by
  obtain ⟨least, most, five, fits, sum, -⟩ := accept
  have options : parseOptions (optionArea bs) = .ok [] := by rw [plain, parseOptions]
  intro has
  cases e <;> simp only [HasError] at has <;> first | omega | simp_all

/-- Octets that are a segment without options bring no timestamps. -/
theorem no_timestamps {net : Network} {bs : Bytes} {seg : Segment} (accept : Received net bs (.accept seg))
    (plain : optionArea bs = []) : seg.tsValues = [] := by
  have options := accept.2.2.2.2.2.2.2
  rw [plain] at options
  unfold Segment.tsValues
  generalize seg.options = given at options
  cases options; rfl

/-- What the pair of octets that arrived between two addresses is. -/
def arrivedFor (src dst : Address) (bs : Bytes) : Lookup.Pair Address :=
  ⟨⟨dst, (parseHeader bs).dstPort⟩, ⟨src, (parseHeader bs).srcPort⟩⟩

/-- No arrival of the segment from `src` is dropped before its connection is looked for. -/
def Enters (src : Address) (s : SegmentIn) : Prop :=
  ∀ a : Arrival, a.segment.header = parseHeader s.bytes → a.broadcastDestination = s.facts.broadcastDestination →
    a.sourceValid = s.facts.sourceValid →
    (a.sourceUnspecified = s.facts.sourceUnspecified ∨ a.sourceUnspecified = unspecifiedSource src) →
    discardsIngress a = false

/-- An entry of a connection in TCP's log is on the record of the connection. -/
theorem mem_subLog_of_entry {nm : Nat} {x : Tagged Message} {log : List (HostEv Message)} (entry : .conn nm x ∈ log) :
    x ∈ subLog nm log := TcpLayerCookie.mem_subLog_of_conn_mem' entry

/-- An event of a record that took a segment from IP received it, dropped it or reset the connection for it. -/
theorem took_segment {nm : Nat} {x : Tagged Message} {src dst : Address} {s : SegmentIn}
    (came : .segment src dst s ∈ x.below nm) :
    ∃ p, x.pair = some p ∧ src = p.remoteSocket.address ∧ dst = p.localSocket.address ∧
      ((∃ r m, x.ev = .entry (.received r m) ∧ s = Rx.input r m) ∨
        ∃ t e, x.ev = .dropped t s e ∨ x.ev = .reset t s e) := by
  obtain ⟨b, inside, is⟩ := List.mem_flatMap.mp came
  obtain ⟨pair, opens, ev⟩ := x
  cases b with
  | segment s' =>
    cases pair with
    | none => cases is
    | some p =>
      cases List.mem_singleton.mp is
      refine ⟨p, rfl, rfl, rfl, ?_⟩
      cases ev with
      | entry e =>
        cases e with
        | received r m =>
          cases List.mem_singleton.mp inside
          exact .inl ⟨r, m, rfl, rfl⟩
        | wire w => cases w <;> simp [Ev.below] at inside
        | _ => simp [Ev.below] at inside
      | dropped t _ e =>
        cases List.mem_singleton.mp inside
        exact .inr ⟨t, e, .inl rfl⟩
      | reset t _ e =>
        cases List.mem_singleton.mp inside
        exact .inr ⟨t, e, .inr rfl⟩
      | rebuilt => cases inside
  | _ => cases List.mem_singleton.mp is

/-- A record received each sound segment without options that it took: such a segment has no error to drop it for. -/
theorem received_of_sound (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} {x : Tagged Message}
    (there : .conn nm x ∈ log) {src dst : Address} {s : SegmentIn} (came : .segment src dst s ∈ x.below nm)
    {net : Network} (over : network (arrivedFor src dst s.bytes) = some net) {seg : Segment}
    (accept : Received net s.bytes (.accept seg)) (plain : optionArea s.bytes = []) :
    ∃ r m, x.ev = .entry (.received r m) ∧ s = Rx.input r m := by
  obtain ⟨p, isPair, rfl, rfl, took | ⟨t, e, ev⟩⟩ := took_segment came
  · exact took
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp (mem_subLog_of_entry there)
  have record := reads.1 nm (mem_names_of_conn_mem there)
  obtain ⟨c, inc, own_, -, ends, -⟩ := record.tagAt place
  have inside : x.ev ∈ c.own := own_of_incAt (by rw [← record.ownEvents, List.getElem?_map, place]; rfl) inc
  obtain ⟨_, over', sound, -⟩ := record.2.2.2.2.2.2.2.2 c (incAt_mem _ _ _ inc)
  obtain rfl := own_ p isPair
  have sound := sound _ inside
  have is : c.pair = arrivedFor c.pair.remoteSocket.address c.pair.localSocket.address s.bytes := by
    obtain ⟨here, there, -⟩ := ends _ _ _ (by rcases ev with ev | ev <;> exact congrArg Ev.ends ev)
    unfold arrivedFor; rw [here, there]
  cases over.symm.trans ((congrArg network is).symm.trans over')
  rcases ev with ev | ev <;> rw [ev] at sound
  · exact (no_error accept plain e sound).elim
  · exact (no_error accept plain e sound.2).elim

theorem segment_on_record (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {i nm : Nat} {e : HostEv Message}
    (at_ : log[i]? = some e) {src dst : Address} {s : SegmentIn} (came : .segment src dst s ∈ e.below)
    (named : nm ∈ names (log.take i)) (holds : arrivedFor src dst s.bytes ∈ (recordAt cs (log.take i) nm).tcbs)
    {net : Network} (over : network (arrivedFor src dst s.bytes) = some net) {seg : Segment}
    (accept : Received net s.bytes (.accept seg)) (plain : optionArea s.bytes = [])
    (enters : Enters src s) :
    ∃ x r m, e = .conn nm x ∧ x.pair = some (arrivedFor src dst s.bytes) ∧ x.ev = .entry (.received r m) ∧
      s = Rx.input r m ∧ r.seg.header = parseHeader s.bytes := by
  have held_ : arrivedFor src dst s.bytes ∈ (held cs (log.take i)).tcbs := List.mem_flatMap.mpr ⟨nm, named, holds⟩
  have rule := reads.2.1 i e at_
  -- An event of the host itself took a segment for no pair that is held.
  have own {a : Arriving} (is : a.source = src ∧ a.destination = dst ∧ a.s = s) (accepted : a.Accepted) :
      a.pair = arrivedFor src dst s.bytes ∧ discardsIngress a.arrival = false := by
    obtain ⟨rfl, rfl, rfl⟩ := is
    obtain ⟨_, _, _, _, _, _, _, header, -⟩ := accepted
    exact ⟨by unfold Arriving.pair arrivedFor; rw [header], enters _ header rfl rfl (.inr rfl)⟩
  cases e with
  | conn nm' x =>
    obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp (TcpLayerCookie.mem_subLog_of_conn_mem' (List.mem_of_getElem? at_))
    have record := reads.1 nm' (mem_names_of_conn_mem (List.mem_of_getElem? at_))
    obtain ⟨c, inc, own_, -, ends, -⟩ := record.tagAt place
    have inside : x.ev ∈ c.own := own_of_incAt (by rw [← record.ownEvents, List.getElem?_map, place]; rfl) inc
    obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c (incAt_mem _ _ _ inc)
    obtain ⟨r, m, ev, rfl⟩ := received_of_sound reads (List.mem_of_getElem? at_) came over accept plain
    obtain ⟨p, isPair, rfl, rfl, -⟩ := took_segment came
    obtain rfl := own_ p isPair
    have logged : Event.received r ∈ c.proto := List.mem_filterMap.mpr
      ⟨.received r m, mem_entries (.inl ev) (List.mem_append_right _ inside), rfl⟩
    obtain ⟨_, before⟩ := ResetProgress.withPrefixAux_mem [] _ _ logged
    have header : r.seg.header = parseHeader r.bytes :=
      (trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 _ before).recv_ok.1.2.2.2.2.2.1
    obtain ⟨here, there, -⟩ := ends _ _ _ (by rw [ev]; rfl)
    have is : c.pair = arrivedFor c.pair.remoteSocket.address c.pair.localSocket.address r.bytes := by
      unfold arrivedFor; rw [← header, here, there]
    have pair : pairOf c.pair r = arrivedFor c.pair.remoteSocket.address c.pair.localSocket.address r.bytes := by
      unfold pairOf arrivedFor; rw [header]
    unfold EvOk at rule
    simp only [ev, isPair] at rule
    obtain ⟨w, went, there, -⟩ := rule
    rw [pair] at went
    obtain rfl := (dispatch_cases _ _ _ w went (enters _ header rfl rfl (.inl rfl))).1 held_
    have own : nm' = nm := by
      by_contra other
      exact reads.2.2.2.1 i nm' nm _ other (by rw [there]; exact List.mem_singleton_self _) holds
    subst own
    exact ⟨x, r, m, rfl, isPair.trans (congrArg some is), ev, rfl, header⟩
  | closed _ a _ =>
    cases List.mem_singleton.mp came
    obtain ⟨-, accepted, -, went⟩ := rule
    exact (went.1 ((own ⟨rfl, rfl, rfl⟩ accepted).1 ▸ held_)).elim
  | listen _ _ a _ =>
    cases List.mem_singleton.mp came
    obtain ⟨-, accepted, -, _, went, -⟩ := rule
    exact (went.2.1 ((own ⟨rfl, rfl, rfl⟩ accepted).1 ▸ held_)).elim
  | ignored _ a =>
    cases List.mem_singleton.mp came
    obtain ⟨-, accepted, went⟩ := rule
    cases went.symm.trans (own ⟨rfl, rfl, rfl⟩ accepted).2
  | discarded _ _ _ _ e =>
    cases List.mem_singleton.mp came
    obtain ⟨-, _, over', drop⟩ := rule
    cases over.symm.trans over'
    exact (no_error accept plain e drop).elim
  | refused => cases came
  | cookie _ a _ _ =>
    cases List.mem_singleton.mp came
    obtain ⟨-, accepted, -, -, free, -⟩ := rule
    exact (free ((own ⟨rfl, rfl, rfl⟩ accepted).1 ▸ held_)).elim
  | cookieHeld _ a =>
    cases List.mem_singleton.mp came
    obtain ⟨-, accepted, -, free, -⟩ := rule
    exact (free ((own ⟨rfl, rfl, rfl⟩ accepted).1 ▸ held_)).elim
  | dropped _ a why =>
    cases List.mem_singleton.mp came
    cases why
    obtain ⟨-, accepted, -, -, -, -, -, ⟨_, went⟩ | ⟨-, -, free, -⟩⟩ := rule
    · exact (went.2.1 ((own ⟨rfl, rfl, rfl⟩ accepted).1 ▸ held_)).elim
    · exact (free ((own ⟨rfl, rfl, rfl⟩ accepted).1 ▸ held_)).elim

#print axioms segment_on_record

end TcpTop
