import TcpLayer.Top.Join.RecordPair
import TcpLayer.Top.Join.RecordSyn
import TcpLayer.Top.Join.SynQueued
import TcpProtoSpec.ResetProgress

/-! # A SYN between two sockets is on the record that holds their pair

`syn_on_record`: from the OPEN of `nm` on, while `nm` holds the pair of the OPEN, each SYN that goes down between its
two sockets is a segment of `nm`. Another record that sends one would hold the pair too (`holds_of_syn`), the host
answers with a cookie only for a pair that no record holds, and its other replies are resets (RFC 9293 3.10.7.1,
3.10.7.2). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- A segment on a record goes between the sockets of the record, and keeps the rules of what is sent. -/
theorem sent_ok_between {cfg : EndpointConfig} {log : List (HostEv Message)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {x : Tagged Message} (entry : .conn nm x ∈ log) {tx : Tx}
    {more : SendMore} (sent : x.ev = .entry (.sent tx more)) :
    ∃ pair net a before, x.pair = some pair ∧ network pair = some net ∧ SendOk net ((cfgOf secret).of nm) a before tx ∧
      tx.seg.header.srcPort = pair.localSocket.port ∧ tx.seg.header.dstPort = pair.remoteSocket.port := by
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (TcpLayerCookie.mem_subLog_of_conn_mem' entry)
  have record := reads.1 nm (mem_names_of_conn_mem entry)
  obtain ⟨c, inc, -, ends, fits, -⟩ := record.tagAt at_
  obtain ⟨net, is, -, trace⟩ := record.2.2.2.2.2.2.2.2 c (incAt_mem _ _ _ inc)
  have own : x.ev ∈ c.own := own_of_incAt (by rw [← record.ownEvents, List.getElem?_map, at_]; rfl) inc
  have logged : Event.sent tx ∈ c.proto :=
    List.mem_filterMap.mpr ⟨.sent tx more, mem_entries (.inl sent) (List.mem_append_right _ own), rfl⟩
  obtain ⟨before, inside⟩ := ResetProgress.withPrefixAux_mem [] _ _ logged
  rw [sent] at ends fits
  obtain ⟨source, destination, -⟩ := fits _ _ _ rfl
  exact ⟨c.pair, net, c.agreed, before, ends rfl, is, (trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 _ inside).sent_ok,
    source, destination⟩

/-- Its octets are the segment. -/
theorem sent_between {cfg : EndpointConfig} {log : List (HostEv Message)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {x : Tagged Message} (entry : .conn nm x ∈ log) {tx : Tx}
    {more : SendMore} (sent : x.ev = .entry (.sent tx more)) :
    ∃ pair net, x.pair = some pair ∧ Encodes net tx.seg tx.bytes ∧
      tx.seg.header.srcPort = pair.localSocket.port ∧ tx.seg.header.dstPort = pair.remoteSocket.port :=
  let ⟨pair, net, _, _, ends, _, ok, ports⟩ := sent_ok_between reads entry sent
  ⟨pair, net, ends, ok.1, ports⟩

/-- An event of a record that hands a segment down sent it. -/
private theorem sent_of_down {x : Tagged Message} {sent : Address × Address × Bytes} (down : sent ∈ segmentsOf x.down) :
    ∃ pair tx more, x.pair = some pair ∧ x.ev = .entry (.sent tx more) ∧
      sent = (pair.localSocket.address, pair.remoteSocket.address, tx.bytes) := by
  obtain ⟨pair, opens, ev⟩ := x
  unfold Tagged.down Ev.down segmentsOf at down
  grind

/-- A reply of the host that is a SYN between two sockets answers a segment of their pair. -/
theorem reply_pair {a : Arriving} {reply : Segment} {bytes : Bytes} {pair : Lookup.Pair Address}
    (ok : ReplyOk a (some (reply, bytes))) (syn : SynBetween pair (a.destination, a.source, bytes)) :
    reply.header.flags.syn = true ∧ (reply.header.srcPort = a.seg.header.dstPort →
      reply.header.dstPort = a.seg.header.srcPort → a.pair = pair) := by
  obtain ⟨_, -, encodes⟩ := ok
  obtain ⟨source, destination, sourcePort, destinationPort, syn⟩ := syn
  simp only [header_of_encodes encodes] at *
  exact ⟨syn, fun here there => by
    simp only [Arriving.pair, ← here, ← there, source, destination, sourcePort, destinationPort]⟩

/-- **A SYN that goes down in a part of the log, and none waited before it**, is a segment of a connection in that part, or a
SYN,ACK with a cookie. -/
theorem syn_sent_or_cookie {past later : List (CallsEv Message)}
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig (toHostLog (past ++ later)) cs cookies)
    {pair : Lookup.Pair Address} {owed last : OwedState} (before : owedState past = some owed)
    (after : owedState (past ++ later) = some last)
    (quiet : ∀ sent ∈ (allOwed owed).map queuedSegment, ¬ SynBetween pair sent)
    {e : CallsEv Message} (inside : e ∈ later) (whole : ¬ IsRefused e) {sent : Address × Address × Bytes}
    (down : sent ∈ segmentsOf e.down) (syn : SynBetween pair sent) :
    ∃ k : Nat, (∃ who x tx more, (toHostLog later)[k]? = some (.conn who x) ∧ x.pair = some pair ∧ x.ev = .entry (.sent tx more) ∧
        tx.seg.header = parseHeader sent.2.2) ∨
      ∃ t a diffserv reply, (toHostLog later)[k]? = some (.cookie t a diffserv reply) ∧ a.pair = pair := by
  obtain ⟨_, run⟩ : ∃ last, owedFrom owed later = some last := by
    unfold owedState at before after
    rw [owedFrom_append, before] at after
    exact ⟨last, after⟩
  obtain ⟨d, crossed, is⟩ := List.mem_filterMap.mp
    ((sent_or_queued whole down run inside).resolve_right fun waited => quiet sent waited syn)
  obtain ⟨ev, member, gives⟩ := List.mem_flatMap.mp crossed
  have down : sent ∈ segmentsOf ev.down := List.mem_filterMap.mpr ⟨d, gives, is⟩
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  have at_ : (toHostLog (past ++ later))[(toHostLog past).length + k]? = some ev := by
    rw [toHostLog_append, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, place]
  have rule := reads.2.1 _ _ at_
  refine ⟨k, ?_⟩
  cases ev with
  | conn who x =>
    obtain ⟨pair', tx, more, ends, ev, rfl⟩ := sent_of_down down
    obtain ⟨_, _, ends', encodes, here, there⟩ := sent_between reads (List.mem_of_getElem? at_) ev
    obtain rfl := Option.some.inj (ends.symm.trans ends')
    have header := header_of_encodes encodes
    obtain ⟨source, destination, sourcePort, destinationPort, -⟩ := syn
    simp only [header, here, there] at sourcePort destinationPort
    obtain rfl : pair' = pair := by
      obtain ⟨⟨_, _⟩, _, _⟩ := pair'
      obtain ⟨⟨_, _⟩, _, _⟩ := pair
      simp_all
    exact .inl ⟨who, x, tx, more, place, ends, ev, header.symm⟩
  | closed _ a reply =>
    obtain ⟨-, -, ok, -, -, answer⟩ := rule
    cases reply with
    | none => cases gives
    | some reply =>
      cases List.mem_singleton.mp down
      unfold ClosedOk at answer
      split at answer
      · cases answer
      · obtain ⟨_, same, form⟩ := answer
        cases same
        cases form.2.2.2.2.1.symm.trans (reply_pair ok syn).1
  | listen _ _ a reply =>
    obtain ⟨-, -, ok, _, -, -, answer⟩ := rule
    cases reply with
    | none => cases gives
    | some reply =>
      cases List.mem_singleton.mp down
      obtain ⟨-, -, -, -, form⟩ := answer
      cases form.2.2.2.2.1.symm.trans (reply_pair ok syn).1
  | cookie _ a _ reply =>
    obtain ⟨-, -, ok, -, -, -, -, _, _, -, -, form, -⟩ := rule
    cases List.mem_singleton.mp down
    exact .inr ⟨_, a, _, reply, place, (reply_pair ok syn).2 form.ports.1 form.ports.2⟩
  | _ => cases gives

/-- **A SYN that goes down between the sockets of an OPEN is on the record of the OPEN**, while the record holds the
pair. -/
theorem syn_on_record {past later : List (CallsEv Message)}
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig (toHostLog (past ++ later)) cs cookies)
    {pair : Lookup.Pair Address} {owed last : OwedState} (before : owedState past = some owed)
    (after : owedState (past ++ later) = some last)
    (quiet : ∀ sent ∈ (allOwed owed).map queuedSegment, ¬ SynBetween pair sent)
    (holds : ∀ j, (toHostLog past).length ≤ j → nm ∈ names ((toHostLog (past ++ later)).take j) ∧
      pair ∈ (recordAt cs ((toHostLog (past ++ later)).take j) nm).tcbs)
    {e : CallsEv Message} (inside : e ∈ later) (whole : ¬ IsRefused e) {sent : Address × Address × Bytes}
    (down : sent ∈ segmentsOf e.down) (syn : SynBetween pair sent) :
    ∃ x tx more, .conn nm x ∈ toHostLog (past ++ later) ∧ x.ev = .entry (.sent tx more) ∧
      tx.seg.header = parseHeader sent.2.2 := by
  obtain ⟨k, came⟩ := syn_sent_or_cookie reads before after quiet inside whole down syn
  have at_ {ev : HostEv Message} (place : (toHostLog later)[k]? = some ev) :
      (toHostLog (past ++ later))[(toHostLog past).length + k]? = some ev := by
    rw [toHostLog_append, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, place]
  obtain ⟨named, held_⟩ := holds _ (Nat.le_add_right _ k)
  rcases came with ⟨who, x, tx, more, place, ends, ev, header⟩ | ⟨_, a, _, _, place, rfl⟩
  · by_cases own : who = nm
    · exact ⟨x, tx, more, own ▸ List.mem_of_getElem? (at_ place), ev, header⟩
    · rcases holds_of_syn reads (at_ place) ev (header ▸ syn.syn : tx.seg.header.flags.syn = true) ends with there | there
      · exact (reads.2.2.2.1 _ _ _ _ own there held_).elim
      · exact (reads.2.2.2.1 _ _ _ _ own there (holds _ (Nat.le_add_right _ (k + 1))).2).elim
  · obtain ⟨-, -, -, -, free, -⟩ := reads.2.1 _ _ (at_ place)
    exact (free (List.mem_flatMap.mpr ⟨nm, named, held_⟩)).elim

#print axioms syn_sent_or_cookie
#print axioms syn_on_record

end TcpLayerTopJoin
