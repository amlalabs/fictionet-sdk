import RfcFormTcpCalls.ArrivalEvents
import RfcFormTcpHeldListen
import RfcFormTcpHeldRebuilt
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Top.Calls.ResetEnds
import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Join.RecordUnheard

/-! # The reset that answers the SYN of an active OPEN leaves its connection over

`reset_over`: the first segment that comes for the two sockets of an active OPEN acknowledges its SYN and is a reset.
The record held the pair (`held_since_open`), so the segment is on it (`segment_on_record`), in SYN-SENT (`first_log`),
and the connection enters CLOSED (`reset_ends`). A record in CLOSED takes up no connection by itself, so the last one
is over. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.Lookup TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- With its SYN sent and no segment of the peer in the log, a connection is in SYN-SENT. -/
theorem synSent_of_unheard {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (unheard : ∀ r, .received r ∉ p) {tx : Tx}
    (sent : .sent tx ∈ p) (syn : tx.seg.header.flags.syn = true) :
    phase a p = .synSent ∧ (sndState a p).iss = some tx.seg.header.seq := by
  have inside : tx ∈ txs p := List.mem_filterMap.mpr ⟨_, sent, rfl⟩
  have none_ : peerSyn p = none := by
    have : rxs p = [] := List.filterMap_eq_nil_iff.mpr fun e member => by
      cases e <;> first | rfl | exact (unheard _ member).elim
    unfold peerSyn; rw [this]; rfl
  have some_ : ourSyns p ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tx, inside, rfl⟩, syn⟩)
  exact ⟨by simp [phase, established, none_, some_], SendStream.syn_seq_iss p events tx inside syn⟩

theorem reset_over (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm)) {i : Nat}
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : log[i]? = some
      (.conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩))
    (notRebuilt : ∀ x ∈ subLog nm log, ∀ e, x.ev ≠ .rebuilt e)
    {z : Inc Message} (last : (cs nm).getLast? = some z)
    (loud : ¬ (NoSegments z.proto ∧ (entries z.log).any Entry.openCall = false))
    {j : Nat} (after : i < j) {e : HostEv Message} (at_ : log[j]? = some e)
    (unheard : ∀ x ∈ subLog nm (log.take j), ∀ r m, x.ev ≠ .entry (.received r m))
    {src dst : Address} {s : SegmentIn} (came : .segment src dst s ∈ e.below)
    (pairIs : arrivedFor src dst s.bytes = ⟨⟨here, port⟩, remote⟩)
    {net : Network} (over : network (arrivedFor src dst s.bytes) = some net) {seg : Segment}
    (accept : Received net s.bytes (.accept seg)) (plain : optionArea s.bytes = [])
    (enters : ∀ a : Arrival, a.segment.header = parseHeader s.bytes →
      a.broadcastDestination = s.facts.broadcastDestination → a.sourceValid = s.facts.sourceValid →
      discardsIngress a = false)
    {y : Tagged Message} {tx : Tx} {more : SendMore} (went : y ∈ subLog nm (log.take j))
    (sent : y.ev = .entry (.sent tx more)) (syn : tx.seg.header.flags.syn = true)
    (rst : (parseHeader s.bytes).flags.rst = true) (ack : (parseHeader s.bytes).flags.ack = true)
    (noSyn : (parseHeader s.bytes).flags.syn = false) (acks : (parseHeader s.bytes).ack = tx.seg.header.seq + 1) :
    ended z.proto = true := by
  by_contra going
  obtain ⟨named, holds⟩ :=
    held_since_open reads openFirst clean opened last (Bool.eq_false_iff.mpr going) loud after
  obtain ⟨x, r, m, rfl, -, ev, octets, header⟩ := segment_on_record reads at_ came named
    (by rw [pairIs, holds]; exact List.mem_singleton_self _) over accept plain enters
  have dialled := TcpLayerCookie.mem_subLog_of_conn_mem' (List.mem_of_getElem? opened)
  have record := reads.1 nm (mem_names_of_conn_mem (List.mem_of_getElem? opened))
  have place := TcpLayerTopRecoverable.subLog_getElem_of_conn at_
  have early : (subLog nm log).take (subLog nm (log.take j)).length = subLog nm (log.take j) := by
    have split := TcpLayerTopRecoverable.subLog_append nm (log.take j) (log.drop j)
    rw [List.take_append_drop] at split
    rw [split, List.take_left]
  obtain ⟨c, first, carried, inside, own⟩ := first_log reads openFirst clean dialled last loud
    (List.getElem?_eq_some_iff.mp place).1 (early.symm ▸ unheard)
  generalize (subLog nm (log.take j)).length = n at place early inside
  obtain ⟨_, whole⟩ := own
  have next : c.own[n]? = some (.entry (.received r m)) := by
    rw [← List.getElem?_append_left inside, whole, List.getElem?_map, place, ← ev]; rfl
  have member := List.mem_of_getElem? first
  have mine : c.log = c.own := by rw [Conn.log, carried, List.nil_append]
  have before : c.own.take n = ((subLog nm log).take n).map Tagged.ev := by
    rw [List.map_take, ← whole, List.take_append_of_le_length inside.le]
  have proto : c.proto = proj (entries (c.own.take n)) ++ .received r :: proj (entries (c.own.drop (n + 1))) := by
    rw [Conn.proto, mine]
    conv_lhs => rw [← List.take_append_drop n c.own, List.drop_eq_getElem?_toList_append, next]
    rw [TcpLayerTopJoin.entries_append, proj, List.filterMap_append]; rfl
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c member
  have valid := trace.2.2.2.2.1
  have events := valid.2.2.2.2.2.2.2.2.2.2
  rw [show proj (entries c.log) = _ from proto] at valid events
  have none_ : ∀ r', .received r' ∉ proj (entries (c.own.take n)) := fun r' came => by
    obtain ⟨en, inEntries, is⟩ := List.mem_filterMap.mp came
    cases en with
    | received _ m' =>
      have logged := entry_mem (by simp) (fun rebuilt => by
        obtain ⟨w, inRecord, is⟩ := List.mem_map.mp (before ▸ rebuilt)
        exact notRebuilt w (List.mem_of_mem_take inRecord) _ is) inEntries
      obtain ⟨w, inRecord, is⟩ := List.mem_map.mp (before ▸ logged)
      exact unheard w (early ▸ inRecord) _ m' is
    | wire w =>
      cases is
      refine trace.1 (.wire (.received r')) ?_
      rw [mine, ← List.take_append_drop n c.own, TcpLayerTopJoin.entries_append]
      exact List.mem_append_left _ inEntries
    | user _ call => cases call <;> cases is
    | _ => cases is
  have went : .sent tx ∈ proj (entries (c.own.take n)) := List.mem_filterMap.mpr
    ⟨.sent tx more, mem_entries (.inl rfl) (before ▸ List.mem_map.mpr ⟨y, early.symm ▸ went, sent⟩), rfl⟩
  obtain ⟨waits, selected⟩ := synSent_of_unheard
    (fun _ pe => events _ (SendStream.withPrefix_append_mem pe)) none_ went syn
  have recv := (events _ (mem_withPrefix_split _ _ _)).recv_ok
  have ends := reset_ends (fun _ pe => events _ (SendStream.withPrefix_append_mem pe)) recv waits selected
    (header ▸ rst) (header ▸ ack) (header ▸ noSyn) (header ▸ acks) (by
      have options := recv.1.2.2.2.2.2.2.2
      rw [show optionArea r.bytes = [] from by rw [octets] at plain; exact plain] at options
      unfold Segment.tsValues
      generalize r.seg.options = given at options
      cases options; rfl)
  have over_ : ended (proj (entries (c.own.take n)) ++ [.received r]) = true := by
    simp [SendStream.PrivateHelpers.ended_snoc, ends]
  have nothing : proj (entries (c.own.drop (n + 1))) = [] := by
    by_contra more
    rw [← List.singleton_append, ← List.append_assoc] at valid
    exact Bool.false_ne_true ((Uniq.ended_prefix_false valid more).symm.trans over_)
  rw [nothing] at proto
  cases second : (cs nm)[1]? with
  | none =>
    have : (cs nm).getLast? = some c := by
      rw [List.getLast?_eq_getElem?, ← first]; congr 1
      have := List.getElem?_eq_none_iff.mp second
      omega
    cases last.symm.trans this
    exact going (proto ▸ over_)
  | some d =>
    obtain ⟨_, _, y', m', -, -, again, -⟩ := reopened_of_going reads openFirst clean dialled last loud first second
    obtain ⟨before_, ⟨-, start, carries⟩, -⟩ := follows_at none _ 0 _ _ record.2.1 first second
    have fresh : nextStart c.toConn before_ = .fresh := by
      unfold nextStart
      rw [show c.toConn.proto = _ from proto]
      simp [ends]
    have start : d.toConn.start = .fresh := by simpa [fresh] using start
    rw [start] at carries
    have : d.carried = [] := carries
    simp [again, reopenCarried] at this

#print axioms reset_over

end TcpTop
