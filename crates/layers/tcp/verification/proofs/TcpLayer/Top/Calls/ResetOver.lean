import RfcFormTcpHeldListen
import TcpLayer.Top.Calls.FirstCame
import TcpLayer.Top.Calls.ResetEnds
import TcpLayer.Top.Calls.SegmentOnRecord

/-! # The reset that answers the SYN of an active OPEN leaves its connection over

`reset_over`: a segment for the two sockets of an active OPEN, before which no SYN came, acknowledges its SYN and is a reset.
The record held the pair (`held_since_open`), so the segment is on it (`segment_on_record`), in SYN-SENT (`first_came`),
and the connection enters CLOSED (`reset_ends`). A record in CLOSED takes up no connection by itself, so the last one
is over. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.Lookup TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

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
    (noSyn_ : ∀ x ∈ subLog nm (log.take j), ∀ r m, x.ev = .entry (.received r m) → r.seg.isSyn = false)
    {src dst : Address} {s : SegmentIn} (came : .segment src dst s ∈ e.below)
    (pairIs : arrivedFor src dst s.bytes = ⟨⟨here, port⟩, remote⟩)
    {net : Network} (over : network (arrivedFor src dst s.bytes) = some net) {seg : Segment}
    (accept : Received net s.bytes (.accept seg)) (plain : optionArea s.bytes = [])
    (enters : Enters src s)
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
  obtain ⟨c, _, q, first, carried, -, -, proto, events, recv, waits, selected⟩ := first_came reads openFirst clean dialled
    notRebuilt place ev (early.symm ▸ noSyn_) (early.symm ▸ went) sent syn
  have member := List.mem_of_getElem? first
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c member
  have valid := trace.2.2.2.2.1
  rw [show proj (entries c.log) = _ from proto] at valid
  have ends := reset_ends events recv waits selected
    (header ▸ rst) (header ▸ ack) (header ▸ noSyn) (header ▸ acks) (no_timestamps recv.1 (by rw [octets] at plain; exact plain))
  have over_ : ended (protoOf ((subLog nm log).take (subLog nm (log.take j)).length) ++ [.received r]) = true := by
    simp [SendStream.PrivateHelpers.ended_snoc, ends]
  obtain rfl : q = [] := by
    by_contra more
    rw [← List.singleton_append, ← List.append_assoc] at valid
    exact Bool.false_ne_true ((Uniq.ended_prefix_false valid more).symm.trans over_)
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
