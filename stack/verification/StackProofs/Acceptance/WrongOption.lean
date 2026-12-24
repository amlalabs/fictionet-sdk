import RfcFormTcpUniqStartPrefix
import StackProofs.Acceptance.WholeStack
import TcpProtoSpec.Satisfiable

/-! # A host that sends more than the option value it says it takes (#1478)

A SYN may have an option twice, and `Offsets.option` says which value the host takes. A host that sends more than that value
allows has no reading with it, so `ConnectionNow` is false of the connection and no duty binds it. `RecordsHold.read` refuses
such a host. In the record `tookSecond` the peer's SYN,ACK has the MSS 64 and then 1460, and the host that says it takes the
first sends 100 octets in a segment. That the rules of TCP allow this record with 1460 is not proved here. -/

set_option autoImplicit false

namespace StackAccept

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls Machines.Calls
open fictionet_interface_streams.tcp (TcpName)
open fictionet_interface_datagrams (IcmpMessage)

variable {o : Offsets} {s : Settings} {r : Records} {nm : TcpName}

/-- What the record has of the connection `nm`. -/
def eventsOf (r : Records) (nm : TcpName) : List (TcpProtoSpec.Ev IcmpMessage) :=
  (subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project r.tcpLog))).map Tagged.ev

/-- The connection has not ended, and the host sent, after the peer's SYN, more data in a segment than the value of
`o.option` allows (RFC 9293 3.7.1, MUST-16). -/
def SentMore (o : Offsets) (r : Records) (nm : TcpName) : Prop :=
  let log := proj (entries (eventsOf r nm))
  ended log = false ∧ ∃ syn rest before sent, peerSyns log = syn :: rest ∧ syn.mssValues ≠ [] ∧
    (before, .sent sent) ∈ withPrefix log ∧ (peerSyn before).isSome = true ∧
    flooredMss (o.option syn.mssValues) + 20 - 4 * sent.seg.header.dataOffset < sent.seg.data.length

/-- A log that ended has ended whatever comes after. -/
theorem ended_more {l : List Event} (over : ended l = true) (more : List Event) : ended (l ++ more) = true := by
  induction more using List.reverseRecOn with
  | nil => simpa using over
  | append_singleton more e before => rw [← List.append_assoc, ResetProgress.ended_append, before, Bool.true_or]

theorem not_now_of_sent_more {P} (more : SentMore o r nm) : ¬ ConnectionNow o s r nm P := by
  rintro ⟨cs, c, log, named, reads, now, took, -⟩
  obtain ⟨open_, syn, rest, before, sent, syns, some_, mem, came, long⟩ := more
  obtain ⟨⟨first, others, is, -, fresh⟩, linked, -, -, -, whole, -, -, ok⟩ := reads.1 _ named
  change eventsOf r nm = _ at whole
  have length : (subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project r.tcpLog))).length = (eventsOf r nm).length := by
    simp [eventsOf]
  rw [is] at linked whole now ok
  rw [length, whole] at now
  rw [whole] at open_ syns mem
  have own : first.proto = proj (entries first.own) := by simp [Conn.proto, Conn.log, fresh]
  cases others with
  | cons next others =>
    have over := ended_more (own ▸ linked.1.1) (proj (entries ((next :: others).map (·.own)).flatten))
    rw [← Uniq.proj_append, ← Uniq.entries_append] at over
    exact Bool.noConfusion (open_.symm.trans over)
  | nil =>
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at open_ syns mem now
    simp only [current, fresh, List.nil_append, List.take_length, Option.some.injEq, Prod.mk.injEq] at now
    obtain ⟨rfl, rfl⟩ := now
    obtain ⟨net, -, -, trace⟩ := ok first (List.mem_singleton_self _)
    have fits := (trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 _ (own ▸ mem)).sent_ok.2.2.2.2.2
    rw [SegmentSizeOk, effSndMss, sendMssNow, ite_eq_left came, (took syn rest syns).1 some_] at fits
    omega

theorem sent_more_refuted (named : tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog)))
    (more : SentMore o r nm) : ¬ RecordsHold o s r :=
  fun hold => not_now_of_sent_more more (hold.read nm named)

/-! ## Such a record -/

namespace TookSecond

open Satisfiable

def here : AddressesRoutes.Address := .v4 0x0a000001#32
def there : AddressesRoutes.Address := .v4 0x0a000002#32

def more : SendMore := { diffserv := 0, ttl := 64, sourceRoute := none, localAddress := here }

/-- "MSS 64" and "MSS 1460" in one SYN,ACK. -/
def synAck : Rx :=
  let base := rx 10 (wire rp lp 5000 1001 18 65535 ([2, 4, 0, 64] ++ mss1460) []) [.mss 64, .mss 1460] 5001
  { base with d := { base.d with activeOpen := true } }

def data : Tx := tx 11 (wire lp rp 1001 5001 24 65535 [] (List.replicate 100 65)) []

def events : List (Entry IcmpMessage) :=
  [.user 1 (.openActive (some here) false none), .sent openSyn more, .received synAck ⟨here, []⟩, .sent data more]

def record : Records :=
  { tcpLog := events.map fun e => .base (.host (.conn 0 ⟨some ⟨⟨here, lp⟩, ⟨there, rp⟩⟩, none, .entry e⟩)) }

end TookSecond

theorem took_second_sent_more (first : ∀ v vs, o.option (v :: vs) = v) :
    SentMore o TookSecond.record ⟨0#usize, 0#u64⟩ := by
  refine ⟨by decide +kernel, TookSecond.synAck.seg, [], [.sent Satisfiable.openSyn, .received TookSecond.synAck], TookSecond.data,
    by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · rw [show TookSecond.synAck.seg.mssValues = [64, 1460] from rfl, first]
    decide +kernel

/-- A host that says it takes the first value and took the second is refused. -/
theorem took_second_refuted (first : ∀ v vs, o.option (v :: vs) = v) : ¬ RecordsHold o s TookSecond.record :=
  sent_more_refuted (nm := ⟨0#usize, 0#u64⟩) (by decide +kernel) (took_second_sent_more first)

end StackAccept

#print axioms StackAccept.sent_more_refuted
#print axioms StackAccept.took_second_refuted
