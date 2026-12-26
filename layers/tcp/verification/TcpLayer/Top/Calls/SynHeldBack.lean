import RfcFormTcpTimerFront
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.TimedOut
import TcpLayer.Top.Calls.DialNow
import TcpProtoSpec.Handshake.Part1

/-! # What TCP says of a SYN that did not go, while its connection goes on

Such a SYN is no reset that TCP owes (`no_owed_reset`), and its connection has no end on the record of its OPEN, so no
ABORT either (`dial_ended`). IP refused it, not for want of a route or of the source address, and it has 40 octets at
most (`TcpRel.lost_syn`). -/

open Aeneas.Std (U8 U32)
open fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopTimersRowUnsentCond

set_option autoImplicit false

namespace TcpTop

/-- What an event of the log puts on the host's record is there. -/
theorem toHostLog_mem {Message : Type} {log : List (CallsEv Message)} {e : CallsEv Message} {x : HostEv Message}
    (there : e ∈ log) (gives : x ∈ toHostLog [e]) : x ∈ toHostLog log := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem there
  rw [← List.singleton_append, toHostLog_append, toHostLog_append]
  exact List.mem_append_right _ (List.mem_append_left _ gives)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- **A connection with its end on the record of its OPEN is over.** Only a SYN that reopens it leads on from one of its
logs to the next, and nothing follows an end. -/
theorem dial_ended (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈
      toHostLog (project l))
    {cs : Nat → List (Inc Msg)} {c : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    (last : (cs nm).getLast? = some c) {tx : Tx} (sent : tx ∈ txs c.proto) {x : Tagged Msg}
    (there : .conn nm x ∈ toHostLog (project l)) {t' : Nat} {cause : CloseCause}
    (is : x.ev = .entry (.wire (.closed t' cause))) : ended c.proto = true := by
  have named := mem_names_of_conn_mem opened
  have record := reads.1 nm named
  obtain ⟨_, _, own, rows, -⟩ := dial_last rel opened
  have clean := Uniq.listenClean_every_reading (own.1 _ named) record (rows.reopen_no_syn_data _ named)
    (rows.listen_start_clean _ named)
  have inOwn : x.ev ∈ ((cs nm).map fun c => c.own).flatten :=
    record.ownEvents ▸ List.mem_map_of_mem (TcpLayerCookie.mem_subLog_of_conn_mem' there)
  obtain ⟨_, among, inside⟩ := List.mem_flatten.mp inOwn
  obtain ⟨z, member, rfl⟩ := List.mem_map.mp among
  have inLog : .entry (.wire (.closed t' cause)) ∈ z.log := is ▸ List.mem_append_right _ inside
  by_cases final : (cs nm).getLast? = some z
  · cases last.symm.trans final
    exact ended_of_closed inLog
  exfalso
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  have more : k + 1 < (cs nm).length := by
    refine Nat.lt_of_le_of_ne (List.getElem?_eq_some_iff.mp place).1 fun end_ => final ?_
    rw [List.getLast?_eq_getElem?, ← end_, Nat.add_sub_cancel, place]
  obtain ⟨y, m, _, _, ends, -⟩ := reopened_of_going reads (let ⟨_, _, base, _⟩ := rel; base.opened.first nm) clean
    (TcpLayerCookie.mem_subLog_of_conn_mem' opened) last (fun quiet => by
      obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp sent
      exact quiet.1 e inside (by cases e <;> cases is; exact .inl ⟨_, rfl⟩))
    place (List.getElem?_eq_getElem more)
  obtain ⟨front, whole⟩ := List.getLast?_eq_some_iff.mp ends
  rw [whole] at inLog
  have over := ended_of_closed ((List.mem_append.mp inLog).resolve_right (by simp))
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 z member
  have proto : proj (entries z.log) = proj (entries front) ++ [.received y] := by
    rw [whole, Uniq.entries_append, proj_append]; rfl
  exact Bool.eq_false_iff.mp (Uniq.ended_prefix_false (proto ▸ trace.2.2.2.2.1) (List.cons_ne_nil _ _)) over

/-- **A SYN that a connection has as sent is no reset owed for a segment.** -/
theorem no_owed_reset (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat} {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} (member : c ∈ cs nm) {tx : Tx} (sent : tx ∈ txs c.proto)
    (syn : tx.seg.isSyn = true) {t : Nat} {pair : Lookup.Pair Address} {x : Rx} {m : RecvMore} {more : SendMore} :
    .connRstOwe t nm pair x m tx more ∉ project l := fun owed => by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  obtain ⟨event, inside, is⟩ := List.mem_filterMap.mp sent
  cases event <;> cases is
  obtain ⟨_, before⟩ := ResetProgress.withPrefixAux_mem [] _ _ inside
  exact absurd syn (Bool.eq_false_iff.mp (Handshake.rst_no_syn_of_rules (trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 _ before).sent_rules
    (base.clock_inv.owed_resets _ _ _ _ _ _ _ owed).2))

/-- **What a SYN was not lost for**, and its octets: a header, and at most 20 of options. -/
theorem TcpRel.lost_syn (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat}
    {pair : Lookup.Pair Address} {tx : Tx} (syn : tx.seg.isSyn = true) :
    (∀ more why, .unsentSeg nm pair tx more why true ∈ project l →
      why ≠ .refused .noRoute ∧ why ≠ .refused .arguments ∧ tx.bytes.length ≤ 40) ∧
    ∀ t limit more, .pathLimited nm pair t limit tx more true ∈ project l → tx.bytes.length ≤ 40 := by
  obtain ⟨-, _, -, -, _, -, -, -, -, due⟩ := rel
  exact ⟨fun _ _ here => (due _ here).imp_right (.imp_right fun short => short syn), fun _ _ _ here => due _ here syn⟩

#print axioms dial_ended
#print axioms no_owed_reset
#print axioms TcpRel.lost_syn

end TcpTop
