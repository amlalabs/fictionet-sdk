import RfcFormTcpTimerFront
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.TimedOut
import TcpLayer.Top.Calls.DialNow
import TcpProtoSpec.Handshake.Part1

/-! # What TCP says of a segment that did not go, while its connection goes on

A segment that is no reset is none that TCP owes (`no_owed_reset`), and a connection that goes on has no end on the record
of its OPEN, so no ABORT either (`dial_ended`). IP refused the segment, not for want of a route or of the source address
(`TcpRel.lost_for`), and a SYN has 40 octets at most (`TcpRel.lost_syn`). -/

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
  {config : TcpHostConfig} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- **A connection with its end on the record of its OPEN is over.** Only a SYN that reopens it leads on from one of its
logs to the next, and nothing follows an end. -/
theorem dial_ended (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈
      toHostLog (project l))
    {cs : Nat → List (Inc Msg)} {c : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
    rw [whole, Uniq.entries_append, SendStream.proj_append]; rfl
  exact Bool.eq_false_iff.mp (Uniq.ended_prefix_false (proto ▸ trace.2.2.2.2.1) (List.cons_ne_nil _ _)) over

/-- **A segment that is no reset is none that TCP owes.** -/
theorem no_owed_reset (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat} {pair : Lookup.Pair Address}
    {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore} (plain : tx.seg.header.flags.rst = false) :
    .connRstOwe t nm pair x m tx more ∉ project l := fun owed => by
  obtain ⟨-, _, base, -⟩ := rel
  exact Bool.false_ne_true (plain.symm.trans (base.clock_inv.log_owes.resets _ owed).2.1)

/-- **What a segment was not lost for.** -/
theorem TcpRel.lost_for (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat} {pair : Lookup.Pair Address}
    {tx : Tx} {more : SendMore} {why : IpRefusal} (here : .unsentSeg nm pair tx more why true ∈ project l) :
    why ∉ [.refused .noRoute, .refused .arguments, .refused .tooLarge] := by
  obtain ⟨-, _, -, -, _, -, -, -, -, due, -⟩ := rel
  exact (due _ here).1

/-- **A lost SYN is short**: a header, and at most 20 octets of options. -/
theorem TcpRel.lost_syn (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat} {pair : Lookup.Pair Address}
    {tx : Tx} (syn : tx.seg.isSyn = true) {e : CallsEv Msg} (here : e ∈ project l)
    (lost : (∃ more why, e = .unsentSeg nm pair tx more why true) ∨ ∃ t limit more, e = .pathLimited nm pair t limit tx more true) :
    tx.bytes.length ≤ 40 := by
  obtain ⟨-, _, -, -, _, -, -, -, -, due, -⟩ := rel
  rcases lost with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact (due _ here).2.2.short syn
  · exact (due _ here).2.short syn

end TcpTop
