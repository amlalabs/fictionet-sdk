import RfcFormTcpHeldEveryReading
import RfcFormTcpHeldListen
import TcpProtoSpec.SendStream.Part1
import TcpLayer.Top.Calls.Relation
import TcpLayer.Lemmas.Close.Reopen.EvEndsOfMemOwn

/-! # A SYN that a connection sent is no reset (RFC 9293 3.10) -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

theorem syn_no_reset (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {x : Tagged Message}
    (inside : x ∈ subLog nm log) {tx : Tx} {more : SendMore} (sent : x.ev = .entry (.sent tx more))
    (syn : tx.seg.header.flags.syn = true) : tx.seg.header.flags.rst = false := by
  have record := reads.1 nm (mem_names_of_conn_mem (Uniq.mem_subLog inside))
  have there : .entry (.sent tx more) ∈ ((cs nm).map (·.own)).flatten := by
    rw [← record.2.2.2.2.2.1]; exact List.mem_map.mpr ⟨x, inside, sent⟩
  obtain ⟨_, among, own⟩ := List.mem_flatten.mp there
  obtain ⟨c, member, rfl⟩ := List.mem_map.mp among
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c member
  obtain ⟨before, after, split⟩ := List.append_of_mem (List.mem_filterMap.mpr
    ⟨.sent tx more, TcpLayerTopCloseReopen.mem_entries_of_entry (List.mem_append_right _ own : _ ∈ c.log), rfl⟩ : Event.sent tx ∈ c.proto)
  have ok := trace.valid_trace.event_ok (show (before, Event.sent tx) ∈ withPrefix c.proto by
    rw [show c.proto = _ from split]; exact Uniq.mem_withPrefix_split _ _ _)
  exact TcpProtoSpec.SendStream.syn_no_rst ok.sent_ok.2.1 syn

end TcpTop
