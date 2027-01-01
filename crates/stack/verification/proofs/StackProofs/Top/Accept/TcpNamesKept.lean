import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Glue.PollTcpGrewRan
import StackProofs.Top.Glue.PollTcpListenerGrew
import StackProofs.Top.Glue.PollTcpMoved

/-! # Every public call keeps the names of TCP's log

A connection on TCP's log goes only onward (`TcpTop.NameKept`), whatever the program calls: its row stays with it, or
it is over. `TcpTablePolled.name_kept` says it of a poll, from any table in it on; `PublicReached.name_kept` of any
public call.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p} {nm : TcpName}

local notation "Rows" => p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem TcpTablePolled.name_kept {table : p.TcpTable} {set : p.Sockets} {reads : U64}
    (moved : TcpTablePolled p.tcp p.udp reads table set) (numbered : nm.generation ≠ 0#u64)
    (counted : ∃ n, (Rows).count table.host.rows = ok n) :
    TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host set.tcp.host nm := by
  have frame : TcpRowsFrame p.tcp (Machines.callTime reads) fun now : p.TcpTable => (∃ n, (Rows).count now.host.rows = ok n) ∧
      TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host now.host nm :=
    { phase := fun held _ _ ⟨counted, kept⟩ => ⟨held.count ▸ counted, kept.trans (.of_holders held.holders)⟩
      settled := fun ⟨_, settled, _⟩ kept => settled.keep
        (I := fun now => (∃ n, (Rows).count now.rows = ok n) ∧
          TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host now nm) p.storage.tcpMemory (fun ⟨counted, kept⟩ _ settle =>
        ⟨(TcpTop.settle_others p.storage.tcpLayer settle).count ▸ counted,
          kept.trans (.of_settle p.storage.tcpLayer numbered counted settle)⟩) kept }
  exact (frame.polled p.storage.tcpLayer p.storage.tcpEntries moved ⟨counted, .refl _⟩).2

theorem PublicReached.name_kept (reached : PublicReached p before m) (call : PublicCall p before after)
    (named : tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project m.tcpLog))) :
    TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host after.sockets.tcp.host nm := by
  obtain ⟨numbered, _, counted⟩ := TcpTop.named_number reached.tcp.1 named
  cases polling : call.isPoll with
  | true =>
    obtain ⟨_, _, moved⟩ := reached.tcp_polled call (by cases call <;> first | rfl | cases polling)
    exact moved.name_kept numbered counted
  | false =>
    cases many : call.onListener with
    | true => exact (call.listener_steps many .any trivial fun _ _ => trivial).1.nameKept reached.tcp.1 named
    | false =>
      rcases reached.tcp_moved call polling many with polled | ⟨_, ran⟩
      · obtain ⟨_, _, moved⟩ := polled 0#u64
        exact moved.name_kept numbered counted
      · exact ran.nameKept reached.tcp.1 named

end StackGlue.Poll
