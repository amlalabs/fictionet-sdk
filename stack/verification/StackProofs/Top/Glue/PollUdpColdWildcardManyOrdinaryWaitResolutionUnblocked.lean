import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenance
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun

/-! # An ordinary packet that waits for an IPv6 lookup, across `unblocked`

`socketUpper.unblocked` clears the deferral marks. Every packet keeps its place
and its lookup, every tracked wildcard keeps its index and phase, and the report
that was owed stays owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinaryWaiting

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWu (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The ordinary `packet` is the first entry of row `i`, and the row and the run
both say it waits for the IPv6 lookup `hop`. -/
structure ColdWildcardOrdinaryWaiting (mem : memory.Memory UM U P Rows Addr) (u : UdpState)
    (tagged : List (Usize × Udp.Host.PendingSend)) (tracked : List ColdWildcardTracked)
    (i : Usize) (hop : U64) (packet : Udp.Host.PendingSend) : Prop where
  row : ∃ sock, (uRowsWu mem).row u.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize ∧
    sock.wait_v6 = .Resolving hop
  first : (pendingAtRow i tagged).head? = some packet
  waiting : packet.resolution = .waiting hop.val
  ordinary : coldWildcardAt tracked i 0 = false

/-- A nonempty row with any IPv6 wait has an ordinary packet first, and the run
gives that packet the same wait. -/
theorem ColdWildcardManyBody.ordinary_head {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    {i : Usize} {sock : Socket U P} (inside : i.val < n.val)
    (read : (uRowsWu mem).row s.rows i = ok (some sock)) (waits : sock.wait_v6 ≠ .None) :
    sock.tx.len ≠ 0#usize ∧ coldWildcardAt tracked i 0 = false ∧
      ∃ packet, (pendingAtRow i tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution := by
  have nonempty : sock.tx.len ≠ 0#usize := fun empty => waits (b.emptyReady i sock inside read empty)
  have head := b.heads i sock inside read nonempty
  cases top : coldWildcardAt tracked i 0 with
  | true => rw [top, ite_eq_left rfl] at head; exact (waits head).elim
  | false => rw [top, ite_eq_right Bool.false_ne_true] at head; exact ⟨nonempty, rfl, head⟩

/-- A row that waits for a lookup has an ordinary packet first. -/
theorem ColdWildcardManyBody.ordinary_waiting {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    {i : Usize} {sock : Socket U P} {hop : U64} (inside : i.val < n.val)
    (read : (uRowsWu mem).row s.rows i = ok (some sock)) (waits : sock.wait_v6 = .Resolving hop) :
    ∃ packet, ColdWildcardOrdinaryWaiting mem s tagged tracked i hop packet := by
  obtain ⟨nonempty, ordinary, packet, first, status⟩ := b.ordinary_head inside read (by rw [waits]; simp)
  rw [waits] at status
  exact ⟨packet, ⟨sock, read, nonempty, waits⟩, first, by
    generalize packet.resolution = r at status
    cases status; rfl, ordinary⟩

variable {TM UE TE B G C O : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem sockets_unblock_native (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s next : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (run : sockets.udp.UdpSockets.unblock udp s = ok next) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      udp.fictionet_layer_udpmemoryMemoryInst s.udp = ok next.udp ∧ next.count = s.count := by
  unfold sockets.udp.UdpSockets.unblock at run
  split at run
  · unfold sockets.udp.UdpSockets.unblock_cold at run
    obtain ⟨u, native, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨native, rfl⟩
  · rename_i idle
    cases Library.ok_inj run
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    simp only [idle, Bool.false_eq_true, ↓reduceIte, and_self]

theorem coldWildcardMany_socket_unblocked_of_run
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before after : Socks}
    {history : ColdWildcardEgressHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (count : before.udp.count = n)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n before.udp.udp
      history.events.ordinary history.events.pulls q tagged history.tracked history.refusal)
    (run : (socketUpper tcp udp).unblocked before = ok after) :
    UdpUnblocked udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp after.udp.udp ∧
    after.udp.count = n ∧
    (after.udp.udp.send_error = before.udp.udp.send_error ∧
      after.udp.udp.send_error_at = before.udp.udp.send_error_at) ∧
    (∀ t ∈ history.tracked, t.Kept udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp.rows
      after.udp.udp.rows) ∧
    (∀ i hop packet,
      ColdWildcardOrdinaryWaiting udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp tagged
        history.tracked i hop packet ↔
      ColdWildcardOrdinaryWaiting udp.fictionet_layer_udpmemoryMemoryInst after.udp.udp tagged
        history.tracked i hop packet) ∧
    ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n after.udp.udp
      history.events.ordinary history.events.pulls q tagged history.tracked history.refusal := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp before = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, clear, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨native, counted⟩ := sockets_unblock_native udp clear
  obtain ⟨read, sameTx, kept, error, body⟩ := st.body.unblocked storage.rows native
  refine ⟨read, counted.trans count, error, kept, fun i hop packet => ⟨fun w => ?_, fun w => ?_⟩, st.run, st.kept,
    by rw [error.1, error.2]; exact st.notUnfit, body, fun free => st.slotSound (error.1.symm.trans free)⟩
  all_goals
    obtain ⟨⟨sock, here, nonempty, waits⟩, first, waiting, ordinary⟩ := w
    refine ⟨?_, first, waiting, ordinary⟩
    rcases sameTx i with ⟨none₁, none₂⟩ | ⟨old, new, read₁, read₂, tx, wait⟩
  · rw [none₁] at here; cases Library.ok_inj here
  · obtain rfl := Option.some.inj (Library.ok_inj (read₁.symm.trans here))
    exact ⟨new, read₂, by rw [tx]; exact nonempty, by rw [wait]; exact waits⟩
  · rw [none₂] at here; cases Library.ok_inj here
  · obtain rfl := Option.some.inj (Library.ok_inj (read₂.symm.trans here))
    exact ⟨old, read₁, by rw [← tx]; exact nonempty, by rw [← wait]; exact waits⟩

/-- The same from the history the egress loop carries: no event, and the same
wildcards and owed refusal. -/
theorem coldWildcardMany_socket_unblocked_at
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before after : Socks}
    {history : ColdWildcardEgressHistory}
    (run : (socketUpper tcp udp).unblocked before = ok after)
    (initial : history.At udp c₀ facts₀ n before) : history.At udp c₀ facts₀ n after := by
  obtain ⟨count, ⟨q, tagged, table⟩ | ⟨q, tagged, owing⟩⟩ := initial
  · obtain ⟨_, count', _, _, _, next⟩ := coldWildcardMany_socket_unblocked_of_run tcp udp storage count table.toOwing run
    exact ⟨count', .inl ⟨q, tagged, next.run, next.kept, next.notUnfit, next.body, table.slotSound⟩⟩
  · obtain ⟨_, count', _, _, _, next⟩ := coldWildcardMany_socket_unblocked_of_run tcp udp storage count owing run
    exact ⟨count', .inr ⟨q, tagged, next⟩⟩

end ColdWildcardOrdinaryWaiting

#print axioms ColdWildcardManyBody.ordinary_waiting
#print axioms coldWildcardMany_socket_unblocked_of_run
#print axioms coldWildcardMany_socket_unblocked_at

end StackGlue.Poll
