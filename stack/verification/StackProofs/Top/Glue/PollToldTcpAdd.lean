import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Top.Glue.PollToldSockets
import TcpLayer.Top.Join.HoldersSteps

/-! # `add_tcp` answers the same before and after the sockets are told of the addresses

The word of the addresses adds no row and names none, and `add_tcp` reads nothing else. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM TE B G C O UM UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {s next : iface.InterfaceOf R MB}
  {ss told : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
  {said : core.result.Result sockets.TcpHandle sockets.Full}

private theorem adds_tcp_of_same (entries : told.tcp.entries = ss.tcp.entries) (count : told.tcp.count = ss.tcp.count)
    (set : told.tcp.set = ss.tcp.set)
    (rows : sockets.tcp.TcpSockets.rows tcp told.tcp = sockets.tcp.TcpSockets.rows tcp ss.tcp) :
    (∃ after, sockets.SocketSet.add_tcp tcp udp ss = ok (said, after)) →
      ∃ after, sockets.SocketSet.add_tcp tcp udp told = ok (said, after) := by
  rintro ⟨_, run⟩
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run ⊢
  obtain ⟨⟨_, _⟩, added, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, counted, added⟩ := Library.bind_ok_inv added
  obtain ⟨⟨_, _, _⟩, loop, added⟩ := Library.bind_ok_inv added
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj added
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
  simp [entries, count, set, rows, counted, loop]

theorem told_adds_tcp {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool}
    (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (ran : iface.InterfaceOf.set_ip_addrs tcp udp s cidrs ss = ok (answer, next, told)) :
    (∃ after, sockets.SocketSet.add_tcp tcp udp told = ok (said, after)) ↔
      ∃ after, sockets.SocketSet.add_tcp tcp udp ss = ok (said, after) := by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨-, syncs⟩⟩ := StackEffect.set_ip_addrs_ran ran
  · rfl
  obtain ⟨needs, -, sync⟩ := public_sync_sockets_of_run syncs
  cases needs with
  | false => cases Library.ok_inj sync; rfl
  | true =>
    obtain ⟨host, clears, table, -⟩ := sync_writes sync
    have rows : sockets.tcp.TcpSockets.rows tcp told.tcp = sockets.tcp.TcpSockets.rows tcp ss.tcp := by
      rw [StackEffect.tcpSockets_rows_eq, StackEffect.tcpSockets_rows_eq, table]
      exact (TcpLayerTopJoin.RunsKept.of_unblocked laws clears).count
    constructor
    · exact adds_tcp_of_same (by rw [table]) (by rw [table]) (by rw [table]) rows.symm
    · exact adds_tcp_of_same (by rw [table]) (by rw [table]) (by rw [table]) rows

#print axioms told_adds_tcp

end StackGlue.Poll
