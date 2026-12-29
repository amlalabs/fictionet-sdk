import StackProofs.Effect.Sockets.TcpConnectTaken
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveStatus
import StackProofs.Top.Glue.PollPublicTcpFinishOpen
import StackProofs.Top.Glue.PollReturnsTcpRowReads
import AddressOctets
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Top.Calls.OpenActive

/-! # What `status` tells of a TCP socket just told to connect -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A network has the two addresses it was made of. -/
private theorem addresses_of_network_of {source remote here there : addresses.Address}
    {network : fictionet_proto_tcp.segment.Network} (made : network_of source remote = ok (some network))
    (read : addresses_of network = ok (here, there)) : here = source ∧ there = remote := by
  rw [TcpEffect.network_of_eq] at made
  cases source <;> cases remote <;> simp only [lift, Std.bind_ok, Result.ok.injEq, Option.some.injEq, reduceCtorEq] at made
  all_goals
    subst made
    simp only [TcpEffect.addresses_of_v4, TcpEffect.addresses_of_v6, AddressOctets.u32_to_from, AddressOctets.u128_to_from] at read
    exact (Library.ok_pair_inj read).imp Eq.symm Eq.symm

/-- After a connect that was taken, `status` tells a socket in SYN-SENT between the ends chosen. -/
theorem tcp_connect_status {before after : p.TcpTable} {i i' : p.Iface} {m : PublicModel p}
    {handle : sockets.TcpHandle} {remote : addresses.Endpoint} {endpoint : sockets.ListenEndpoint} {found : Usize}
    (left : TcpTableLive p m after)
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp p.link.mem p.ip.mem before handle i remote endpoint = ok (.Ok (), after, i'))
    (names : sockets.tcp.TcpSockets.row_of p.tcp after handle = ok (.Ok found)) :
    ∃ source drawn port, sockets.tcp_calls.active_ends p.link.mem p.ip.mem i.cx i.stack remote endpoint = ok (.Ok (source, drawn)) ∧
      port ≠ 0#u16 ∧ (drawn = false → port = endpoint.port) ∧
      ∃ status, sockets.tcp.TcpSockets.status p.tcp after handle = ok (.Ok status) ∧ status.state = .SynSent ∧
        status.local = some { address := source, port } ∧ status.remote = some remote := by
  obtain ⟨slot, source, drawn, port, «name», mid, lookup, chosen, fixed, ⟨asked, host, rfl, called⟩, finish⟩ :=
    tcp_connect_taken ran
  obtain ⟨nonzero, -, network, row, pair, read, generation, owned, sent, ends⟩ :=
    TcpTop.open_active_dials p.storage.tcpLayer called
  obtain ⟨kept, wrote⟩ := finish_open_entry finish
  obtain ⟨last, now, same⟩ := kept row read
  obtain ⟨_, _, _, place, _, _⟩ := tcpSockets_row_of_ok_iff.mp lookup
  obtain ⟨entries, entry, readEntries, place', there, tag⟩ := tcpSockets_row_of_ok_iff.mp names
  obtain rfl : found = slot := place'.trans place.symm
  obtain ⟨opened, -⟩ := wrote entries entry readEntries there
  obtain ⟨status, told, fields⟩ := tcpSockets_status_live p.storage.tcpLayer (table := after) (handle := handle)
    (slot := found) (entry := entry) (row := last)
    { selected := names
      place := by rw [place']; simp
      entryAt := ⟨entries, readEntries, there⟩
      tag := tag
      opened := by rw [opened, same.generation, generation]
      rowAt := now
      owned := same.orphaned.trans owned } (left.rings now).1
  have state : last.incarnation.state = .SynSent := same.state.trans sent
  obtain ⟨here, far, made, own, peer⟩ := fields.ends (by rw [state]; nofun) (by rw [state]; nofun)
  rw [same.ends, ends] at made own peer
  obtain ⟨rfl, rfl⟩ := addresses_of_network_of pair made
  exact ⟨_, drawn, port, chosen, nonzero, fixed, status, told, by rw [fields.state, state]; rfl, own, peer⟩

#print axioms tcp_connect_status

end StackGlue.Poll
