import StackProofs.Effect.Sockets.TcpListen
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveStatus
import StackProofs.Top.Glue.PollPublicTcpFinishOpen
import StackProofs.Top.Glue.PollReturnsTcpRowReads
import StackProofs.Top.Glue.PollTcpStateAtRow
import TcpLayer.Top.Calls.OpenPassive

/-! # What `status` tells of a TCP socket just told to listen -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- After a listen that was taken, the row is in LISTEN, and `status` tells so, with the endpoint asked for. -/
theorem tcp_listen_status {before after : p.TcpTable} {m : PublicModel p} {handle : sockets.TcpHandle}
    {endpoint : sockets.ListenEndpoint} {found : Usize} (left : TcpTableLive p m after)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before handle endpoint = ok (.Ok (), after))
    (names : sockets.tcp.TcpSockets.row_of p.tcp after handle = ok (.Ok found)) :
    endpoint.port ≠ 0#u16 ∧ sockets.tcp.TcpSockets.state_at p.tcp after found = ok .Listen ∧ ∃ status, sockets.tcp.TcpSockets.status p.tcp after handle = ok (.Ok status) ∧
      status.state = .Listen ∧ status.listen = endpoint := by
  obtain ⟨nonzero, slot, «name», mid, lookup, ⟨asked, bound, host, rfl, called⟩, finish⟩ := tcp_listen_taken ran
  obtain ⟨-, row, read, generation, owned, listens⟩ := TcpTop.open_passive_listens p.storage.tcpLayer called
  obtain ⟨kept, wrote⟩ := finish_open_entry finish
  obtain ⟨last, now, same⟩ := kept row read
  obtain ⟨_, _, _, place, _, _⟩ := tcpSockets_row_of_ok_iff.mp lookup
  obtain ⟨entries, entry, readEntries, place', there, tag⟩ := tcpSockets_row_of_ok_iff.mp names
  obtain rfl : found = slot := place'.trans place.symm
  obtain ⟨opened, listen⟩ := wrote entries entry readEntries there
  obtain ⟨status, told, fields⟩ := tcpSockets_status_live p.storage.tcpLayer (table := after) (handle := handle)
    (slot := found) (entry := entry) (row := last)
    { selected := names
      place := by rw [place']; simp
      entryAt := ⟨entries, readEntries, there⟩
      tag := tag
      opened := by rw [opened, same.generation, generation]
      rowAt := now
      owned := same.orphaned.trans owned } (left.rings now (same.orphaned.trans owned)).1
  have state : last.incarnation.state = .Listen := same.state.trans listens
  refine ⟨nonzero, ?_, status, told, by rw [fields.state, state]; rfl, (fields.listen (by rw [state]; simp)).trans listen⟩
  rw [tcp_state_at now, state]
  rfl

#print axioms tcp_listen_status

end StackGlue.Poll
