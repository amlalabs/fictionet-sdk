import NetProofs.Lemmas.Calls.Between
import NetProofs.Lemmas.Calls.TcpSuits

/-! # When no row suits a new TCP socket

Where memory is taken at an open, no free row has any; where it is there from the start, `add_tcp` refuses only for want of a
free row with memory enough. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {m : PublicModel p} {buffers : TcpBuffers}

theorem Between.none_suits (stands : Between (stateOf n dev) m) (gives : p.tcp.AT_OPEN = ok true) (row : Nat) :
    ¬ TcpSuits n buffers row := by
  intro suits
  obtain ⟨_, rfl, -⟩ := suits.row stands.reached stands.table.seated
  obtain ⟨_, _, read, held, free, -, memory, -⟩ := suits
  exact stands.bare.entry stands.reached stands.table.seated gives read ((slice_getElem?_eq_val _ _).trans held) free memory

theorem Between.no_room (stands : Between (stateOf n dev) m) {next : p.Sockets}
    (added : sockets.SocketSet.add_tcp p.tcp p.udp n.sockets buffers = ok (.Err (), next)) (row : Nat) :
    ¬ TcpSuits n buffers row := by
  have laws := p.storage.tcpLayer
  obtain ⟨_, looked⟩ :=
    StackEffect.add_tcp_refused laws p.storage.tcpMemory p.storage.tcpEntries stands.table.seated.sized added
  generalize is : none = found at looked
  generalize next.tcp = last at looked
  cases looked with
  | full gives | free gives | made gives => exact stands.none_suits gives row
  | kept _ looked =>
    subst is
    intro suits
    obtain ⟨i, rfl, row⟩ := suits.row stands.reached stands.table.seated
    obtain ⟨_, _, read, -⟩ := suits
    obtain ⟨_, _, counted, -⟩ := stands.table.seated.sized
    obtain ⟨_, again, none_⟩ := StackEffect.tcpSockets_free_row_spec laws ((StackEffect.tcpSockets_rows_eq _).trans counted) read
      ⟨buffers.receive_bytes, buffers.send_bytes⟩
    cases Library.ok_inj (looked.symm.trans again)
    exact none_ i row

/-- Where the memory is there from the start, a refused socket leaves the table as it was. -/
theorem Between.refused_stays {before : p.State} (stands : Between before m) (keeps : p.tcp.AT_OPEN = ok false) {next : p.Sockets}
    (added : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Err (), next)) :
    next.tcp = before.sockets.tcp := by
  obtain ⟨_, looked⟩ :=
    StackEffect.add_tcp_refused p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries stands.table.seated.sized added
  generalize next.tcp = last at looked
  cases looked with
  | full gives | free gives | made gives => cases Library.ok_inj (gives.symm.trans keeps)
  | kept => rfl

end NetAccept
