import FictionetStack.Groups.sockets_tcp_TcpSockets_name_at
import Library

/-! # `TcpSockets.name_at` names the place it was asked for -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem tcpSockets_name_at_row {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {s : sockets.tcp.TcpSockets TM TE B G C O} {slot : Usize} {who : fictionet_interface_streams.tcp.TcpName}
    (run : sockets.tcp.TcpSockets.name_at tcp s slot = ok (some who)) : who.row = slot := by
  unfold sockets.tcp.TcpSockets.name_at at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | none => cases Library.ok_inj run
  | some e =>
    dsimp only at run
    cases opened : e.opened <;> rw [opened] at run <;> cases Library.ok_inj run
    rfl

end StackEffect
