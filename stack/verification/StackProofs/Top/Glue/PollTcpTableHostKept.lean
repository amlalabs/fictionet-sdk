import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_drop_room
import StackProofs.Effect.Sockets.TcpMarkInput
import Library

/-! # Table steps that leave the TCP host alone -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `TcpSockets.mark_input` leaves `host` unchanged. -/
theorem tcp_mark_input_host {ts ts' : TcpSocks}
    (run : sockets.tcp.TcpSockets.mark_input tcp ts = ok ts') :
    ts'.host = ts.host := by
  cases Library.ok_inj ((StackEffect.tcpSockets_mark_input_eq ts).symm.trans run); rfl

/-- `TcpSockets.drop_room` leaves `host` unchanged. -/
theorem tcp_drop_room_host {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok ts') :
    ts'.host = ts.host := by
  unfold sockets.tcp_calls.TcpSockets.drop_room at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨o, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o <;> (cases Library.ok_inj run; rfl)

/-- `TcpSockets.leave` leaves `host` unchanged. -/
theorem tcp_leave_host {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.leave tcp ts at_ = ok ts') :
    ts'.host = ts.host := by
  unfold sockets.tcp.TcpSockets.leave at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simpa using tcp_mark_input_host run

end StackGlue.Poll
