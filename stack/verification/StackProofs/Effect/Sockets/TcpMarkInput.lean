import FictionetStack.Groups.sockets_tcp_TcpSockets_mark_input

/-! `TcpSockets.mark_input`, the one place proofs read it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

theorem tcpSockets_mark_input_eq (s : TcpSocks) :
    sockets.tcp.TcpSockets.mark_input tcp s = ok { s with due_at := 0#u64, input := true, touched := true } := rfl

end StackEffect
