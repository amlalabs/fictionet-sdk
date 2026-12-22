import FictionetStack.Groups.sockets_tcp_millis_or_far
import Library
import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.sockets_TcpHandle
import FictionetStack.Groups.sockets_tcp_OptionsError
import FictionetStack.Groups.sockets_tcp_TcpOptions
import FictionetStack.Groups.sockets_tcp_TcpSockets
import FictionetStack.Groups.sockets_tcp_TcpSockets_set_options

/-! # When `set_options` takes a TCP socket's options -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- A handle that finds its row, with no hop limit asked for, is not refused. -/
theorem tcp_set_options_taken {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {table after : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {slot : Usize} {answer : core.result.Result Unit sockets.tcp.OptionsError}
    (found : sockets.tcp.TcpSockets.row_of tcp table h = ok (.Ok slot)) (hop : options.hop_limit = none)
    (ran : sockets.tcp.TcpSockets.set_options tcp table h options = ok (answer, after)) : answer = .Ok () := by
  unfold sockets.tcp.TcpSockets.set_options at ran
  simp only [found, hop, Std.bind_ok, Std.uncurry, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨told, _, ran⟩ := Library.bind_ok_inv ran
  cases told with
  | none => cases Library.ok_inj ran; rfl
  | some _ =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran; rfl

end StackEffect
