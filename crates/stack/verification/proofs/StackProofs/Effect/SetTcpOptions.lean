import Library
import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.sockets_TcpHandle
import FictionetStack.Groups.sockets_tcp_OptionsError
import FictionetStack.Groups.sockets_tcp_TcpOptions
import FictionetStack.Groups.sockets_layout_TcpBuffers

/-! # When `set_options` takes a TCP socket's options -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- Options `set_options` took have no hop limit of 0. -/
theorem tcp_set_options_hops {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {table after : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    (ran : sockets.tcp.TcpSockets.set_options tcp table h options = ok (.Ok (), after)) :
    options.hop_limit ≠ some 0#u8 := by
  intro zero
  unfold sockets.tcp.TcpSockets.set_options at ran
  obtain ⟨row, _, ran⟩ := Library.bind_ok_inv ran
  cases row with
  | Err _ => cases (Library.ok_pair_inj ran).1
  | Ok _ =>
    obtain ⟨⟨_, refused⟩, hop, ran⟩ := Library.bind_ok_inv ran
    cases refused with
    | true => cases (Library.ok_pair_inj ran).1
    | false =>
      rw [zero] at hop
      obtain ⟨_, inner, hop⟩ := Library.bind_ok_inv hop
      cases (Library.ok_pair_inj hop).2
      cases Library.ok_inj inner

end StackEffect
