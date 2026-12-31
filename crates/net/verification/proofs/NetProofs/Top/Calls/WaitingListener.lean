import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollPublicNetListenerCases

/-! # The stack's calls on a listener that has no socket -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {listener : sockets.listener.Listening}

/-- It has nothing to give up. -/
theorem give_up_none (none : listener.first = none) {ss : p.Sockets} (gently : Bool) :
    sockets.listener.SocketSet.give_up p.tcp p.udp ss listener gently = ok (.Ok (), ss) := by
  unfold sockets.listener.SocketSet.give_up sockets.listener.SocketSet.give_up_loop
  rw [none]
  split <;> rfl

/-- Its options alone are checked and set. -/
theorem set_listener_options_none (none : listener.first = none) {table : p.TcpTable} (options : sockets.tcp.TcpOptions) :
    sockets.listener.TcpSockets.set_listener_options p.tcp table listener options =
      if options.hop_limit = some 0#u8 then ok (.Err .InvalidOption, table, listener)
      else ok (.Ok (), table, { listener with options }) := by
  cases listener
  cases none
  unfold sockets.listener.TcpSockets.set_listener_options sockets.listener.TcpSockets.set_listener_options_loop
  rcases options with ⟨_, _, _, _, _ | hops, _, _, _⟩
  · simp
  · simp only [Option.some.injEq]
    split <;> split <;> split <;> first | contradiction | simp

end NetAccept
