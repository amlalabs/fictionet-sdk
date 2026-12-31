import StackProofs.Top.Accept.RunSteps

/-! # A send takes what the status before it had room for

A program that asks a socket for its `status`, and then sends on it, can tell from the first answer what the second will be. The send buffer
has room for `send_capacity - send_queue` octets, so `send` takes as many of the octets as that, or all of them if they are fewer. A server
that fits its reply to the room, as the documentation of the DNS server does, never has a reply cut.

The two calls come one after the other, and nothing in between. A poll may put octets on the wire or hear that some arrived, and another call
may write on the socket.

When there is no room at all, or the connection takes no octets, `send` is refused. Which refusal has which reason is said in the whole-stack
statement (`SendRefused`). -/

open Aeneas Aeneas.Std fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- Wherever a program reads the status of a socket and sends on it next, the send takes what fits in the room that the status shows. -/
def TakesWhatFits (steps : List Step) : Prop :=
  ∀ {asked sent : Step} {handle : sockets.TcpHandle} {status : sockets.tcp.TcpStatus} {data : List U8} {count : Usize},
    [asked, sent] <:+: steps → asked.call = .reads (.tcpStatus handle (.Ok status)) → sent.call = .tcpSend handle data (.Ok count) →
    count.val = min data.length (status.send_capacity.val - status.send_queue.val)

/-- It does, whatever network a program made and whatever calls it makes, on a stack that shows `shows`. -/
def SendsWhatFits (shows : ∀ p, Shows p) : Prop :=
  ∀ (p : PublicProfile) {initial : p.State} (_ : PublicNetStart p initial) {last : p.Iface} {final : p.Sockets}
    (calls : ProgramTrace p initial.ifaceState initial.sockets last final) {steps : List Step}, ProgramSteps shows calls steps →
    TakesWhatFits steps

/-- Nine octets do not fit in a buffer of ten that holds two, and eight do. A stack that takes seven of them, or all nine, is refused. -/
theorem takes_other_refuted {asked sent : Step} {handle : sockets.TcpHandle} {status : sockets.tcp.TcpStatus} {data : List U8} {count : Usize}
    (ten : status.send_capacity = 10#usize) (two : status.send_queue = 2#usize) (nine : data.length = 9)
    (read : asked.call = .reads (.tcpStatus handle (.Ok status))) (sends : sent.call = .tcpSend handle data (.Ok count))
    (other : count = 7#usize ∨ count = 9#usize) : ¬ TakesWhatFits [asked, sent] := by
  intro takes
  have := takes (List.infix_refl _) read sends
  rw [ten, two, nine] at this
  rcases other with rfl | rfl <;> simp at this

end StackAccept
