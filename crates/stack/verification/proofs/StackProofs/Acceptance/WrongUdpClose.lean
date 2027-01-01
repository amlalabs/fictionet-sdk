import StackProofs.Acceptance.TellsCall

/-! # A close that also closes another socket

The program has two UDP sockets, one of them never bound, and closes that one. Refused is a stack that closes the port of
the other socket with it, or in its place. Its program would go on reading from a socket whose port UDP answers as
closed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The close of a socket that was never bound closes no other place. -/
theorem closes_another_refuted {s : Settings} {r : Records} {addressing : iface.Addressing} {now : Nat}
    {denied : Denied → Prop} {sends : List Datagram} {calls : List UdpCall} {g g' : Program} {h : sockets.UdpHandle}
    {slot : Usize} (unbound : g.port h = none) (another : slot.val ≠ h.row.val) (closed : .closed slot ∈ calls) :
    ¬ TellsUdp s r addressing now denied sends calls g g' (.udpClose h (.Ok ())) := by
  rintro ⟨-, -, -, own⟩
  rw [unbound] at own
  obtain ⟨_, place, is⟩ := own _ closed
  cases is
  exact another place

end StackAccept
