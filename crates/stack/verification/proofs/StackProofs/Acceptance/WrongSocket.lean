import StackProofs.Acceptance.Datagrams

/-! # A datagram for another socket is no answer

Two sockets are bound and a datagram waits for one of them. A stack that gives it to a RECEIVE on the other is refused: the
record of UDP says for which socket the program asked, and `rfc/udp` judges the answer by that socket's port. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- A RECEIVE counts for the socket that was asked, whatever socket the answer names. -/
theorem other_socket_refuted {asked named slot : Usize} (other : slot ≠ asked) (buffer out : Slice U8)
    (held given : fictionet_interface_datagrams_with_ports.Held Usize) (octets options : List U8) :
    udpCalls [.above (.call (.inl (.inl (.Receive asked, buffer)))),
      .up (.answer (.inl (.inl (some (.Received named (some given)), out))))] ≠ [.received slot held octets options] := by
  intro is
  simp only [udpCalls, udpCallOf, Option.toList, List.append_nil, List.cons.injEq] at is
  split at is
  · exact other (UdpCall.received.inj is.1).1.symm
  · cases is.1

end StackAccept
