import StackProofs.Acceptance.TellsCall

/-! # A close of UDP that its program does not hear of

Two stacks close the port of a bound socket, and their program would go on reading from it for ever.

One closes it in a poll, with a datagram between the close and UDP's answer, so that no answer stands right behind the call.
The other closes the socket that the program asked for, and UDP answers with the place of another one. `rfc/udp` takes a port
from the answers, so that other socket is the one that has no port from then on.

Both are refused, because what UDP was asked for stands in the list of its calls with no right answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {r : Records} {addressing : iface.Addressing} {now : Nat} {denied : Denied → Prop}
  {sends : List Datagram} {calls : List UdpCall} {g g' : Program} {call : ProgramCall}

/-- No call of the program leaves a call of UDP without its answer. -/
theorem unanswered_refuted {asked : UdpLayerSim.Qy} (here : .unanswered asked ∈ calls) :
    ¬ TellsUdp s r addressing now denied sends calls g g' call := by
  intro tells
  unfold TellsUdp at tells
  split at tells <;> grind

/-- Nor one with an answer that is not its own. -/
theorem else_refuted {asked : UdpLayerSim.Qy} {answer : UdpLayerSim.An} (here : .else_ asked answer ∈ calls) :
    ¬ TellsUdp s r addressing now denied sends calls g g' call := by
  intro tells
  unfold TellsUdp at tells
  split at tells <;> grind

/-- A datagram came between a close and its answer. -/
theorem hidden_close_refuted {slot : Usize} {out : Slice U8} {came : Bl} {answer : UdpEv} :
    ¬ TellsUdp s r addressing now denied sends
      (udpCalls [.above (.call (.inl (.inl (.Close slot, out)))), .below came, answer]) g g' call :=
  unanswered_refuted (List.mem_cons_self ..)

/-- A close is answered with another place than the one asked. -/
theorem closed_another_refuted {slot named : Usize} (another : named ≠ slot) {out out' : Slice U8} :
    ¬ TellsUdp s r addressing now denied sends (udpCalls [.above (.call (.inl (.inl (.Close slot, out)))),
      .up (.answer (.inl (.inl (some (.Closed named), out'))))]) g g' call :=
  else_refuted (by simp only [udpCalls, udpCallOf, ite_eq_right another]; exact List.mem_cons_self ..)

#print axioms hidden_close_refuted
#print axioms closed_another_refuted

end StackAccept
