import StackProofs.Acceptance.Tells

/-! # A datagram that UDP itself does not send

The report has to name the socket and the destination of the datagram it is about, and the program that asks for the error of
the socket has to get the one the report stands for. A host that says nothing is refused, and one that tells another error. So
is one whose UDP drops a datagram for another reason than its source, such as its length. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {d : Datagram} {why : fictionet_interface_datagrams_with_ports.SendRefusal} {outcome : Outcome}

theorem right_unsent : Finishes d .refused (.up (.record (.Unsent d.slot .SourceNotLocal d.to_.remote.address))) :=
  .refused rfl _ (.inl rfl)

theorem other_datagram_unsent_refuted {slot : Usize} {destination : addresses.Address}
    (other : slot ≠ d.slot ∨ destination ≠ d.to_.remote.address) :
    ¬ Finishes d outcome (.up (.record (.Unsent slot why destination))) := by
  rintro ⟨⟩ <;> grind

theorem other_reason_unsent_refuted {slot : Usize} {destination : addresses.Address} (other : why ≠ .SourceNotLocal) :
    ¬ Finishes d outcome (.up (.record (.Unsent slot why destination))) := by
  rintro ⟨⟩ <;> grind

/-- **A host whose UDP drops a datagram for its length, or for anything but its source, is refused**, whatever it says of it. -/
theorem other_reason_refuted {log : List UdpItem} {ended : List (Nat × Outcome)} {slot : Usize} {destination : addresses.Address}
    (other : why ≠ .SourceNotLocal) (dropped : .up (.record (.Unsent slot why destination)) ∈ passedIn log) :
    ¬ DatagramsRead log ended := by
  intro read
  obtain ⟨i, at_, is⟩ := List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨dropped, (rfl : ends _ = true)⟩)
  obtain ⟨_, -, ends⟩ := (List.forall₂_iff_get.mp read.ends).2 i ((List.forall₂_iff_get.mp read.ends).1 ▸ at_) at_
  exact other_reason_unsent_refuted other (by simpa [is] using ends)

variable {o : Offsets} {s : Settings} {g g' : Program} {step : Step} {r more now : Records} {tcpNow : Nat}
  {h : sockets.UdpHandle} {slot : Usize} {port : U16} {remote : addresses.Address} {addressing : iface.Addressing} {clock : Nat}
  {denied : Denied → Prop} {sends : List Datagram} {calls : List UdpCall} {told : Option sockets.udp.UdpError}

/-- **A host that tells another error than the one of the datagram it dropped is refused.** -/
theorem other_unsent_error_refuted (bound : g.port h = some (slot, port))
    (dropped : passedIn more.udpLog = [.up (.record (.Unsent slot why remote))])
    (other : told ≠ some (.Refused .Arguments)) :
    ¬ TellsUdp s now addressing clock denied sends calls (g.after o s step r more tcpNow) g' (.udpError h (.Ok told)) := by
  rintro ⟨-, -, -, is, -⟩
  exact other (by simpa [Program.after, errorsOn, bound, dropped] using is)

/-- **A host that says nothing of a datagram it dropped is refused.** -/
theorem silent_unsent_refuted (bound : g.port h = some (slot, port))
    (dropped : passedIn more.udpLog = [.up (.record (.Unsent slot why remote))]) :
    ¬ TellsUdp s now addressing clock denied sends calls (g.after o s step r more tcpNow) g' (.udpError h (.Ok none)) :=
  other_unsent_error_refuted bound dropped (by simp)

end StackAccept
