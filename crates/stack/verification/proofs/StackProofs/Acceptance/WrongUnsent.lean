import StackProofs.Acceptance.Tells

/-! # A datagram that UDP itself does not send

The report has to name the socket and the destination of the datagram it is about, and the program that asks for the error of
the socket has to get the one the report stands for. A host that says nothing is refused, and one that tells another error. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {d : Datagram} {why : fictionet_interface_datagrams_with_ports.SendRefusal}

theorem right_unsent : Finishes d (.refused why) (.up (.record (.Unsent d.slot why d.to_.remote.address))) :=
  .refused why rfl _ (.inl rfl)

theorem other_datagram_unsent_refuted {slot : Usize} {destination : addresses.Address}
    (other : slot ≠ d.slot ∨ destination ≠ d.to_.remote.address) :
    ¬ Finishes d (.refused why) (.up (.record (.Unsent slot why destination))) := by
  rintro ⟨⟩
  grind

variable {o : Offsets} {s : Settings} {g g' : Program} {step : Step} {r more now : Records} {tcpNow : Nat}
  {h : sockets.UdpHandle} {slot : Usize} {port : U16} {remote : addresses.Address} {addressing : iface.Addressing} {clock : Nat}
  {denied : Denied → Prop} {sends : List Datagram} {calls : List UdpCall} {told : Option sockets.udp.UdpError}

/-- **A host that tells another error than the one of the datagram it dropped is refused.** -/
theorem other_unsent_error_refuted (bound : g.port h = some (slot, port))
    (dropped : passedIn more.udpLog = [.up (.record (.Unsent slot why remote))])
    (other : told ≠ some (.Refused (unsentError s.mtu.val why remote))) :
    ¬ TellsUdp s now addressing clock denied sends calls (g.after o s step r more tcpNow) g' (.udpError h (.Ok told)) := by
  rintro ⟨-, -, -, is, -⟩
  exact other (by simpa [Program.after, errorsOn, bound, dropped] using is)

/-- **A host that says nothing of a datagram it dropped is refused.** -/
theorem silent_unsent_refuted (bound : g.port h = some (slot, port))
    (dropped : passedIn more.udpLog = [.up (.record (.Unsent slot why remote))]) :
    ¬ TellsUdp s now addressing clock denied sends calls (g.after o s step r more tcpNow) g' (.udpError h (.Ok none)) :=
  other_unsent_error_refuted bound dropped (by simp)

/-- On a device with packets of 1279 octets no datagram goes by IPv6, and 1259 octets of UDP go by IPv4. -/
example (a : Std.Array U8 16#usize) : unsentError 1279 .DoesNotFit (.V6 a) = .TooLarge 0#u32 := rfl
example (a : Std.Array U8 4#usize) : unsentError 1279 .DoesNotFit (.V4 a) = .TooLarge 1259#u32 := rfl

end StackAccept
