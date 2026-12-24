import StackProofs.Acceptance.Datagrams

/-! # A datagram that UDP itself does not send (#1496)

The report has to name the socket and the destination of the datagram it is about. -/

open Aeneas Aeneas.Std fictionet_core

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

end StackAccept
