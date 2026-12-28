import FictionetRouter.Groups.view_Packet_of
import FictionetRouter.Groups.view_Packet_impl_changed

/-! # Effect of `Packet::of` and `Packet::changed`

This is the only file that unfolds `view.Packet.of` and
`view.Packet.impl.changed`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.View

/-- `Packet::of` wraps `slot.octets` with `origin`, `time`, and `changed := none`. -/
theorem of_spec {MTU : Usize} (slot : memory.Slot MTU) (s : Slice U8)
    (hoct : memory.Slot.impl.octets slot = ok s) :
    view.Packet.of slot = ok { octets := s, origin := slot.origin, time := slot.time, changed := none } := by
  unfold view.Packet.of
  rw [hoct, bind_ok]

/-- `Packet::changed` always returns `self.changed`. -/
theorem changed_eq (p : view.Packet) :
    view.Packet.impl.changed p = ok p.changed := rfl

end RouterProofs.View
