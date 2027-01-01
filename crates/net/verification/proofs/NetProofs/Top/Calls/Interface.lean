import NetProofs.Lemmas.Calls.Interface

/-! # What `Builder::interface` answers

`Builder::build` and `Builder::build_in` both go through `Builder::interface`:
it makes the interface on the device. It always answers, leaves the device as
it was, and refuses the device in exactly one case. The starting time plays no
part in it.

What they make of the answer is in `NetProofs/Top/Calls/Build.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace NetCalls

variable {D : Type} {A : Type} {acquire : Bool} {driver : device.Device D} {dev : D}
  {caps : device.DeviceCapabilities} {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

/-- It gives an interface exactly when one can be made. -/
theorem interface_succeeds (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire) (packetBytes : Usize) (now : fictionet_core.Time) :
    (∃ made, fictionet_net.net.builder.Builder.interface lm.mem im.mem driver b packetBytes (arenas, ipArenas) dev now = ok (.Ok made, dev)) ↔
      Suits arenas ipArenas caps (macOf b.hardware) packetBytes := by
  rcases interface_cases capable b packetBytes now with ⟨refused, run⟩ | ⟨suits, on, run⟩ <;> rw [run] <;> simp_all

/-- `Device` means: none can. -/
theorem refused_device (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire) (packetBytes : Usize) (now : fictionet_core.Time) :
    fictionet_net.net.builder.Builder.interface lm.mem im.mem driver b packetBytes (arenas, ipArenas) dev now = ok (.Err .Device, dev) ↔
      ¬ Suits arenas ipArenas caps (macOf b.hardware) packetBytes := by
  rcases interface_cases capable b packetBytes now with ⟨refused, run⟩ | ⟨suits, on, run⟩ <;> rw [run] <;> simp_all

end NetCalls
