import NetProofs.Lemmas.Calls.Interface

/-! # What `Builder::interface` answers

`Builder::build` and `Builder::build_in` both go through `Builder::interface`:
it makes the interface on the device. It always answers, leaves the device as
it was, and refuses the device in exactly one case. The starting time plays no
part in it.

What they make of the answer is in `NetProofs/Top/Calls/Build.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

variable {D : Type} {A : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D} {dev : D}
  {caps : device.DeviceCapabilities} {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

/-- It gives an interface exactly when the link has room on its arenas, and the device, the hardware address and the IP
arenas suit each other. -/
theorem interface_succeeds (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire R MB) (now : time.Instant) :
    (∃ made, fictionet_net.net.builder.Builder.interface lm.mem driver b arenas dev now = ok (.Ok made, dev)) ↔
      StackEffect.LinkRoom arenas ∧ DeviceSuits R MB caps (macOf b.hardware) := by
  rcases interface_cases capable b now with ⟨refused, run⟩ | ⟨suits, on, run⟩ <;> rw [run] <;> simp_all

/-- `Device` means: they do not. -/
theorem refused_device (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire R MB) (now : time.Instant) :
    fictionet_net.net.builder.Builder.interface lm.mem driver b arenas dev now = ok (.Err .Device, dev) ↔
      ¬ (StackEffect.LinkRoom arenas ∧ DeviceSuits R MB caps (macOf b.hardware)) := by
  rcases interface_cases capable b now with ⟨refused, run⟩ | ⟨suits, on, run⟩ <;> rw [run] <;> simp_all

end NetCalls
