import NetProofs.Lemmas.Calls.Interface

/-! # What `Builder::interface` answers

`Builder::build` and `Builder::build_in` both start with `Builder::interface`:
it makes the interface on the device. It always answers, leaves the device as
it was, and refuses the device in exactly one case. The starting time plays no
part in it.

What `Builder::build` makes of the answer is in `NetProofs/Top/Calls/Build.lean`.
`Builder::build_in` is not translated, so no theorem says that it runs this. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

variable {D : Type} {A : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D} {dev : D}
  {caps : device.DeviceCapabilities}

/-- It gives an interface exactly when the device, the hardware address and the arenas suit each other. -/
theorem interface_succeeds (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire R MB) (now : time.Instant) :
    (∃ made, fictionet_net.net.builder.Builder.interface driver b dev now = ok (.Ok made, dev)) ↔
      DeviceSuits R MB caps (macOf b.hardware) := by
  rcases interface_cases capable b now with ⟨refused, run⟩ | ⟨suits, on, run⟩ <;> rw [run] <;> simp_all

/-- `Device` means: they do not. -/
theorem refused_device (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire R MB) (now : time.Instant) :
    fictionet_net.net.builder.Builder.interface driver b dev now = ok (.Err .Device, dev) ↔
      ¬ DeviceSuits R MB caps (macOf b.hardware) := by
  rcases interface_cases capable b now with ⟨refused, run⟩ | ⟨suits, on, run⟩ <;> rw [run] <;> simp_all

end NetCalls
