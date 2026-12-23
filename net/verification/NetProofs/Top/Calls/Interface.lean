import NetProofs.Lemmas.Calls.Interface

/-! # What `net::interface` answers

`Builder::build` and `Builder::build_in` both start with `net::interface`: it
checks the user's UDP ports and makes the interface on the device. It always
answers, leaves the device as it was, and gives each refusal in exactly one
case. The starting time plays no part in it.

What `Builder::build` makes of the answer is in `NetProofs/Top/Calls/Build.lean`.
`Builder::build_in` is not translated, so no theorem says that it runs this. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- What `net::interface` answers on a device of capabilities `caps`, in the order it checks. -/
def InterfaceAnswers {T : Type} (R MB : Usize) (config : fictionet_net.net.config.Config)
    (limits : fictionet_net.net.limits.Limits) (caps : device.DeviceCapabilities) :
    core.result.Result T fictionet_net.net.error.Error → Prop
  | .Err .NoUdpPorts => ¬ HasPorts config limits
  | .Err .Device => HasPorts config limits ∧ ¬ DeviceSuits R MB caps (macOf config.hardware)
  | .Ok _ => HasPorts config limits ∧ DeviceSuits R MB caps (macOf config.hardware)
  | .Err _ => False

/-- **`net::interface` answers on every input**, leaves the device as it was, and its answer is the one the
user's settings, limits and device call for. The only premise is that the device's own `capabilities`
returns. -/
theorem interface_answers {D : Type} {R MB : Usize} {driver : device.Device D} {dev : D}
    {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    (config : fictionet_net.net.config.Config) (limits : fictionet_net.net.limits.Limits) (now : time.Instant) :
    ∃ r, fictionet_net.net.interface R MB driver config limits dev now = ok (r, dev) ∧
      InterfaceAnswers R MB config limits caps r := by
  rcases interface_cases (R := R) (MB := MB) capable config limits now with
    ⟨no, run⟩ | ⟨has, refused, run⟩ | ⟨has, suits, on, keys, run⟩
  · exact ⟨_, run, no⟩
  · exact ⟨_, run, has, refused⟩
  · exact ⟨_, run, has, suits⟩

variable {D : Type} {R MB : Usize} {driver : device.Device D} {dev : D} {caps : device.DeviceCapabilities}

/-- It gives an interface exactly when limits with UDP sockets come with UDP ports, and the device, the hardware
address and the arenas suit each other. -/
theorem interface_succeeds (capable : driver.capabilities dev = ok caps) (config : fictionet_net.net.config.Config)
    (limits : fictionet_net.net.limits.Limits) (now : time.Instant) :
    (∃ made, fictionet_net.net.interface R MB driver config limits dev now = ok (.Ok made, dev)) ↔
      HasPorts config limits ∧ DeviceSuits R MB caps (macOf config.hardware) := by
  rcases interface_cases (R := R) (MB := MB) capable config limits now with
    ⟨no, run⟩ | ⟨has, refused, run⟩ | ⟨has, suits, on, keys, run⟩ <;> rw [run] <;> simp_all

/-- `NoUdpPorts` means: UDP sockets, and no source of UDP ports. -/
theorem refused_ports (capable : driver.capabilities dev = ok caps) (config : fictionet_net.net.config.Config)
    (limits : fictionet_net.net.limits.Limits) (now : time.Instant) :
    fictionet_net.net.interface R MB driver config limits dev now = ok (.Err .NoUdpPorts, dev) ↔
      config.udp_ports = none ∧ limits.udp.sockets.val ≠ 0 := by
  have meaning : ¬ HasPorts config limits ↔ config.udp_ports = none ∧ limits.udp.sockets.val ≠ 0 := by
    simp [HasPorts]
  rw [← meaning]
  rcases interface_cases (R := R) (MB := MB) capable config limits now with
    ⟨no, run⟩ | ⟨has, refused, run⟩ | ⟨has, suits, on, keys, run⟩ <;> rw [run] <;> simp_all

/-- `Device` means: the ports are there, and the device, the hardware address and the arenas do not suit each
other. -/
theorem refused_device (capable : driver.capabilities dev = ok caps) (config : fictionet_net.net.config.Config)
    (limits : fictionet_net.net.limits.Limits) (now : time.Instant) :
    fictionet_net.net.interface R MB driver config limits dev now = ok (.Err .Device, dev) ↔
      HasPorts config limits ∧ ¬ DeviceSuits R MB caps (macOf config.hardware) := by
  rcases interface_cases (R := R) (MB := MB) capable config limits now with
    ⟨no, run⟩ | ⟨has, refused, run⟩ | ⟨has, suits, on, keys, run⟩ <;> rw [run] <;> simp_all

end NetCalls
