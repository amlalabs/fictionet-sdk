import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.InterfaceStack
import StackProofs.Lemmas.SameVec
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive

/-! # `Builder::interface`: the stack's constructor and its receive limit, on the user's settings

The one place its body, and that of Net's `InterfaceOf::new`, is opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open SameVec (thenOk)

set_option autoImplicit false

namespace NetCalls

/-- The Ethernet address of the user's hardware address, none on bare IP. -/
def macOf : fictionet_net.wire.HardwareAddress → Option (Std.Array U8 6#usize)
  | .Ip => none
  | .Ethernet a => some a

/-- The interface's settings, of a builder's. -/
def configOf {acquire : Bool} {R MB : Usize} (b : fictionet_net.net.builder.Builder acquire R MB) :
    fictionet_net.iface.types.Config where
  hardware_addr := b.hardware
  receive_limit := b.receive_limit
  ports := ⟨b.secrets.tcp_ports⟩
  link_sources := { nd := ⟨b.secrets.neighbor_times⟩, dad := ⟨b.secrets.duplicate_address_nonces⟩ }
  ipv4_ids := ⟨b.secrets.ipv4_identifications⟩

/-- The keys of the socket set, of a builder's settings. -/
def keysOf {acquire : Bool} {R MB : Usize} (b : fictionet_net.net.builder.Builder acquire R MB) :
    fictionet_net.iface.build.SetKeys where
  isn := ⟨b.secrets.tcp_sequence_numbers⟩
  cookie := b.cookie_key
  udp_ports := ⟨b.secrets.udp_ports⟩

/-- The stack's constructor and its receive limit, behind Net's `InterfaceOf::new`. -/
theorem iface_new_ok {D : Type} {R MB : Usize} {driver : device.Device D} {config : fictionet_net.iface.types.Config}
    {device dev : D} {now : time.Instant} {on : fictionet_net.iface.InterfaceOf R MB}
    (ran : fictionet_net.iface.InterfaceOf.new R MB driver config device now = ok (.Ok on, dev)) :
    ∃ fresh,
      iface.InterfaceOf.new R MB driver (macOf config.hardware_addr) config.link_sources config.ports config.ipv4_ids
        device now =
        ok (some fresh, dev) ∧
      Stack.set_receive_limit fresh.stack config.receive_limit = ok on.core.stack ∧
      on.core = { fresh with stack := on.core.stack } := by
  unfold fictionet_net.iface.InterfaceOf.new at ran
  obtain ⟨address, hardware, ran⟩ := Counted.bind_ok_inv ran
  have same : address = macOf config.hardware_addr := by
    revert hardware
    cases config.hardware_addr <;> simp only [macOf, ok.injEq] <;> exact Eq.symm
  subst same
  obtain ⟨⟨made, left⟩, new, ran⟩ := Counted.bind_ok_inv ran
  cases made with
  | none => simp at ran
  | some fresh =>
  simp only [StackEffect.interface_stack_mut_eq, Std.bind_ok] at ran
  obtain ⟨limited, limit, ran⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at ran
  obtain ⟨rfl, rfl⟩ := ran
  exact ⟨fresh, new, limit, rfl⟩

/-- `Builder::interface` is Net's constructor of the interface on the builder's settings, and its keys. -/
private theorem interface_runs {D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D}
    (b : fictionet_net.net.builder.Builder acquire R MB) (device : D) (now : time.Instant) :
    fictionet_net.net.builder.Builder.interface driver b device now = (do
      let (made, dev) ← fictionet_net.iface.InterfaceOf.new R MB driver (configOf b) device now
      ok (match made with
        | .Ok on => .Ok (on, keysOf b)
        | .Err _ => .Err .Device, dev)) := by
  unfold fictionet_net.net.builder.Builder.interface
  simp only [entropy.IsnKey.new, entropy.UdpPortSource.new, entropy.PortSource.new, entropy.NdSource.new,
    entropy.DadSource.new, entropy.Ipv4IdKey.new, Std.bind_ok]
  refine congrArg (Std.bind _) (funext fun (made, dev) => ?_)
  cases made with
  | Ok on => exact thenOk (a := .Continue on) rfl rfl
  | Err _ =>
    refine thenOk (a := .Break (.Err ())) rfl ?_
    exact thenOk (a := core.result.Result.Err .Device) (thenOk rfl rfl) rfl

/-- The interface and keys `interface` gave: the stack's constructor and its
receive limit, on the user's settings. -/
theorem interface_ok {D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D}
    {b : fictionet_net.net.builder.Builder acquire R MB} {device dev : D} {now : time.Instant}
    {on : fictionet_net.iface.InterfaceOf R MB} {keys : fictionet_net.iface.build.SetKeys}
    (ran : fictionet_net.net.builder.Builder.interface driver b device now = ok (.Ok (on, keys), dev)) :
    ∃ fresh,
      iface.InterfaceOf.new R MB driver (macOf b.hardware) (configOf b).link_sources (configOf b).ports
        (configOf b).ipv4_ids device now = ok (some fresh, dev) ∧
      Stack.set_receive_limit fresh.stack b.receive_limit = ok on.core.stack ∧
      on.core = { fresh with stack := on.core.stack } ∧ keys = keysOf b := by
  rw [interface_runs] at ran
  obtain ⟨⟨made, left⟩, new, ran⟩ := Counted.bind_ok_inv ran
  cases made <;> cases Library.ok_inj ran
  obtain ⟨fresh, made, limit, same⟩ := iface_new_ok new
  exact ⟨fresh, made, limit, same, rfl⟩

/-- Net's constructor of the interface always answers, and leaves the device as it was: an interface exactly when
the device, the hardware address and the arenas suit each other. -/
private theorem iface_new_answers {D : Type} {R MB : Usize} {driver : device.Device D} {dev : D}
    {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    (config : fictionet_net.iface.types.Config) (now : time.Instant) :
    (DeviceSuits R MB caps (macOf config.hardware_addr) ∧ ∃ on,
        fictionet_net.iface.InterfaceOf.new R MB driver config dev now = ok (.Ok on, dev)) ∨
      (¬ DeviceSuits R MB caps (macOf config.hardware_addr) ∧
        fictionet_net.iface.InterfaceOf.new R MB driver config dev now = ok (.Err (), dev)) := by
  obtain ⟨made, run, suits, _⟩ := interface_new_answers R MB capable (macOf config.hardware_addr)
    config.link_sources config.ports config.ipv4_ids now
  unfold fictionet_net.iface.InterfaceOf.new
  generalize config.hardware_addr = hardware at run suits ⊢
  cases hardware <;> simp only [macOf] at run suits ⊢ <;> simp only [Std.bind_ok, run] <;> cases made with
  | none => exact .inr ⟨by simpa using suits, rfl⟩
  | some below =>
    refine .inl ⟨by simpa using suits, ?_⟩
    have limit := interface_set_receive_limit below config.receive_limit
    simp only [StackEffect.interface_stack_mut_eq, Std.bind_ok] at limit ⊢
    obtain ⟨limited, limit, _⟩ := Counted.bind_ok_inv limit
    exact ⟨_, thenOk limit rfl⟩

/-- `Builder::interface` always answers, and leaves the device as it was. -/
theorem interface_cases {D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D} {dev : D}
    {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder acquire R MB) (now : time.Instant) :
    (¬ DeviceSuits R MB caps (macOf b.hardware) ∧
        fictionet_net.net.builder.Builder.interface driver b dev now = ok (.Err .Device, dev)) ∨
      (DeviceSuits R MB caps (macOf b.hardware) ∧ ∃ on,
        fictionet_net.net.builder.Builder.interface driver b dev now = ok (.Ok (on, keysOf b), dev)) := by
  rw [interface_runs]
  rcases iface_new_answers (R := R) (MB := MB) capable (configOf b) now with ⟨suits, on, run⟩ | ⟨refused, run⟩
  · exact .inr ⟨suits, on, thenOk run rfl⟩
  · exact .inl ⟨refused, thenOk run rfl⟩

end NetCalls
