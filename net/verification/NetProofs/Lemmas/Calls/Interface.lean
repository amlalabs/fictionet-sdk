import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.InterfaceStack
import StackProofs.Lemmas.SameVec
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive

/-! # `net::interface`: the stack's constructor and its receive limit, on the user's settings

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

/-- The user's UDP port key; zeros when the user gave none. -/
def udpKeyOf (config : fictionet_net.net.config.Config) : Std.Array U8 32#usize :=
  match config.udp_ports with
  | some ports => ports.seed
  | none => Array.repeat 32#usize 0#u8

/-- `?` on an answer goes on with it; on an error it leaves with it. -/
theorem branch_inv {T E : Type} {r : core.result.Result T E} {cf}
    (ran : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ t, r = .Ok t ∧ cf = .Continue t) ∨ ∃ e, r = .Err e ∧ cf = .Break (.Err e) := by
  cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch, eq_comm]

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

/-- The interface and keys `interface` gave: the stack's constructor and its
receive limit, on the user's settings. -/
theorem interface_ok {D : Type} {R MB : Usize} {driver : device.Device D} {config : fictionet_net.net.config.Config}
    {limits : fictionet_net.net.limits.Limits} {device dev : D} {now : time.Instant}
    {on : fictionet_net.iface.InterfaceOf R MB} {keys : fictionet_net.iface.build.SetKeys}
    (ran : fictionet_net.net.interface R MB driver config limits device now = ok (.Ok (on, keys), dev)) :
    ∃ fresh,
      iface.InterfaceOf.new R MB driver (macOf config.hardware) config.link config.ports config.ipv4_ids device now =
        ok (some fresh, dev) ∧
      Stack.set_receive_limit fresh.stack config.receive_limit = ok on.core.stack ∧
      on.core = { fresh with stack := on.core.stack } ∧
      keys = { isn := config.isn_key, cookie := config.cookie_key, udp_ports := { seed := udpKeyOf config } } ∧
      (config.udp_ports = none → limits.udp.sockets = 0#usize) := by
  unfold fictionet_net.net.interface at ran
  have empty : config.udp_ports = none → limits.udp.sockets = 0#usize := by
    intro ports
    by_contra full
    simp [ports, full] at ran
  obtain ports | ⟨key, ports⟩ := Option.eq_none_or_eq_some config.udp_ports
  on_goal 1 => simp only [ports, empty ports, ite_true, entropy.UdpPortSource.new, Std.bind_ok] at ran
  on_goal 2 => simp only [ports] at ran
  all_goals
    obtain ⟨⟨r, left⟩, new, ran⟩ := Counted.bind_ok_inv ran
    obtain ⟨cf, branched, ran⟩ := Counted.bind_ok_inv ran
    obtain ⟨val, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ := branch_inv branched
    swap
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        fictionet_net.net.error.Error.Insts.CoreConvertFromDeviceRefused.from] at ran
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at ran
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
    obtain ⟨fresh, made, limit, same⟩ := iface_new_ok new
    exact ⟨fresh, made, limit, same, by simp only [udpKeyOf, ports], empty⟩

/-- Limits with UDP sockets come with a source of UDP ports. -/
def HasPorts (config : fictionet_net.net.config.Config) (limits : fictionet_net.net.limits.Limits) : Prop :=
  config.udp_ports = none → limits.udp.sockets.val = 0

/-- `?` leaves with the error, converted. -/
private theorem left {T E F : Type} (convert : core.convert.From F E) {e : E} {v : F}
    (named : convert.from e = ok v) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T convert (.Err e) = ok (.Err v) :=
  thenOk named rfl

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

/-- `net::interface` always answers, and leaves the device as it was. -/
theorem interface_cases {D : Type} {R MB : Usize} {driver : device.Device D} {dev : D}
    {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    (config : fictionet_net.net.config.Config) (limits : fictionet_net.net.limits.Limits) (now : time.Instant) :
    (¬ HasPorts config limits ∧
        fictionet_net.net.interface R MB driver config limits dev now = ok (.Err .NoUdpPorts, dev)) ∨
      (HasPorts config limits ∧ ¬ DeviceSuits R MB caps (macOf config.hardware) ∧
        fictionet_net.net.interface R MB driver config limits dev now = ok (.Err .Device, dev)) ∨
      (HasPorts config limits ∧ DeviceSuits R MB caps (macOf config.hardware) ∧ ∃ on keys,
        fictionet_net.net.interface R MB driver config limits dev now = ok (.Ok (on, keys), dev)) := by
  have made := iface_new_answers (R := R) (MB := MB) capable
    { hardware_addr := config.hardware, receive_limit := config.receive_limit, ports := config.ports,
      link_sources := config.link, ipv4_ids := config.ipv4_ids } now
  unfold fictionet_net.net.interface
  obtain ports | ⟨key, ports⟩ := Option.eq_none_or_eq_some config.udp_ports
  · by_cases empty : limits.udp.sockets = 0#usize
    · have has : HasPorts config limits := fun _ => by rw [empty]; rfl
      simp only [ports, empty, ↓reduceIte, entropy.UdpPortSource.new, Std.bind_ok]
      rcases made with ⟨suits, on, run⟩ | ⟨refused, run⟩
      · exact .inr (.inr ⟨has, suits, on, _, thenOk run (thenOk (a := .Continue on) rfl rfl)⟩)
      · exact .inr (.inl ⟨has, refused, thenOk run (thenOk (a := .Break (core.result.Result.Err ())) rfl
          (by exact thenOk (left _ rfl) rfl))⟩)
    · refine .inl ⟨fun has => empty (UScalar.eq_of_val_eq (has ports)), ?_⟩
      simp only [ports, empty, ↓reduceIte]
  · have has : HasPorts config limits := fun none => by rw [ports] at none; cases none
    simp only [ports]
    rcases made with ⟨suits, on, run⟩ | ⟨refused, run⟩
    · exact .inr (.inr ⟨has, suits, on, _, thenOk run (thenOk (a := .Continue on) rfl rfl)⟩)
    · exact .inr (.inl ⟨has, refused, thenOk run (thenOk (a := .Break (core.result.Result.Err ())) rfl
        (by exact thenOk (left _ rfl) rfl))⟩)

end NetCalls
