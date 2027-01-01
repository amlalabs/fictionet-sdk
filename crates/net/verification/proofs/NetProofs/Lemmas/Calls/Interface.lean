import NetProofs.Lemmas.Calls.Base
import NetProofs.Lemmas.Calls.InterfaceCore
import StackProofs.Lemmas.SameVec
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive

/-! # `Builder::interface`: the stack's constructor and its receive limit, on the user's settings

The one place its body, and that of Net's `InterfaceOf::new`, is opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDifftest (ArenasSuit)
open StackGlue.Poll
open SameVec (thenOk)

set_option autoImplicit false

namespace NetCalls

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas} {im : IpMemory} {ipArenas : im.Arenas}

/-- The Ethernet address of the user's hardware address, none on bare IP. -/
def macOf : fictionet_net.address.HardwareAddress → Option (Std.Array U8 6#usize)
  | .Ip => none
  | .Ethernet a => some a

/-- The interface's settings: a builder's, and the longest packet it sends. -/
def configOf {A : Type} {acquire : Bool} (b : fictionet_net.net.builder.Builder A acquire) (packetBytes : Usize) :
    fictionet_net.iface.types.Config where
  hardware_addr := b.hardware
  receive_limit := b.receive_limit
  packet_bytes := packetBytes
  ports := ⟨b.secrets.tcp_ports⟩
  link_sources := { nd := ⟨b.secrets.neighbor_times⟩, dad := ⟨b.secrets.duplicate_address_nonces⟩ }
  ipv4_ids := ⟨b.secrets.ipv4_identifications⟩

/-- The keys of the socket set, of a builder's settings. -/
def keysOf {A : Type} {acquire : Bool} (b : fictionet_net.net.builder.Builder A acquire) :
    fictionet_net.iface.build.SetKeys where
  isn := ⟨b.secrets.tcp_sequence_numbers⟩
  cookie := b.cookie_key
  udp_ports := ⟨b.secrets.udp_ports⟩

/-- The stack's constructor and its receive limit, behind Net's `InterfaceOf::new`. -/
theorem iface_new_ok {D : Type} {driver : device.Device D} {config : fictionet_net.iface.types.Config}
    {device dev : D} {now : fictionet_core.Time} {on : InterfaceOn lm im}
    (ran : fictionet_net.iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas config device now = ok (.Ok on, dev)) :
    ∃ fresh,
      iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas (macOf config.hardware_addr) config.link_sources config.ports config.ipv4_ids
        config.packet_bytes device now =
        ok (some fresh, dev) ∧
      iface.settings.InterfaceOf.set_receive_limit lm.mem im.mem fresh config.receive_limit = ok on.core := by
  unfold fictionet_net.iface.InterfaceOf.new at ran
  obtain ⟨address, hardware, ran⟩ := Counted.bind_ok_inv ran
  have same : address = macOf config.hardware_addr := by
    revert hardware
    cases config.hardware_addr <;> simp only [macOf, fictionet_net.iface.station, ok.injEq] <;> exact Eq.symm
  subst same
  obtain ⟨⟨made, left⟩, new, ran⟩ := Counted.bind_ok_inv ran
  cases made with
  | none => simp at ran
  | some fresh =>
  obtain ⟨limited, limit, ran⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at ran
  obtain ⟨rfl, rfl⟩ := ran
  exact ⟨fresh, new, limit⟩

/-- `Builder::interface` is Net's constructor of the interface on the builder's settings, and its keys. -/
private theorem interface_runs {D : Type} {A : Type} {acquire : Bool} {driver : device.Device D}
    (b : fictionet_net.net.builder.Builder A acquire) (packetBytes : Usize) (device : D) (now : fictionet_core.Time) :
    fictionet_net.net.builder.Builder.interface lm.mem im.mem driver b packetBytes (arenas, ipArenas) device now = (do
      let (made, dev) ← fictionet_net.iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas (configOf b packetBytes) device now
      ok (match made with
        | .Ok on => .Ok (on, keysOf b)
        | .Err _ => .Err .Device, dev)) := by
  unfold fictionet_net.net.builder.Builder.interface
  simp only [entropy.IsnKey.new, entropy.UdpPortSource.new, entropy.PortSource.new, entropy.NdSource.new,
    entropy.DadSource.new, entropy.Ipv4IdKey.new, Std.bind_ok]
  refine congrArg (Std.bind _) (funext fun (made, dev) => ?_)
  cases made <;> rfl

/-- The interface and keys `interface` gave: the stack's constructor and its
receive limit, on the user's settings. -/
theorem interface_ok {D : Type} {A : Type} {acquire : Bool} {driver : device.Device D}
    {b : fictionet_net.net.builder.Builder A acquire} {packetBytes : Usize} {device dev : D} {now : fictionet_core.Time}
    {on : InterfaceOn lm im} {keys : fictionet_net.iface.build.SetKeys}
    (ran : fictionet_net.net.builder.Builder.interface lm.mem im.mem driver b packetBytes (arenas, ipArenas) device now = ok (.Ok (on, keys), dev)) :
    ∃ fresh,
      iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas (macOf b.hardware) (configOf b packetBytes).link_sources (configOf b packetBytes).ports
        (configOf b packetBytes).ipv4_ids packetBytes device now = ok (some fresh, dev) ∧
      iface.settings.InterfaceOf.set_receive_limit lm.mem im.mem fresh b.receive_limit = ok on.core ∧ keys = keysOf b := by
  rw [interface_runs] at ran
  obtain ⟨⟨made, left⟩, new, ran⟩ := Counted.bind_ok_inv ran
  cases made <;> cases Library.ok_inj ran
  obtain ⟨fresh, made, limit⟩ := iface_new_ok new
  exact ⟨fresh, made, limit, rfl⟩

/-- An interface can be made: the link has room on its arenas, the device and the hardware address suit each other,
packets have 68 octets at least, and IP's arenas suit the MTU. -/
structure Suits (arenas : lm.Arenas) (ipArenas : im.Arenas) (caps : device.DeviceCapabilities)
    (address : Option (Std.Array U8 6#usize)) (packetBytes : Usize) : Prop where
  link : StackEffect.LinkRoom arenas
  device : DeviceSuits caps address
  packets : 68 ≤ packetBytes.val
  ip : ArenasSuit ipArenas (usedMtu packetBytes caps)

/-- Net's constructor of the interface always answers, and leaves the device as it was: an interface exactly when
one can be made. -/
private theorem iface_new_answers {D : Type} {driver : device.Device D} {dev : D}
    {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    (config : fictionet_net.iface.types.Config) (now : fictionet_core.Time) :
    (Suits arenas ipArenas caps (macOf config.hardware_addr) config.packet_bytes ∧ ∃ on,
        fictionet_net.iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas config dev now = ok (.Ok on, dev)) ∨
      (¬ Suits arenas ipArenas caps (macOf config.hardware_addr) config.packet_bytes ∧
        fictionet_net.iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas config dev now = ok (.Err (), dev)) := by
  obtain ⟨made, run, suits, _⟩ := interface_new_answers arenas ipArenas config.packet_bytes capable (macOf config.hardware_addr)
    config.link_sources config.ports config.ipv4_ids now
  unfold fictionet_net.iface.InterfaceOf.new
  replace suits : made.isSome ↔ Suits arenas ipArenas caps (macOf config.hardware_addr) config.packet_bytes :=
    suits.trans ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  generalize config.hardware_addr = hardware at run suits ⊢
  cases hardware <;> simp only [macOf] at run suits ⊢ <;>
    simp only [fictionet_net.iface.station, Std.bind_ok, run] <;> cases made with
  | none => exact .inr ⟨by simpa using suits, rfl⟩
  | some below =>
    refine .inl ⟨by simpa using suits, ?_⟩
    exact ⟨_, thenOk (interface_set_receive_limit below config.receive_limit) rfl⟩

/-- `Builder::interface` always answers, and leaves the device as it was. -/
theorem interface_cases {D : Type} {A : Type} {acquire : Bool} {driver : device.Device D} {dev : D}
    {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire) (packetBytes : Usize) (now : fictionet_core.Time) :
    (¬ Suits arenas ipArenas caps (macOf b.hardware) packetBytes ∧
        fictionet_net.net.builder.Builder.interface lm.mem im.mem driver b packetBytes (arenas, ipArenas) dev now = ok (.Err .Device, dev)) ∨
      (Suits arenas ipArenas caps (macOf b.hardware) packetBytes ∧ ∃ on,
        fictionet_net.net.builder.Builder.interface lm.mem im.mem driver b packetBytes (arenas, ipArenas) dev now = ok (.Ok (on, keysOf b), dev)) := by
  rw [interface_runs]
  rcases iface_new_answers (arenas := arenas) (ipArenas := ipArenas) capable (configOf b packetBytes) now with ⟨suits, on, run⟩ | ⟨refused, run⟩
  · exact .inr ⟨suits, on, thenOk run rfl⟩
  · exact .inl ⟨refused, thenOk run rfl⟩

end NetCalls
