import StackProofs.Top.Glue.PollStandardStackConstructor
import StackProofs.Top.Glue.PollConfiguredPublicApplications
import StackProofs.Top.Glue.PollReceivePrep

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private theorem ports_into_stream (ports : fictionet_core.entropy.PortSource) :
    ∃ stream, ports.into_stream = ok stream := by
  obtain ⟨stream, run, _, _⟩ := EntropyProofs.with_generator_spec _ EntropySpec.Generator.chacha20 ()
    EntropyProofs.chacha20_computes ports.seed
  exact ⟨stream, by unfold fictionet_core.entropy.PortSource.into_stream; rw [EntropyProofs.new_spec]; exact run⟩

/-- Successful device capability readback and a valid 1500-byte link
configuration give an actual public interface at the standard arenas. -/
theorem standard_interface_constructor
    {D : Type} (driver : device.Device D) (dev : D)
    (address : Option (Array U8 6#usize)) (sources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (now : time.Instant)
    {caps : device.DeviceCapabilities} {medium : fictionet_layer_link.Medium} {mac : Array U8 6#usize}
    (capabilities : driver.capabilities dev = ok caps)
    (linkConfig : iface.link_of caps address = ok (medium, mac, 1500#usize))
    (valid : LinkEffect.isInvalidEthAddress medium mac = false) :
    ∃ (s : iface.InterfaceOf R0 MB0), iface.InterfaceOf.new R0 MB0 driver address sources ports dev now = ok (some s, dev) ∧
      s.cx.device_ip_mtu = 1500#u32 := by
  obtain ⟨clock, clockRun, _, _⟩ := micros_to_ms_spec now.micros
  have converted : iface.instant_to_ms now = ok clock := by
    unfold iface.instant_to_ms time.Instant.total_micros
    rw [Std.bind_ok]
    exact clockRun
  obtain ⟨stack, made⟩ := standard_stack_constructor medium mac sources clock valid
  obtain ⟨stream, streamed⟩ := ports_into_stream ports
  have cast : (UScalar.cast .U32 1500#usize : U32) = 1500#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    decide
  unfold iface.InterfaceOf.new
  simp [capabilities, linkConfig, compile_time_applications_standard_arenas.1,
    converted, made, StackEffect.set_loopback_eq, lift, cast, streamed]

/-- Standard bare-IP capability values provide a public constructor witness
for either storage family, which is chosen when constructing sockets. -/
theorem standard_bare_ip_interface_constructor
    {D : Type} (driver : device.Device D) (dev : D) (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (now : time.Instant)
    (capabilities : driver.capabilities dev = ok ⟨.Ip, 1500#usize, loopback⟩) :
    ∃ (s : iface.InterfaceOf R0 MB0), iface.InterfaceOf.new R0 MB0 driver none sources ports dev now = ok (some s, dev) ∧
      s.cx.device_ip_mtu = 1500#u32 :=
  standard_interface_constructor driver dev none sources ports now capabilities rfl rfl

/-- Standard Ethernet capability values provide the same public constructor
witness when given an accepted hardware address. -/
theorem standard_ethernet_interface_constructor
    {D : Type} (driver : device.Device D) (dev : D) (loopback : Bool) (mac : Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (now : time.Instant)
    (capabilities : driver.capabilities dev = ok ⟨.Ethernet, 1514#usize, loopback⟩)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet mac = false) :
    ∃ (s : iface.InterfaceOf R0 MB0), iface.InterfaceOf.new R0 MB0 driver (some mac) sources ports dev now = ok (some s, dev) ∧
      s.cx.device_ip_mtu = 1500#u32 := by
  apply standard_interface_constructor driver dev (some mac) sources ports now capabilities _ valid
  have subtract : core.num.Usize.saturating_sub 1514#usize fictionet_layer_link.HEADER = 1500#usize := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.usize_sat_sub_val]
    unfold fictionet_layer_link.HEADER
    rfl
  simp [iface.link_of, lift, Std.bind_ok, subtract]

/-- A device that reports the standard bare-IP capabilities gives a
constructive instance of the public interface constructor. -/
theorem standard_bare_ip_interface_witness
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (now : time.Instant) :
    ∃ (driver : device.Device Unit) (s : iface.InterfaceOf R0 MB0),
      driver.capabilities () = ok ⟨.Ip, 1500#usize, false⟩ ∧
      iface.InterfaceOf.new R0 MB0 driver none sources ports () now = ok (some s, ()) ∧
      s.cx.device_ip_mtu = 1500#u32 := by
  let driver : device.Device Unit :=
    { capabilities := fun _ => ok ⟨.Ip, 1500#usize, false⟩
      receive := fun _ _ => ok (none, ())
      release := fun _ => ok ()
      transmit := fun _ _ _ => ok (none, fun _ => ())
      send := fun _ => ok () }
  obtain ⟨s, made, mtu⟩ := standard_bare_ip_interface_constructor driver () false sources ports now rfl
  exact ⟨driver, s, rfl, made, mtu⟩

#print axioms standard_interface_constructor
#print axioms standard_bare_ip_interface_constructor
#print axioms standard_ethernet_interface_constructor
#print axioms standard_bare_ip_interface_witness

end StackGlue.Poll
