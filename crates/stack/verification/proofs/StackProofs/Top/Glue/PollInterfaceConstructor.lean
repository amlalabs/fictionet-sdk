import StackProofs.Acceptance.OnMemory
import CodecMeaning
import LinkLayer.Effect.StationAllowed
import LinkLayer.Top.StationAddressRead
import StackProofs.Lemmas.HeldMtu
import StackProofs.Top.Glue.PollStackConstructor
import StackProofs.Top.Glue.PollReceivePrep

/-! # When `InterfaceOf::new` makes an interface

`InterfaceOf::new` on a device that answers its capabilities, at any starting
time: it always answers, leaves the device as it was, and makes an interface
exactly when the device and the hardware address suit each other and the memory of the
link and of IP suits the MTU. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

open StackDifftest (ArenasSuit heldMtu)

private theorem ports_into_stream (ports : fictionet_core.entropy.PortSource) :
    ∃ stream, ports.into_stream = ok stream := by
  obtain ⟨stream, run, _, _⟩ := EntropyProofs.with_generator_spec _ EntropySpec.Generator.chacha20 ()
    EntropyProofs.chacha20_computes ports.seed
  exact ⟨stream, by unfold fictionet_core.entropy.PortSource.into_stream; rw [EntropyProofs.new_spec]; exact run⟩

/-- The IP MTU of a device: what its frames hold, on Ethernet past the 14-octet header. -/
def deviceMtu (caps : device.DeviceCapabilities) : Nat :=
  match caps.medium with
  | .Ethernet => caps.max_transmission_unit.val - 14
  | .Ip => caps.max_transmission_unit.val

/-- The IP MTU the interface uses: the device's, up to the longest packet asked for. -/
def usedMtu (packetBytes : Usize) (caps : device.DeviceCapabilities) : Nat :=
  heldMtu (deviceMtu caps) packetBytes.val

/-- The device and the hardware address suit each other. -/
structure DeviceSuits (caps : device.DeviceCapabilities) (address : Option (Array U8 6#usize)) :
    Prop where
  /-- RFC 894: on an Ethernet, IP datagrams go in Ethernet frames, so the station has an address. -/
  addressed : caps.medium = .Ethernet → address.isSome
  /-- RFC 791 section 3.2: every link carries 68 octets. -/
  mtu : 68 ≤ deviceMtu caps
  station : caps.medium = .Ethernet → ∀ a, address = some a → LinkEffect.StationAddress a

/-- `link_of` picks a link unless an Ethernet device comes with no address. -/
theorem link_of_answers (caps : device.DeviceCapabilities) (address : Option (Array U8 6#usize)) :
    ∃ linked, iface.link_of caps address = ok linked ∧
      (linked.isSome ↔ (caps.medium = .Ethernet → address.isSome)) ∧
      ∀ medium mac mtu, linked = some (medium, mac, mtu) → mtu.val = deviceMtu caps ∧
        (LinkEffect.isInvalidEthAddress medium mac = false ↔
          (caps.medium = .Ethernet → ∀ a, address = some a → LinkEffect.StationAddress a)) := by
  unfold iface.link_of deviceMtu
  cases on : caps.medium <;> cases address
  case Ethernet.none => exact ⟨none, rfl, by simp, fun _ _ _ no => nomatch no⟩
  case Ethernet.some a =>
    refine ⟨_, by simp only [lift, Std.bind_ok]; rfl, by simp, ?_⟩
    rintro _ _ _ ⟨⟩
    refine ⟨?_, by rw [LinkEffect.station_address_iff]; simp⟩
    rw [CodecMeaning.usize_sat_sub_val]
    unfold fictionet_layer_link.HEADER
    rfl
  all_goals
    refine ⟨_, rfl, by simp, ?_⟩
    rintro _ _ _ ⟨⟩
    exact ⟨rfl, by simp [LinkEffect.isInvalidEthAddress]⟩

/-- The medium and the station `link_of` picks: Ethernet with the address given, or bare IP and no station. -/
theorem link_of_picks {caps : device.DeviceCapabilities} {address : Option (Array U8 6#usize)}
    {medium : fictionet_layer_link.Medium} {mac : Array U8 6#usize} {mtu : Usize}
    (run : iface.link_of caps address = ok (some (medium, mac, mtu))) :
    medium = (match caps.medium, address with | .Ethernet, some _ => .Ethernet | _, _ => .Ip) ∧
      mac = (match caps.medium, address with | .Ethernet, some a => a | _, _ => Array.repeat 6#usize 0#u8) := by
  unfold iface.link_of at run
  cases on : caps.medium <;> cases address <;>
    simp only [on, lift, Std.bind_ok, ok.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at run <;>
    exact ⟨run.1.symm, run.2.1.symm⟩

/-- A link is picked on an Ethernet device only with an address. -/
theorem link_of_addressed {caps : device.DeviceCapabilities} {address : Option (Array U8 6#usize)}
    {link : fictionet_layer_link.Medium × Array U8 6#usize × Usize} (run : iface.link_of caps address = ok (some link)) :
    caps.medium = .Ethernet → address.isSome := by
  obtain ⟨_, run', addressed, _⟩ := link_of_answers caps address
  cases Library.ok_inj (run.symm.trans run')
  exact addressed.mp rfl

/-- `takes_device` always answers: whether the device and the hardware address suit each other. -/
theorem takes_device_answers (caps : device.DeviceCapabilities) (address : Option (Array U8 6#usize)) :
    ∃ takes, iface.takes_device caps address = ok takes ∧ (takes ↔ DeviceSuits caps address) := by
  obtain ⟨linked, linkRun, isLinked, reads⟩ := link_of_answers caps address
  unfold iface.takes_device
  rw [linkRun, Std.bind_ok]
  obtain _ | ⟨medium, mac, mtu⟩ := linked
  · exact ⟨false, rfl, ⟨fun is => absurd is (by simp), fun suits => isLinked.mpr suits.addressed⟩⟩
  obtain ⟨mtuVal, station⟩ := reads _ _ _ rfl
  have least : (UScalar.cast .Usize fictionet_layer_link.MIN_DEVICE_MTU : Usize).val = 68 := by
    rw [U32.cast_Usize_val_eq]; decide +kernel
  simp only [Std.uncurry, LinkEffect.station_allowed_spec, lift, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  have low : mtu ≥ (UScalar.cast .Usize fictionet_layer_link.MIN_DEVICE_MTU : Usize) ↔ 68 ≤ deviceMtu caps := by
    rw [← mtuVal, ← least]; rfl
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, station, low]
  exact ⟨fun ⟨a, b⟩ => ⟨isLinked.mp rfl, b, a⟩, fun ⟨_, b, a⟩ => ⟨a, b⟩⟩

/-- `InterfaceOf::new` always answers and leaves the device as it was. It makes an interface exactly when the
device and the hardware address suit each other, packets of 68 octets at least are asked for, the link has room on its
memory and IP's suits the MTU, whatever the starting time; the interface starts at that time, at the device's IP MTU up
to the packets asked for. -/
theorem interface_new_answers {D : Type} {driver : device.Device D} {dev : D} {caps : device.DeviceCapabilities}
    (arenas : lm.Arenas) (ipArenas : im.Arenas) (packetBytes : Usize) (capable : driver.capabilities dev = ok caps) (address : Option (Array U8 6#usize))
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : time.Instant) :
    ∃ made, iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now = ok (made, dev) ∧
      (made.isSome ↔ StackEffect.LinkRoom arenas ∧ DeviceSuits caps address ∧ 68 ≤ packetBytes.val ∧
        ArenasSuit ipArenas (usedMtu packetBytes caps)) ∧
      ∀ s, made = some s → s.now = now ∧ s.cx.device_ip_mtu.val = usedMtu packetBytes caps := by
  obtain ⟨linked, linkRun, isLinked, reads⟩ := link_of_answers caps address
  unfold iface.InterfaceOf.new
  simp only [capable, linkRun, Std.bind_ok]
  obtain _ | ⟨medium, mac, mtu⟩ := linked
  · exact ⟨none, rfl, ⟨fun is => absurd is (by simp), fun suits => isLinked.mpr suits.2.1.addressed⟩,
      fun _ no => nomatch no⟩
  obtain ⟨mtuVal, station⟩ := reads _ _ _ rfl
  obtain ⟨clock, clockRun, _, _⟩ := micros_to_ms_spec now.micros
  have converted : iface.instant_to_ms now = ok clock := by
    unfold iface.instant_to_ms time.Instant.total_micros
    rw [Std.bind_ok]
    exact clockRun
  obtain ⟨used, usedRun, usedVal⟩ := StackDifftest.held_mtu_val mtu packetBytes
  rw [mtuVal, ← usedMtu] at usedVal
  obtain ⟨made, stackRun, stackMade⟩ := stack_new_answers arenas ipArenas medium mac used sources ipv4Ids clock
  obtain ⟨stream, streamed⟩ := ports_into_stream ports
  rw [station, usedVal] at stackMade
  have low : 68 ≤ usedMtu packetBytes caps ↔ 68 ≤ deviceMtu caps ∧ 68 ≤ packetBytes.val := by
    unfold usedMtu heldMtu
    omega
  replace stackMade : made.isSome ↔ StackEffect.LinkRoom arenas ∧ DeviceSuits caps address ∧ 68 ≤ packetBytes.val ∧
      ArenasSuit ipArenas (usedMtu packetBytes caps) := by
    rw [stackMade, low]
    exact and_congr_right fun _ => ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨isLinked.mp rfl, a, c⟩, b, d⟩,
      fun ⟨⟨_, a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  simp only [Std.uncurry, usedRun, converted, stackRun, Std.bind_ok]
  cases made with
  | none => exact ⟨none, rfl, stackMade, fun _ no => nomatch no⟩
  | some stack =>
    simp only [StackEffect.set_loopback_eq, lift, Std.bind_ok, streamed]
    refine ⟨some _, rfl, stackMade, ?_⟩
    rintro _ ⟨⟩
    have few : used.val ≤ 65535 := by
      rw [usedVal]
      exact (Nat.min_le_right ..).trans (Nat.min_le_right ..)
    refine ⟨rfl, ?_⟩
    change (UScalar.cast .U32 used : U32).val = _
    rw [UScalar.cast_val_eq, ← usedVal]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

/-- An interface `InterfaceOf::new` made: the device answered its capabilities and stayed as it was, and the
interface is one `interface_new_answers` describes. -/
theorem interface_new_some {D : Type} {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {driver : device.Device D} {dev dev' : D}
    {address : Option (Array U8 6#usize)} {sources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {now : time.Instant} {s : ifaceOn! lm im}
    (run : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    StackEffect.LinkRoom arenas ∧ (∃ mtu, ArenasSuit ipArenas mtu) ∧
    ∃ caps, driver.capabilities dev = ok caps ∧ DeviceSuits caps address ∧ dev' = dev ∧ s.now = now ∧
      s.cx.device_ip_mtu.val = usedMtu packetBytes caps := by
  obtain ⟨caps, capable, _⟩ : ∃ caps, driver.capabilities dev = ok caps ∧ True := by
    unfold iface.InterfaceOf.new at run
    obtain ⟨caps, capable, _⟩ := Library.bind_ok_inv run
    exact ⟨caps, capable, trivial⟩
  obtain ⟨made, run', suits, reads⟩ := interface_new_answers arenas ipArenas packetBytes capable address sources ports ipv4Ids now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans run')
  obtain ⟨starts, mtu⟩ := reads s rfl
  exact ⟨(suits.mp rfl).1, ⟨_, (suits.mp rfl).2.2.2⟩, caps, capable, (suits.mp rfl).2.1, rfl, starts, mtu⟩

/-- Successful device capability readback and a valid 1500-byte link
configuration give an actual public interface on memory for packets of 1500 octets. -/
theorem standard_interface_constructor (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    {D : Type} (driver : device.Device D) (dev : D)
    (address : Option (Array U8 6#usize)) (sources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : time.Instant)
    {caps : device.DeviceCapabilities} {medium : fictionet_layer_link.Medium} {mac : Array U8 6#usize}
    (capabilities : driver.capabilities dev = ok caps)
    (linkConfig : iface.link_of caps address = ok (some (medium, mac, 1500#usize)))
    (valid : LinkEffect.isInvalidEthAddress medium mac = false) :
    ∃ (s : ifaceOn! lm im), iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids 1500#usize dev now = ok (some s, dev) ∧
      s.cx.device_ip_mtu = 1500#u32 := by
  obtain ⟨_, linked, isLinked, reads⟩ := link_of_answers caps address
  cases Library.ok_inj (linkConfig.symm.trans linked)
  obtain ⟨mtu, station⟩ := reads _ _ _ rfl
  replace mtu : deviceMtu caps = 1500 := mtu.symm
  have used : usedMtu 1500#usize caps = 1500 := by
    unfold usedMtu heldMtu
    rw [mtu]
    decide
  obtain ⟨made, run, suits, reads⟩ :=
    interface_new_answers arenas ipArenas 1500#usize capabilities address sources ports ipv4Ids now
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (suits.mpr
    ⟨room, ⟨isLinked.mp rfl, by omega, station.mp valid⟩, by decide, by rw [used]; exact ipRoom⟩)
  exact ⟨s, run, UScalar.eq_of_val_eq ((reads s rfl).2.trans used)⟩

/-- Standard bare-IP capability values provide a public constructor witness
for either storage family, which is chosen when constructing sockets. -/
theorem standard_bare_ip_interface_constructor (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    {D : Type} (driver : device.Device D) (dev : D) (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : time.Instant)
    (capabilities : driver.capabilities dev = ok ⟨.Ip, 1500#usize, loopback⟩) :
    ∃ (s : ifaceOn! lm im), iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas none sources ports ipv4Ids 1500#usize dev now = ok (some s, dev) ∧
      s.cx.device_ip_mtu = 1500#u32 :=
  standard_interface_constructor room ipRoom driver dev none sources ports ipv4Ids now capabilities rfl rfl

/-- Standard Ethernet capability values provide the same public constructor
witness when given an accepted hardware address. -/
theorem standard_ethernet_interface_constructor (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    {D : Type} (driver : device.Device D) (dev : D) (loopback : Bool) (mac : Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : time.Instant)
    (capabilities : driver.capabilities dev = ok ⟨.Ethernet, 1514#usize, loopback⟩)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet mac = false) :
    ∃ (s : ifaceOn! lm im), iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas (some mac) sources ports ipv4Ids 1500#usize dev now = ok (some s, dev) ∧
      s.cx.device_ip_mtu = 1500#u32 := by
  apply standard_interface_constructor room ipRoom driver dev (some mac) sources ports ipv4Ids now capabilities _ valid
  have subtract : core.num.Usize.saturating_sub 1514#usize fictionet_layer_link.HEADER = 1500#usize := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.usize_sat_sub_val]
    unfold fictionet_layer_link.HEADER
    rfl
  simp [iface.link_of, lift, Std.bind_ok, subtract]

/-- A device that reports the standard bare-IP capabilities gives a
constructive instance of the public interface constructor. -/
theorem standard_bare_ip_interface_witness (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : time.Instant) :
    ∃ (driver : device.Device Unit) (s : ifaceOn! lm im),
      driver.capabilities () = ok ⟨.Ip, 1500#usize, false⟩ ∧
      iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas none sources ports ipv4Ids 1500#usize () now = ok (some s, ()) ∧
      s.cx.device_ip_mtu = 1500#u32 := by
  let driver : device.Device Unit :=
    { capabilities := fun _ => ok ⟨.Ip, 1500#usize, false⟩
      receive := fun _ _ => ok (none, ())
      release := fun _ => ok ()
      transmit := fun _ _ _ => ok (none, fun _ => ())
      send := fun _ => ok () }
  obtain ⟨s, made, mtu⟩ := standard_bare_ip_interface_constructor room ipRoom driver () false sources ports ipv4Ids now rfl
  exact ⟨driver, s, rfl, made, mtu⟩

end StackGlue.Poll
