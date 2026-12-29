import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_InterfaceOf_new
import Library

/-! # The steps of `InterfaceOf::new` when it makes an interface -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackEffect

variable {R MB : Usize}

/-- `InterfaceOf::new` makes an interface exactly when the device tells what it can do, a link is picked for it
and the stack is made on that link. The interface holds that stack with the device's loopback setting, at the
time given, with no address, and the device is as it was. -/
theorem iface_new_some_iff {D : Type} {driver : device.Device D} {arenas : lm.Arenas} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : ifaceOn! lm R MB} :
    iface.InterfaceOf.new R MB lm.mem driver arenas address sources ports ipv4Ids dev now = ok (some s, dev') ↔
      ∃ caps medium mac mtu most used clock stack looped stream,
        driver.capabilities dev = ok caps ∧ iface.link_of caps address = ok (some (medium, mac, mtu)) ∧
        arena_mtu R MB = ok most ∧ (if mtu < most then ok mtu else ok most) = ok used ∧
        iface.instant_to_ms now = ok clock ∧
        Stack.new R MB lm.mem arenas medium mac used sources ipv4Ids clock = ok (some stack) ∧
        Stack.set_loopback lm.mem stack caps.loopback = ok looped ∧ ports.into_stream = ok stream ∧
        s = { now, changed := false, stack := looped
              cx := { addressing := iface.Addressing.NONE, device_ip_mtu := UScalar.cast .U32 used, ports := stream
                      given_addrs := fictionet_layer_ip.given.GivenAddrs.NONE
                      given_routes := fictionet_layer_ip.given.GivenRoutes.NONE } } ∧
        dev' = dev := by
  unfold iface.InterfaceOf.new
  constructor
  · intro ran
    obtain ⟨caps, capable, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_ | ⟨medium, mac, mtu⟩, linked, ran⟩ := Library.bind_ok_inv ran
    · cases (Prod.mk.inj (Library.ok_inj ran)).1
    obtain ⟨used, held, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨most, arena, uses⟩ := Library.bind_ok_inv held
    obtain ⟨clock, timed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_ | stack, made, ran⟩ := Library.bind_ok_inv ran
    · cases (Prod.mk.inj (Library.ok_inj ran)).1
    obtain ⟨looped, loop, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, cast, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj cast
    obtain ⟨stream, streamed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨whole, same⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨caps, medium, mac, mtu, most, used, clock, stack, looped, stream, capable, linked, arena, uses, timed, made,
      loop, streamed, (Option.some.inj whole).symm, same.symm⟩
  · rintro ⟨caps, medium, mac, mtu, most, used, clock, stack, looped, stream, capable, linked, arena, uses, timed, made,
      loop, streamed, rfl, rfl⟩
    simp only [capable, linked, iface.held_mtu, arena, uses, timed, made, loop, streamed, Std.bind_ok, Std.uncurry, lift]

#print axioms iface_new_some_iff

end StackEffect
