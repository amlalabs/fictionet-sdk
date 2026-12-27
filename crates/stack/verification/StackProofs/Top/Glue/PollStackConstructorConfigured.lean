import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollStackConstructor
import StackProofs.Effect.SetLoopback

/-! # A new interface's stack was configured with no address, and the configuration was taken -/

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A configuration of no address is taken. -/
theorem stack_configure_empty_taken {before out : Stack R MB} {addrs4 : Std.Array Cidr4 8#usize}
    {addrs6 : Std.Array Cidr6 8#usize} {routing : given.Routing} {accepted : Bool}
    (returned : Stack.configure before addrs4 0#usize addrs6 0#usize routing = ok (accepted, out)) : accepted = true := by
  cases accepted with
  | true => rfl
  | false =>
    obtain ⟨_, _, _, _, _, len4, len6, prefix4, prefix6, invalid⟩ := stack_configure_native_refused returned
    cases Library.ok_inj (initial_address_count.symm.trans len4)
    cases Library.ok_inj (initial_address_count.symm.trans len6)
    cases Library.ok_inj ((empty_prefix _).symm.trans prefix4)
    cases Library.ok_inj ((empty_prefix _).symm.trans prefix6)
    cases Library.ok_inj (empty_addresses_valid.symm.trans invalid)

/-- A new interface's stack is one a configuration of no address gave, with IP's setting for a loopback device. Before it
the configuration has the count 1, and no lookup is put off. -/
theorem iface_new_configured {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : time.Instant} {s : iface.InterfaceOf R MB}
    (made : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    ∃ (before out : Stack R MB) (addrs4 : Std.Array Cidr4 8#usize) (addrs6 : Std.Array Cidr6 8#usize) (loopback : Bool),
      Stack.configure before addrs4 0#usize addrs6 0#usize given.Routing.NONE = ok (true, out) ∧
      before.config_gen = 1#u64 ∧ before.lookups = .Last ∧ s.stack = { out with ip := IpLayerBuild.withLoopback out.ip loopback } := by
  unfold iface.InterfaceOf.new at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _, _⟩, _, made⟩ := Library.bind_ok_inv made
  iterate 3 obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨stack, new, made⟩ := Library.bind_ok_inv made
  cases stack with
  | none => cases (Prod.mk.inj (Library.ok_inj made)).1
  | some stack =>
    obtain ⟨_, loop, made⟩ := Library.bind_ok_inv made
    iterate 2 obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Option.some.inj (Prod.mk.inj (Library.ok_inj made)).1
    rw [StackEffect.set_loopback_eq] at loop
    cases Library.ok_inj loop
    rw [StackEffect.new_eq] at new
    iterate 2 obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
    split at new
    · cases Library.ok_inj new
    obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
    obtain ⟨link, _, new⟩ := Library.bind_ok_inv new
    cases link with
    | none => cases Library.ok_inj new
    | some _ =>
      obtain ⟨ip, _, new⟩ := Library.bind_ok_inv new
      cases ip with
      | none => cases Library.ok_inj new
      | some _ =>
        obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
        obtain ⟨⟨_, _⟩, configure, new⟩ := Library.bind_ok_inv new
        cases Option.some.inj (Library.ok_inj new)
        obtain rfl := stack_configure_empty_taken configure
        exact ⟨_, _, _, _, _, configure, rfl, rfl, rfl⟩

#print axioms iface_new_configured

end StackGlue.Poll
