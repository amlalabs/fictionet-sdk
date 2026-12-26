import UdpLayer.Lemmas.Sim.Bind

/-! # The addresses a bind may name

`check_sources` leaves the list the host gave (`check_sources_keeps_addresses`), and an address on it that is not zero
is one of the host's (`listed4_held`, `listed6_held`), so a bind to it is not refused as `NotLocal`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

theorem check_sources_keeps_addresses {X M P R AD : Type} {mem : memory.Memory X M P R AD} {u u₁ : Udp X M P R AD}
    (run : Udp.check_sources mem u = ok u₁) : u₁.addresses = u.addresses := by
  unfold Udp.check_sources at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run; rfl

theorem listed4_held {c : Cfg} {a : Std.Array U8 4#usize} (listed : core.num.U32.from_be_bytes a ∈ c.addrs.v4.val)
    (nonzero : core.num.U32.from_be_bytes a ≠ 0#u32) : toAddress (.V4 a) ∈ hostAddressesOf c :=
  (mem_hostAddressesOf_v4 c a).mpr (.inr ⟨nonzero, .inl listed⟩)

theorem listed6_held {c : Cfg} {a : Std.Array U8 16#usize} (listed : core.num.U128.from_be_bytes a ∈ c.addrs.v6.val)
    (nonzero : core.num.U128.from_be_bytes a ≠ 0#u128) : toAddress (.V6 a) ∈ hostAddressesOf c :=
  (mem_hostAddressesOf_v6 c a).mpr (.inr ⟨nonzero, .inl listed⟩)

#print axioms check_sources_keeps_addresses
#print axioms listed4_held
#print axioms listed6_held

end UdpLayerTop
