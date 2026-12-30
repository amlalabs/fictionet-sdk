import UdpLayer.Effect.Source4Of
import UdpLayer.Lemmas.Sim.Bind

/-! # The addresses a bind may name

`check_sources` leaves the list the host gave (`check_sources_keeps_addresses`), and an address on it that is not zero
is one of the host's (`listed4_held`, `listed6_held`), so a bind to it is not refused as `NotLocal`. While the host takes
no other address (`any_ip`), it has only those and its sources (`held_named`), and the check finds a source on the list
when it was given none (`check_sources_finds`). -/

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

/-- The IPv4 source is the one given, or one on the list. -/
theorem check_sources_finds {X M P R AD : Type} {mem : memory.Memory X M P R AD} {u u₁ : Udp X M P R AD}
    {lists : UdpEffect.AddressLists} (run : Udp.check_sources mem u = ok u₁)
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses lists) :
    (u₁.source4 = u.source4 ∨ u₁.source4 ∈ lists.v4.val) ∧ u₁.source6 = u.source6 := by
  unfold Udp.check_sources at run
  obtain ⟨source, found, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain rfl := Library.ok_inj ((UdpEffect.source4_of_eq reads _).symm.trans found)
  refine ⟨?_, rfl⟩
  dsimp only [UdpEffect.source4Of]
  split
  · exact .inl rfl
  · rename_i zero
    cases first : lists.v4.val.find? UdpEffect.source4Test with
    | none => exact .inl (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr zero)).symm
    | some => exact .inr (List.mem_of_find?_eq_some first)

/-- An address of a host that takes no others is not zero, and is a source or on the list. -/
theorem held_named {c : Cfg} (off : c.addrs.any_ip = false) {a : fictionet_core.addresses.Address}
    (held : toAddress a ∈ hostAddressesOf c) : match a with
      | .V4 o => core.num.U32.from_be_bytes o ≠ 0#u32 ∧
          (core.num.U32.from_be_bytes o = c.s4 ∨ core.num.U32.from_be_bytes o ∈ c.addrs.v4.val)
      | .V6 o => core.num.U128.from_be_bytes o ≠ 0#u128 ∧
          (core.num.U128.from_be_bytes o = c.s6 ∨ core.num.U128.from_be_bytes o ∈ c.addrs.v6.val) := by
  cases a with
  | V4 o => have := (mem_hostAddressesOf_v4 c o).mp held; grind
  | V6 o => have := (mem_hostAddressesOf_v6 c o).mp held; grind

#print axioms check_sources_keeps_addresses
#print axioms check_sources_finds
#print axioms held_named
#print axioms listed4_held
#print axioms listed6_held

end UdpLayerTop
