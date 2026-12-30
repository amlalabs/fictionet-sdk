import StackProofs.Top.Accept.SourceHeldNow
import StackProofs.Top.Glue.PollAddressesHeld
import StackProofs.Top.Glue.PollAddressesListed
import StackProofs.Top.Glue.PollPublicUdpBindTable
import UdpLayer.Top.BoundAddresses

/-! # An address the interface holds is one a bind may name

UDP's table has all the addresses of IP when it binds, and none that a host may hold is zero. While `any_ip` is off it has
no others. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAcceptJoin UdpLayerSim UdpLayerRfc UdpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

theorem listed_of_ipHas (reached : PublicReached p state m) (valid : AddressesHeld state.ifaceState.cx)
    {list : StackEffect.StorageSliceVec.UdpAddresses} (all : Stack.all_addresses p.link.mem p.ip.mem state.ifaceState.stack = ok list)
    {c : Cfg} (four : c.addrs.v4 = list.v4.to_slice) (six : c.addrs.v6 = list.v6.to_slice)
    {a : addresses.Address} (here : HoldsNow state.ifaceState.cx.addressing a)
    (has : IpHas state.ifaceState.stack.ip a) : toAddress a ∈ hostAddressesOf c := by
  obtain ⟨listed4, listed6, -⟩ := all_addresses_lists all
  obtain ⟨_, shown, value⟩ := here
  cases a with
  | V4 a =>
    obtain ⟨e, among, rfl⟩ := List.mem_map.mp (show _ ∈ (requested4 _).map _ from shown)
    have may := valid.valid e among
    have named : e.address = core.num.U32.from_be_bytes a := UScalar.eq_of_val_eq value
    rw [← table_four reached] at among
    have nonzero : core.num.U32.from_be_bytes a ≠ 0#u32 := fun zero => may (.inr (.inl (by rw [named, zero]; rfl)))
    exact listed4_held (by rw [four, Array.val_to_slice]; exact (listed4 _ nonzero).mpr ⟨e, among, named⟩) nonzero
  | V6 a =>
    obtain ⟨e, among, rfl⟩ := List.mem_map.mp (show _ ∈ (requested6 _).map _ from shown)
    have may := valid.valid6 e among
    have named : e.address = core.num.U128.from_be_bytes a := UScalar.eq_of_val_eq value
    obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
    obtain ⟨table, read, fits, -⟩ := at_.inv.addr6
    obtain ⟨_, run, found⟩ := Library.ok_of_spec (IpLayerHost.holds6_spec (ipMem _) state.ifaceState.stack.ip.host
      table read fits (core.num.U128.from_be_bytes a))
    obtain rfl := Library.ok_inj (run.symm.trans has)
    obtain ⟨held, inside, equal⟩ := List.any_eq_true.mp found.symm
    cases Library.ok_inj read
    have nonzero : core.num.U128.from_be_bytes a ≠ 0#u128 := fun zero => may (.inr (.inl (by rw [named, zero]; decide)))
    exact listed6_held (by
      rw [six, Array.val_to_slice]
      exact (listed6 _ nonzero).mpr ⟨held, by rwa [Slice.from_val] at inside, of_decide_eq_true equal⟩) nonzero

/-- And while the host takes no other address, a bind may name only those of IP's tables. -/
theorem ipHas_of_listed (reached : PublicReached p state m) {read : p.Iface} {copied : p.UdpTable}
    (table : UdpBindTable state read copied) (off : state.ifaceState.stack.ip.host.config.any_ip = false) {c : Cfg}
    (config : SimConfig p.udp.fictionet_layer_udpmemoryMemoryInst c copied.udp.source4 copied.udp.source6
      copied.udp.size4_max copied.udp.size6_max copied.udp.addresses)
    {a : addresses.Address} (held : toAddress a ∈ hostAddressesOf c) : IpHas state.ifaceState.stack.ip a := by
  have reads := table.reads
  have four : c.addrs.v4 = read.stack.addresses.v4.to_slice := Library.ok_inj (config.addresses.ipv4.symm.trans reads.ipv4)
  have six : c.addrs.v6 = read.stack.addresses.v6.to_slice := Library.ok_inj (config.addresses.ipv6.symm.trans reads.ipv6)
  have any : c.addrs.any_ip = read.stack.addresses.any_ip := Library.ok_inj (config.addresses.any_ip.symm.trans reads.any_ip)
  obtain ⟨⟨sources, _, first, all, rfl⟩, copy⟩ := table
  obtain ⟨_, _, stored, checks, rfl⟩ := StackGlue.copy_to_udp_iff.1 copy
  obtain ⟨source4, source6⟩ := check_sources_finds checks (p.storage.setAddresses _ _ _ stored)
  simp only [Array.val_to_slice] at source4
  obtain ⟨listed4, listed6, takes⟩ := all_addresses_lists all
  obtain ⟨first4, first6⟩ := first_addresses_held first
  have named := held_named (any.trans (takes.trans off)) held
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
  cases a with
  | V4 a =>
    obtain ⟨nonzero, named⟩ := named
    have there : ∃ c ∈ state.ifaceState.stack.ip.host.v4.val.take state.ifaceState.stack.ip.host.v4_len.val,
        c.address = core.num.U32.from_be_bytes a := by
      rw [← config.source4, four, Array.val_to_slice] at named
      rcases named with is | among
      · rcases source4 with kept | among
        · rw [is.trans kept] at nonzero ⊢; exact first4 nonzero
        · rw [is] at nonzero ⊢; exact (listed4 _ nonzero).mp among
      · exact (listed4 _ nonzero).mp among
    obtain ⟨list, read, fits, -⟩ := at_.inv.addr4
    obtain ⟨has, run, is⟩ := Library.ok_of_spec (IpLayerHost.holds4_spec (ipMem _) state.ifaceState.stack.ip.host list
      read fits (core.num.U32.from_be_bytes a))
    cases Library.ok_inj read
    exact run.trans (congrArg ok (is.trans (List.any_eq_true.mpr (by simpa [Slice.from_val] using there))))
  | V6 a =>
    obtain ⟨nonzero, named⟩ := named
    have there : ∃ c ∈ state.ifaceState.stack.ip.host.v6.val.take state.ifaceState.stack.ip.host.v6_len.val,
        c.address = core.num.U128.from_be_bytes a := by
      rw [← config.source6, six, source6, Array.val_to_slice] at named
      rcases named with is | among
      · rw [is] at nonzero ⊢; exact first6 nonzero
      · exact (listed6 _ nonzero).mp among
    obtain ⟨list, read, fits, -⟩ := at_.inv.addr6
    obtain ⟨has, run, is⟩ := Library.ok_of_spec (IpLayerHost.holds6_spec (ipMem _) state.ifaceState.stack.ip.host list
      read fits (core.num.U128.from_be_bytes a))
    cases Library.ok_inj read
    exact run.trans (congrArg ok (is.trans (List.any_eq_true.mpr (by simpa [Slice.from_val] using there))))

#print axioms listed_of_ipHas
#print axioms ipHas_of_listed

end StackAccept
