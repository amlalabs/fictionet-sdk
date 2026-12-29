import StackProofs.Top.Accept.SourceHeldNow
import StackProofs.Top.Glue.PollAddressesHeld
import StackProofs.Top.Glue.PollAddressesListed
import UdpLayer.Top.BoundAddresses

/-! # An address the interface holds is one a bind may name

UDP's table has all the addresses of IP when it binds, and none that a host may hold is zero. -/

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
  obtain ⟨listed4, listed6⟩ := all_addresses_lists all
  obtain ⟨_, shown, value⟩ := here
  cases a with
  | V4 a =>
    obtain ⟨e, among, rfl⟩ := List.mem_map.mp (show _ ∈ (requested4 _).map _ from shown)
    have may := valid.valid e among
    have named : e.address = core.num.U32.from_be_bytes a := UScalar.eq_of_val_eq value
    rw [← table_four reached] at among
    refine listed4_held (by rw [four, Array.val_to_slice, ← named]; exact listed4 e among) fun zero => ?_
    exact may (.inr (.inl (by rw [named, zero]; rfl)))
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
    refine listed6_held (by
      rw [six, Array.val_to_slice, ← of_decide_eq_true equal]
      exact listed6 held (by rwa [Slice.from_val] at inside))
      fun zero => ?_
    exact may (.inr (.inl (by rw [named, zero]; decide)))

#print axioms listed_of_ipHas

end StackAccept
