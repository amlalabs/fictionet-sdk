import StackWork.Loops.ConfigureFour
import IpWork.BuildAddrs
import Library

/-! # Cost composition of IPv4 configuration -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev ipMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

theorem configured_add4_work (host : AddressHost) (cidr : fictionet_layer_ip.Cidr4) :
    Bounded (fictionet_layer_ip.Counted.Host.add4 ipMem host cidr) 43 := by
  apply fictionet_layer_ip.Counted.Host.add4.work ipMem host cidr 4
  intro s back run
  change Array.Insts.CoreConvertAsMutSlice.as_mut host.v4 = ok (s, back) at run
  rw [array_as_mut_eq] at run
  have eq := (Library.ok_pair_inj run).1
  subst s
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, host.v4.property]
  decide

theorem Stack.configure_loop1_configured_work
    (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (host : AddressHost) (link : ArrayLink) (broadcasts : Array U32 4#usize)
    (broadcastCount at_ : Usize) (requestWork : Nat)
    (requestCost : ∀ (link : ArrayLink) (address : U32), Bounded
      (fictionet_layer_link.Counted.Link.address4 Mem link
        (fictionet_interface_packets.Address4Request.Install address)) requestWork) :
    Bounded (Stack.configure_loop1 addrs limit host link broadcasts broadcastCount at_)
      ((limit.val - at_.val) *
        (1 + 43 + fictionet_layer_ip.Counted.mask4.cost + requestWork)) :=
  Stack.configure_loop1_work addrs limit host link broadcasts broadcastCount at_ 43 requestWork
    configured_add4_work requestCost

end fictionet_stack.Counted
