import StackWork.Loops.ConfigureFour
import IpWork.BuildAddrs
import Library
import LinkWork.AddressCalls

/-! # Cost composition of IPv4 configuration -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

theorem configured_add4_work {R MB : Usize} (host : AddressHost R MB) (cidr : fictionet_layer_ip.Cidr4) :
    Bounded (fictionet_layer_ip.Counted.Host.add4 (ipMem R MB) host cidr) 43 := by
  apply fictionet_layer_ip.Counted.Host.add4.work (ipMem R MB) host cidr 4
  intro s back run
  change Array.Insts.CoreConvertAsMutSlice.as_mut host.v4 = ok (s, back) at run
  rw [array_as_mut_eq] at run
  have eq := (Library.ok_pair_inj run).1
  subst s
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, host.v4.property]
  decide

theorem Stack.configure_loop1_configured_work {R MB : Usize}
    (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (host : AddressHost R MB) (link : ArrayLink) (kept : Usize) (broadcasts : Array U32 4#usize)
    (broadcastCount at_ : Usize) (requestWork : Nat)
    (requestCost : ∀ (link : ArrayLink) (address : U32), Bounded
      (fictionet_layer_link.Counted.Link.address4 Mem link
        (fictionet_interface_packets.Address4Request.Install address)) requestWork) :
    Bounded (Stack.configure_loop1 addrs limit host link kept broadcasts broadcastCount at_)
      ((limit.val - at_.val) *
        (1 + 43 + fictionet_layer_ip.Counted.mask4.cost + (2 + limit.val) + 6 + requestWork)) :=
  Stack.configure_loop1_work addrs limit host link kept broadcasts broadcastCount at_ 43 requestWork
    configured_add4_work requestCost

theorem Stack.configure_loop1_fixed_work {R MB : Usize}
    (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (host : AddressHost R MB) (link : ArrayLink) (kept : Usize) (broadcasts : Array U32 4#usize)
    (broadcastCount at_ : Usize) :
    Bounded (Stack.configure_loop1 addrs limit host link kept broadcasts broadcastCount at_)
      ((limit.val - at_.val) *
        (1 + 43 + fictionet_layer_ip.Counted.mask4.cost + (2 + limit.val) + 6 +
          (8 + (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
            8 * (2 + fictionet_layer_link.Counted.pending.cost + fictionet_layer_link.Counted.spaced_from.cost +
              fictionet_layer_link.Counted.Link.ready_at.cost)))))) :=
  Stack.configure_loop1_configured_work addrs limit host link kept broadcasts broadcastCount at_
    (8 + (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
      8 * (2 + fictionet_layer_link.Counted.pending.cost + fictionet_layer_link.Counted.spaced_from.cost +
        fictionet_layer_link.Counted.Link.ready_at.cost))))
    fictionet_layer_link.Counted.Link.install4_configured_work

end fictionet_stack.Counted
