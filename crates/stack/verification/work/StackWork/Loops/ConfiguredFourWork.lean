import StackProofs.Acceptance.OnMemory
import StackWork.Loops.ConfigureFour
import IpWork.BuildAddrs
import Library
import LinkWork.AddressCalls

/-! # Cost composition of IPv4 configuration -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private abbrev ipMem (im : IpMemory) :=
  im.mem

theorem configured_add4_work {im : IpMemory} (host : AddressHost im) (cidr : fictionet_layer_ip.Cidr4) :
    Bounded (fictionet_layer_ip.Counted.Host.add4 (ipMem im) host cidr) 43 := by
  apply fictionet_layer_ip.Counted.Host.add4.work (ipMem im) host cidr 4
  intro s back run
  change Array.Insts.CoreConvertAsMutSlice.as_mut host.v4 = ok (s, back) at run
  rw [array_as_mut_eq] at run
  have eq := (Library.ok_pair_inj run).1
  subst s
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, host.v4.property]
  decide

theorem Stack.configure_loop1_fixed_work {im : IpMemory}
    (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (host : AddressHost im) (link : lm.State) (kept : Usize) (broadcasts : Array U32 4#usize)
    (broadcastCount at_ : Usize) :
    Bounded (Stack.configure_loop1 lm.mem im.mem addrs limit host link kept broadcasts broadcastCount at_)
      ((limit.val - at_.val) *
        (1 + 43 + fictionet_layer_ip.Counted.mask4.cost + (2 + limit.val) + 6 +
          (8 + fictionet_layer_link.Counted.Link.rearmWork link.neighbours.val.length))) :=
  Stack.configure_loop1_work addrs limit host link kept broadcasts broadcastCount at_ link.neighbours.val.length 43 _
    configured_add4_work
    (fun next address size => size ▸ fictionet_layer_link.Counted.Link.install4_configured_work next address) rfl

end fictionet_stack.Counted
