import StackProofs.Acceptance.OnMemory
import FictionetStackCounted.Stack_configure_loop0
import StackWork.Loops.AddressScan
import StackWork.Loops.AddressWork
import LinkWork.AddressCalls
import LinkLayer.Inv.State.Memory

/-! # Cost composition of IPv4 configuration -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

theorem Stack.configure_loop1_work {R MB : Usize}
    (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (host : AddressHost R MB) (link : lm.State) (kept : Usize) (broadcasts : Array U32 4#usize)
    (broadcastCount at_ : Usize) (addWork requestWork : Nat)
    (addCost : ∀ (host : AddressHost R MB) (cidr : fictionet_layer_ip.Cidr4),
      Bounded (fictionet_layer_ip.Counted.Host.add4 (ipMem R MB) host cidr) addWork)
    (requestCost : ∀ (link : lm.State) (address : U32), Bounded
      (fictionet_layer_link.Counted.Link.address4 lm.mem link
        (fictionet_interface_packets.Address4Request.Install address)) requestWork) :
    Bounded (Stack.configure_loop1 lm.mem addrs limit host link kept broadcasts broadcastCount at_)
      ((limit.val - at_.val) *
        (1 + addWork + fictionet_layer_ip.Counted.mask4.cost + (2 + limit.val) + 6 + requestWork)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing host link broadcasts broadcastCount at_ with
  | _ k ih =>
    subst hk
    rw [Stack.configure_loop1]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ host link broadcasts broadcastCount,
          Bounded (Stack.configure_loop1 lm.mem addrs limit host link kept broadcasts broadcastCount nxt)
            ((limit.val - nxt.val) *
              (1 + addWork + fictionet_layer_ip.Counted.mask4.cost + (2 + limit.val) + 6 + requestWork)) :=
        fun host link broadcasts broadcastCount =>
          ih _ (by scalar_tac) host link broadcasts broadcastCount nxt rfl
      have scan : ∀ address, Bounded (contains_addr4 addrs at_ address) (2 + limit.val) :=
        fun address => (contains_addr4_work addrs at_ address).mono (by scalar_tac)
      have place := fun address => fictionet_layer_link.Counted.Link.place4_configured_work link address
      clear ih
      have remaining : limit.val - at_.val = (limit.val - nxt.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      bound_done_split
    · bound_done

end fictionet_stack.Counted
