import StackProofs.Acceptance.OnMemory
import FictionetStackCounted.Stack_configure_loop0
import StackWork.Loops.AddressScan
import StackWork.Loops.AddressWork
import LinkWork.AddressCalls
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.Address4

/-! # Cost composition of IPv4 configuration -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

theorem Stack.configure_loop1_work {R MB : Usize}
    (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (host : AddressHost R MB) (link : lm.State) (kept : Usize) (broadcasts : Array U32 4#usize)
    (broadcastCount at_ : Usize) (places addWork requestWork : Nat)
    (addCost : ∀ (host : AddressHost R MB) (cidr : fictionet_layer_ip.Cidr4),
      Bounded (fictionet_layer_ip.Counted.Host.add4 (ipMem R MB) host cidr) addWork)
    (requestCost : ∀ (link : lm.State) (address : U32), link.neighbours.val.length = places → Bounded
      (fictionet_layer_link.Counted.Link.address4 lm.mem link
        (fictionet_interface_packets.Address4Request.Install address)) requestWork)
    (size : link.neighbours.val.length = places) :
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
      rw [Counted.mul_step (1 + addWork + fictionet_layer_ip.Counted.mask4.cost + (2 + limit.val) + 6 + requestWork)
          hnxtv (by scalar_tac : at_.val < limit.val),
        show ∀ rest, rest + (1 + addWork + fictionet_layer_ip.Counted.mask4.cost + (2 + limit.val) + 6 + requestWork) =
          1 + (addWork + (fictionet_layer_ip.Counted.mask4.cost + ((2 + limit.val) + (6 + (requestWork + rest)))))
          from fun _ => by omega]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro cidr _
      apply Bounded.bind (addCost host cidr)
      rintro ⟨added, host1⟩
      apply Bounded.bind (K₁ := fictionet_layer_ip.Counted.mask4.cost) (by bound_done_split)
      rintro ⟨host2, broadcasts1, broadcastCount1, cidr1⟩
      apply Bounded.bind ((contains_addr4_work addrs at_ cidr1.address).mono (by scalar_tac))
      intro named
      apply Bounded.bind (fictionet_layer_link.Counted.Link.place4_configured_work link cidr1.address)
      intro place
      apply Bounded.bind_dep (K₁ := requestWork)
        (Bounded.ite_same (fun _ => requestCost link cidr1.address size) (fun _ => Bounded.pure_le _ _))
      intro next c run
      have size1 : next.neighbours.val.length = places := by
        split at run
        · rw [LinkAddress4.address4_frame lm.mem
            ((fictionet_layer_link.Counted.Link.address4.erase lm.mem link _ next).mpr ⟨c, run⟩)]
          exact size
        · rw [(run_pure_value_ok run).1]
          exact size
      apply Bounded.bind_lift
      intro index read
      cases Library.ok_inj (hnxt.symm.trans read)
      exact ih _ (by scalar_tac) host2 next broadcasts1 broadcastCount1 nxt size1 rfl
    · bound_done

end fictionet_stack.Counted
