import StackProofs.Acceptance.OnMemory
import FictionetStackCounted.next_config_gen
import FictionetStackCounted.Stack_all_addresses_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of the stack's address table traversals -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

abbrev AddressHost (im : IpMemory) := fictionet_layer_ip.Host im.M
    (Array fictionet_layer_ip.Cidr4 4#usize) (Array fictionet_layer_ip.Cidr6 4#usize)
    (Array fictionet_layer_ip.routes.Route4 8#usize) (Array fictionet_layer_ip.routes.Route6 8#usize)
    (Array fictionet_layer_ip.reasm.Slot 4#usize) im.Reassembly
    im.Messages im.MessageBytes
    (Array fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6 61#usize)

theorem Stack.all_addresses_loop_rounds_le {im : IpMemory} (host : AddressHost im)
    (v4 : Array U32 4#usize) (v6 : Array U128 4#usize) (at_ : Usize) :
    Bounded (Stack.all_addresses_loop lm.mem im.mem host v4 v6 at_)
      (3 * (fictionet_layer_udp.memory.ADDRESSES.val - at_.val)) := by
  generalize hk : fictionet_layer_udp.memory.ADDRESSES.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing v4 v6 at_ with
  | _ k ih =>
    subst hk
    rw [Stack.all_addresses_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_
        fictionet_layer_udp.memory.ADDRESSES (by scalar_tac)
      have IH : ∀ v4 v6, Bounded (Stack.all_addresses_loop lm.mem im.mem host v4 v6 nxt)
          (3 * (fictionet_layer_udp.memory.ADDRESSES.val - nxt.val)) :=
        fun v4 v6 => ih _ (by scalar_tac) v4 v6 nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Stack.all_addresses_work {im : IpMemory} (self : stackOn! lm im) :
    Bounded (Stack.all_addresses lm.mem im.mem self) 14 := by
  unfold Stack.all_addresses fictionet_layer_ip.Counted.Ip.any_ip
  have loop := Stack.all_addresses_loop_rounds_le (lm := lm) self.ip.host
    (Array.repeat 4#usize 0#u32) (Array.repeat 4#usize 0#u128) 0#usize
  have cost : fictionet_layer_udp.memory.ADDRESSES.val - (0#usize).val = 4 := by unfold fictionet_layer_udp.memory.ADDRESSES; scalar_tac
  rw [cost] at loop
  bound_done

end fictionet_stack.Counted
