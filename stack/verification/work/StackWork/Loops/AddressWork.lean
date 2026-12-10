import FictionetStackCounted.rotl64
import FictionetStackCounted.select_source4_loop
import FictionetStackCounted.Stack_all_addresses_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of the stack's address table traversals -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

theorem addresses_hash_loop_rounds_le
    (v4 : Array U32 4#usize) (v6 : Array U128 4#usize) (h : U64) (at_ : Usize) :
    Bounded (addresses_hash_loop v4 v6 h at_)
      ((fictionet_layer_udp.memory.ADDRESSES.val - at_.val) * 4) := by
  generalize hk : fictionet_layer_udp.memory.ADDRESSES.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing h at_ with
  | _ k ih =>
    subst hk
    rw [addresses_hash_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_
        fictionet_layer_udp.memory.ADDRESSES (by scalar_tac)
      have IH : ∀ h, Bounded (addresses_hash_loop v4 v6 h nxt)
          ((fictionet_layer_udp.memory.ADDRESSES.val - nxt.val) * 4) :=
        fun h => ih _ (by scalar_tac) h nxt rfl
      clear ih
      bound_done
    · bound_done

theorem select_source4_loop_rounds_le (addrs : Slice fictionet_layer_ip.Cidr4)
    (destination : U32) (limit : Usize) (hasFirst : Bool) (first : U32)
    (hasMatch : Bool) (matched : U32) (at_ : Usize) :
    Bounded (select_source4_loop addrs destination limit hasFirst first hasMatch matched at_)
      ((limit.val - at_.val) * 2) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing hasFirst first hasMatch matched at_ with
  | _ k ih =>
    subst hk
    rw [select_source4_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ hasFirst first hasMatch matched,
          Bounded (select_source4_loop addrs destination limit hasFirst first hasMatch matched nxt)
            ((limit.val - nxt.val) * 2) :=
        fun hasFirst first hasMatch matched =>
          ih _ (by scalar_tac) hasFirst first hasMatch matched nxt rfl
      clear ih
      bound_done
    · bound_done

abbrev AddressHost := fictionet_layer_ip.Host fictionet_stack.IpArena
    (Array fictionet_layer_ip.Cidr4 4#usize) (Array fictionet_layer_ip.Cidr6 4#usize)
    (Array fictionet_layer_ip.routes.Route4 8#usize) (Array fictionet_layer_ip.routes.Route6 8#usize)
    (Array fictionet_layer_ip.reasm.Slot 4#usize) (Array U8 7280#usize)
    (Array fictionet_layer_ip.icmp.Message 2#usize) (Array U8 3000#usize)
    (Array fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6 61#usize)

theorem Stack.all_addresses_loop_rounds_le (host : AddressHost)
    (v4 : Array U32 4#usize) (v6 : Array U128 4#usize) (at_ : Usize) :
    Bounded (Stack.all_addresses_loop host v4 v6 at_)
      (fictionet_layer_udp.memory.ADDRESSES.val - at_.val) := by
  generalize hk : fictionet_layer_udp.memory.ADDRESSES.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing v4 v6 at_ with
  | _ k ih =>
    subst hk
    rw [Stack.all_addresses_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_
        fictionet_layer_udp.memory.ADDRESSES (by scalar_tac)
      have IH : ∀ v4 v6, Bounded (Stack.all_addresses_loop host v4 v6 nxt)
          (fictionet_layer_udp.memory.ADDRESSES.val - nxt.val) :=
        fun v4 v6 => ih _ (by scalar_tac) v4 v6 nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_stack.Counted
