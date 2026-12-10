import FictionetStackCounted.Stack_configure_loop0
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # The address request traversal

The per-address request bound is supplied by the link layer. -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

theorem Stack.configure_loop2_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : ArrayLink) (at_ : Usize) (requestWork : Nat)
    (requestCost : ∀ (link : ArrayLink) (address : U128), Bounded
      (fictionet_layer_link.Counted.discovery.Link.request Mem link now
        (fictionet_interface_packets.AddressRequest.Install address false none none)) requestWork) :
    Bounded (Stack.configure_loop2 addrs now limit link at_)
      ((limit.val - at_.val) * (1 + requestWork)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing link at_ with
  | _ k ih =>
    subst hk
    rw [Stack.configure_loop2]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ link, Bounded (Stack.configure_loop2 addrs now limit link nxt)
          ((limit.val - nxt.val) * (1 + requestWork)) :=
        fun link => ih _ (by scalar_tac) link nxt rfl
      clear ih
      have remaining : limit.val - at_.val = (limit.val - nxt.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      bound_done
    · bound_done

end fictionet_stack.Counted
