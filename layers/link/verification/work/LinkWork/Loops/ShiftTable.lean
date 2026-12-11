import FictionetLayerLinkCounted.discovery_Link_withdraw_own_loop
import CoreProofs.Lemmas.Loop.For

/-! # Bounds of shifting a finite address table -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.withdraw_own_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (t : Clause0_Own) (i : Std.Usize) («at» : Std.Usize) :
    Bounded (discovery.Link.withdraw_own_loop memoryMemoryInst t i «at»)
      ((i.val - «at».val) * 3) := by
  generalize hk : i.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t «at» with
  | _ k ih =>
    subst hk
    rw [discovery.Link.withdraw_own_loop]
    apply Bounded.bind_lift
    intro next hn
    have hv := Counted.uscalar_add_ok hn
    bound_ite
    · have IH : ∀ t, Bounded (discovery.Link.withdraw_own_loop memoryMemoryInst t i next)
          ((i.val - next.val) * 3) := fun t => ih _ (by scalar_tac) t next rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
