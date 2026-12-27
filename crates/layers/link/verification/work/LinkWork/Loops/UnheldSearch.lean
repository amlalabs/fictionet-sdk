import FictionetLayerLinkCounted.discovery_Link_note_ns_evicted
import FictionetLayerLinkCounted.unheld_Unheld_asked
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of the memory of neighbours that lost their entry -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

private theorem places_val : unheld.PLACES.val = 8 := by simp [unheld.PLACES]

private theorem unheld.Unheld.place_loop_rounds_le (self : unheld.Unheld) (address : U128) (at_ : Usize) :
    Bounded (unheld.Unheld.place_loop self address at_) (8 - at_.val) := by
  generalize hk : 8 - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    have places := places_val
    rw [unheld.Unheld.place_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ unheld.PLACES (by scalar_tac)
      have IH : Bounded (unheld.Unheld.place_loop self address nxt) (8 - nxt.val) := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

private theorem unheld.Unheld.oldest_loop_rounds_le (self : unheld.Unheld) (oldest at_ : Usize) :
    Bounded (unheld.Unheld.oldest_loop self oldest at_) ((8 - at_.val) * (1 + unheld.before.cost)) := by
  generalize hk : 8 - at_.val = k
  induction k using Nat.strong_induction_on generalizing oldest at_ with
  | _ k ih =>
    subst hk
    have places := places_val
    rw [unheld.Unheld.oldest_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ unheld.PLACES (by scalar_tac)
      have IH : ∀ oldest, Bounded (unheld.Unheld.oldest_loop self oldest nxt) ((8 - nxt.val) * (1 + unheld.before.cost)) :=
        fun oldest => ih _ (by scalar_tac) oldest nxt rfl
      rw [Counted.mul_step (n := 8) (1 + unheld.before.cost) hnxtv (by scalar_tac)]
      clear ih
      bound_done
    · bound_done

theorem unheld.Unheld.asked_work (self : unheld.Unheld) (address : U128) :
    Bounded (unheld.Unheld.asked self address) 10 := by
  have search := unheld.Unheld.place_loop_rounds_le self address 0#usize
  unfold unheld.Unheld.asked unheld.Unheld.place
  bound_walk
  all_goals omega

/-- Two searches of the eight places, and one time written. -/
noncomputable def noteWork : Nat := 12 + 9 * (1 + unheld.before.cost) + when_latest.cost

theorem discovery.Link.note_ns_evicted_work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (evicted : nd.Neighbour6) :
    Bounded (discovery.Link.note_ns_evicted memoryMemoryInst self evicted) noteWork := by
  have search := unheld.Unheld.place_loop_rounds_le self.nd.ns_unheld evicted.address 0#usize
  have oldest := unheld.Unheld.oldest_loop_rounds_le self.nd.ns_unheld 0#usize 1#usize
  unfold discovery.Link.note_ns_evicted unheld.Unheld.note unheld.Unheld.place unheld.Unheld.oldest noteWork
  bound_walk
  bound_prep
  all_goals omega

end fictionet_layer_link.Counted
