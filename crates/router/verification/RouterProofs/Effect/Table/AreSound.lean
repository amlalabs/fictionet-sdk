import FictionetRouter.Groups.table_are_sound_loop
import CoreProofs.Lemmas.Loop.For
import CidrFacts
import Library

/-! # Effect of `table::are_sound`

This is the only file that unfolds `table.are_sound_loop` and `table.are_sound`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Table

/-- `table::are_sound_loop` always terminates whenever `kinds.same_family`,
`kinds.is_unicast`, and `kinds.is_group` are total. -/
theorem are_sound_loop_ok
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (ports at_ : Usize)
    (hSame : ∀ a b, ∃ r : Bool, kinds.same_family a b = ok r)
    (hUni : ∀ a, ∃ r : Bool, kinds.is_unicast a = ok r)
    (hGrp : ∀ a, ∃ r : Bool, kinds.is_group a = ok r) :
    ∃ res : core.result.Result Unit fictionet_router.Error, table.are_sound_loop routes ports at_ = ok res := by
  generalize hk : routes.length - at_.val = k
  induction k generalizing at_ with
  | zero =>
    have hge : ¬ (at_ < Slice.len routes) := by
      show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; omega
    refine ⟨.Ok (), ?_⟩
    rw [table.are_sound_loop]
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : at_.val < routes.length := by omega
    have hlt_s : at_ < Slice.len routes := by
      show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt_len
    obtain ⟨⟨port, route⟩, hidx, _⟩ :=
      Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt_len)
    rw [table.are_sound_loop]
    simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair]
    by_cases hge : port ≥ ports
    · exact ⟨.Err .NoPort, by simp only [hge, ↓reduceIte]⟩
    · simp only [hge, ↓reduceIte]
      obtain ⟨b, hb⟩ := hSame route.cidr.address route.via_router
      obtain ⟨b1, hb1⟩ := hUni route.via_router
      obtain ⟨b2, hb2⟩ := hGrp route.cidr.address
      rw [CidrFacts.address_eq, bind_ok, hb, bind_ok, hb1, bind_ok, hb2, bind_ok]
      by_cases hbad : (¬ b) || (¬ (b1 || b2))
      · exact ⟨.Err .Address, by simp only [hbad, ↓reduceIte]⟩
      · simp only [hbad]
        obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len routes) (by
          rw [Slice.len_val]; exact hlt_len)
        obtain ⟨res, hrec⟩ := ih at1 (by omega)
        exact ⟨res, by rw [hat1, bind_ok]; exact hrec⟩

/-- `table::are_sound` always returns `Ok ()` or `Err _`. -/
theorem are_sound_ok
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (ports : Usize)
    (hSame : ∀ a b, ∃ r : Bool, kinds.same_family a b = ok r)
    (hUni : ∀ a, ∃ r : Bool, kinds.is_unicast a = ok r)
    (hGrp : ∀ a, ∃ r : Bool, kinds.is_group a = ok r) :
    ∃ res : core.result.Result Unit fictionet_router.Error, table.are_sound routes ports = ok res :=
  are_sound_loop_ok routes ports 0#usize hSame hUni hGrp

end RouterProofs.Table
