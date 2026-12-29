module

public import CidrFacts
public import WireProofs.Lemmas.LookupBuild
import all FictionetWire.Groups.setup_Size_of_loop_body

@[expose] public section

/-! # Effect lemma for `Size::of`

`Size::of` counts the routes of each IP version and answers the nodes their
trees need.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core fictionet_core.addresses NetRouteFacts NetBasic NetLookupBuild

namespace NetSize

/-- The counts are the routes of each version before `at_`. -/
structure Counted (routes : Slice (Cidr × Usize)) (at_ : Nat) (v4 v6 : Usize) : Prop where
  v4 : v4.val = routesOf false ((routes.val.map specRoute).take at_)
  v6 : v6.val = routesOf true ((routes.val.map specRoute).take at_)

theorem of_loop_unfold (routes : Slice (Cidr × Usize)) (v4 v6 at_ : Usize) :
    fictionet_wire.setup.Size.of_loop routes v4 v6 at_ =
      Std.bind (fictionet_wire.setup.Size.of_loop.body routes v4 v6 at_) (fun r =>
        match r with
        | cont x => fictionet_wire.setup.Size.of_loop routes x.1 x.2.1 x.2.2
        | done x => ok x) := by
  unfold fictionet_wire.setup.Size.of_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b, c⟩ | x <;> rfl

theorem of_loop_spec (routes : Slice (Cidr × Usize)) :
    ∀ (n : Nat) (v4 v6 at_ : Usize), routes.val.length - at_.val = n →
      at_.val ≤ routes.val.length → Counted routes at_.val v4 v6 →
      fictionet_wire.setup.Size.of_loop routes v4 v6 at_ ⦃ r =>
        Counted routes routes.val.length r.1 r.2 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro v4 v6 at_ hn hle h
    rw [of_loop_unfold]
    simp only [fictionet_wire.setup.Size.of_loop.body]
    rw [iteF (by scalar_tac)]
    rw [show at_.val = routes.val.length by omega] at h
    simpa using h
  | succ n ih =>
    intro v4 v6 at_ hn hle h
    have hlt : at_.val < routes.val.length := by omega
    have hnext := fun six => routesOf_take_succ six routes.val at_.val hlt
    have fits := routes.property
    have few : ∀ six, routesOf six ((routes.val.map specRoute).take at_.val) ≤ at_.val :=
      fun six => (List.length_filter_le _ _).trans (by simp)
    have := few false
    have := few true
    have := h.v4
    have := h.v6
    rw [of_loop_unfold]
    simp only [fictionet_wire.setup.Size.of_loop.body]
    rw [iteT (by scalar_tac)]
    step as ⟨e, he⟩
    rw [← he] at hnext
    obtain ⟨p, port⟩ := e
    simp only [uncurry_apply_pair, CidrFacts.address_eq, bind_ok]
    cases hp : p.address <;>
      simp only [specRoute, hp, NetHeader.specAddress, Fam] at hnext <;>
      simp only <;> step as ⟨count, hcount⟩ <;> step as ⟨at1, hat1⟩ <;>
      exact ih _ _ at1 (by omega) (by omega)
        { v4 := by rw [hat1, hnext]; simp; omega
          v6 := by rw [hat1, hnext]; simp; omega }

/-- `Size::of` answers the nodes the trees of `routes` need: a root each,
and a node per bit of an address of its version for each route. -/
theorem size_of_spec (routes : Slice (Cidr × Usize))
    (h4 : 1 + 32 * routesOf false (routes.val.map specRoute) ≤ Usize.max)
    (h6 : 1 + 128 * routesOf true (routes.val.map specRoute) ≤ Usize.max) :
    fictionet_wire.setup.Size.of routes ⦃ o => ∃ size, o = some size ∧
      size.v4_nodes.val = 1 + 32 * routesOf false (routes.val.map specRoute) ∧
      size.v6_nodes.val = 1 + 128 * routesOf true (routes.val.map specRoute) ⦄ := by
  unfold fictionet_wire.setup.Size.of
  apply WP.spec_bind (of_loop_spec routes _ 0#usize 0#usize 0#usize rfl (by simp)
    { v4 := by simp [routesOf], v6 := by simp [routesOf] })
  rintro ⟨v4, v6⟩ ⟨e4, e6⟩
  rw [List.take_of_length_le (by simp)] at e4 e6
  rw [← e4] at h4 ⊢
  rw [← e6] at h6 ⊢
  have hmax : (core.num.Usize.MAX).val = Usize.max := rfl
  simp only
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  rw [iteF (by scalar_tac)]
  step as ⟨i2, hi2⟩
  rw [iteF (by scalar_tac)]
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  exact ⟨_, rfl, by rw [hi4, hi3], by rw [hi6, hi5]⟩

end NetSize
