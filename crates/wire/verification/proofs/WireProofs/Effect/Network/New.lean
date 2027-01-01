module

import Millis
public import WireProofs.Effect.Heap.Vacate
public import WireProofs.Effect.Lookup.Routing
public import WireProofs.Lemmas.Model
import all FictionetWire.Groups.Network_new
import all FictionetWire.Groups.empty_loop_body

@[expose] public section

/-! # Effect lemmas for `Network::new`

`empty` empties each link it is given, and `Network::new` puts the emptied
links together with the lookup of the routes.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetModel NetLookupBuild

namespace NetNew

/-- `l'` is the link `l` with no packet in it and no rank. -/
structure Emptied (l l' : Link) : Prop where
  fixed_eq : fixedLink l' = fixedLink l
  rows : l'.rows.val = List.replicate l.rows.val.length none
  scheduled : l'.scheduled.val = 0
  rank : l'.rank = fictionet_wire.rank.Rank.NONE

theorem empty_loop_unfold (links : Slice Link) (port : Usize) :
    fictionet_wire.empty_loop (asMut _) links port =
      Std.bind (fictionet_wire.empty_loop.body (asMut _) links port) (fun r =>
        match r with
        | cont x => fictionet_wire.empty_loop (asMut _) x.1 x.2
        | done x => ok x) := by
  unfold fictionet_wire.empty_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem empty_loop_spec : ∀ (n : Nat) (links : Slice Link) (port : Usize),
    links.val.length - port.val = n → port.val ≤ links.val.length →
    fictionet_wire.empty_loop (asMut _) links port ⦃ r => ∃ rest,
      r.val = links.val.take port.val ++ rest ∧
      List.Forall₂ Emptied (links.val.drop port.val) rest ⦄ := by
  intro n
  induction n with
  | zero =>
    intro links port hn hle
    rw [empty_loop_unfold]
    simp only [fictionet_wire.empty_loop.body]
    rw [iteF (by scalar_tac)]
    have : links.val.length ≤ port.val := by omega
    simp only [bind_ok, spec_ok]
    exact ⟨[], by simp [List.take_of_length_le this],
      by simp [List.drop_eq_nil_of_le this]⟩
  | succ n ih =>
    intro links port hn hle
    have hlt : port.val < links.val.length := by omega
    rw [empty_loop_unfold]
    simp only [fictionet_wire.empty_loop.body]
    rw [iteT (by scalar_tac), index_mut_eq links port hlt]
    simp only [bind_ok, uncurry_apply_pair, asMut_ok]
    step with NetHeap.vacate_spec links.val[port.val].rows as ⟨rows, hrows⟩
    step as ⟨port1, hport1⟩
    apply WP.spec_mono (ih _ port1 (by simp; omega) (by simp; omega))
    rintro r ⟨rest, hr, hrest⟩
    rw [hport1, Slice.set_val_eq, List.take_set, List.take_succ_eq_append_getElem hlt,
      List.set_append_right _ _ (by simp)] at hr
    rw [hport1, Slice.set_val_eq, List.drop_set_of_lt (by omega)] at hrest
    refine ⟨_ :: rest, by simpa [Nat.min_eq_left hle] using hr, ?_⟩
    rw [List.drop_eq_getElem_cons hlt]
    exact .cons
      { fixed_eq := by simp [fixedLink, hrows]
        rows := hrows
        scheduled := rfl
        rank := rfl } hrest

/-- What `Network::new` makes of the links, the routes and the nodes. -/
structure NewPost (setup : Setup) (m : Net) : Prop where
  links : List.Forall₂ Emptied setup.links.val m.links.val
  routing : RoutingPost setup.routes setup.v4 setup.v6 m.routing
  ranked : m.ranked.val = 0
  now : tval m.now = 0
  held : m.held.val = 0
  taken : m.taken.val = 0
  delivered : m.delivered.val = 0
  drops : countsOf m.drops = ⟨0, 0, 0⟩

/-- `Network::new` makes a network with nothing in it, whatever the rows and
nodes it is given hold. -/
theorem new_effect (setup : Setup)
    (can : Loadable setup.routes setup.v4 setup.v6 setup.links.val.length) :
    fictionet_wire.Network.new mem setup ⦃ r => ∃ m, r = .Ok m ∧ NewPost setup m ⦄ := by
  unfold fictionet_wire.Network.new fictionet_wire.empty
  simp only [Machines.zero_eq, mem_links_mut, mem_links_ref, mem_rows_mut, mem_routes_ref, mem_v4_ref, mem_v4_mut,
    mem_v6_ref, mem_v6_mut, asMut_ok, asRef_ok, bind_ok, uncurry_apply_pair]
  apply WP.spec_bind (empty_loop_spec _ setup.links 0#usize rfl (by simp))
  rintro links ⟨rest, hlinks, hrest⟩
  simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero, List.nil_append]
    at hlinks hrest
  rw [← hlinks] at hrest
  step with new_spec setup.routes setup.v4 setup.v6 (Slice.len links)
    (by rw [Slice.len_val, Slice.length, ← hrest.length_eq]; exact can) as ⟨res, r, hres, hr⟩
  subst hres
  simp only [spec_ok]
  exact ⟨_, rfl,
    { links := hrest, routing := hr, ranked := rfl, now := rfl, held := rfl, taken := rfl,
      delivered := rfl, drops := rfl }⟩

end NetNew
