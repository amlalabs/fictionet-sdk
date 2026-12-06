import FictionetEngineDhcp.Groups.server_places_first_of
import Library

/-! # `places::first_of`, the one place proofs read it

`first_of places head`: the address of the first entry on the list headed at
`head`, or `none` when the list is empty (`places[head].next = head`).

Form: two outcomes (`empty` / `entry`). `first_of_effect` states a run as
`FirstOfRun` and is the only proof that unfolds `server.places.first_of`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- A run of `places::first_of`. -/
inductive FirstOfRun (pl : Slice server.places.Place) (head : Usize) : Option U32 → Prop
  | empty {p : server.places.Place}
      (at_head : Slice.index_usize pl head = ok p)
      (self_link : p.next = head) : FirstOfRun pl head none
  | entry {p p1 : server.places.Place}
      (at_head : Slice.index_usize pl head = ok p)
      (non_empty : p.next ≠ head)
      (at_next : Slice.index_usize pl p.next = ok p1) : FirstOfRun pl head (some p1.address)

theorem FirstOfRun.det {pl : Slice server.places.Place} {head : Usize} {a b : Option U32}
    (ha : FirstOfRun pl head a) (hb : FirstOfRun pl head b) : a = b := by
  match ha, hb with
  | .empty .., .empty .. => rfl
  | .empty (at_head := h1) (self_link := s1) ..,
    .entry (at_head := h2) (non_empty := ne2) .. =>
    cases Library.ok_inj (h1.symm.trans h2)
    exact absurd s1 ne2
  | .entry (at_head := h1) (non_empty := ne1) ..,
    .empty (at_head := h2) (self_link := s2) .. =>
    cases Library.ok_inj (h1.symm.trans h2)
    exact absurd s2 ne1
  | .entry (at_head := h1) (at_next := n1) ..,
    .entry (at_head := h2) (at_next := n2) .. =>
    cases Library.ok_inj (h1.symm.trans h2)
    cases Library.ok_inj (n1.symm.trans n2)
    rfl

/-- The effect lemma of `places::first_of`. -/
theorem first_of_effect (pl : Slice server.places.Place) (head : Usize) (r : Option U32) :
    server.places.first_of pl head = ok r ↔ FirstOfRun pl head r := by
  unfold server.places.first_of
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := Library.bind_eq_ok.1 h
    by_cases he : p.next = head
    · simp only [he, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .empty hp he
    · simp only [he, ↓reduceIte] at h
      obtain ⟨p1, hp1, h⟩ := Library.bind_eq_ok.1 h
      cases Library.ok_inj h
      exact .entry hp he hp1
  · intro hr
    match hr with
    | .empty (at_head := hp) (self_link := he) .. => rw [hp, bind_ok]; simp [he]
    | .entry (at_head := hp) (non_empty := he) (at_next := hp1) .. =>
      rw [hp, bind_ok]; simp [he, hp1]

end DhcpServerPlaces
