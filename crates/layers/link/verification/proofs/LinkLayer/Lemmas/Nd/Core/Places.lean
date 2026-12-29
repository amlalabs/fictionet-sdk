import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Effect.Constants

/-! # The places of the Default Router List, native and RFC

The RFC state keeps the Default Router List in its order
(`NdState.routerPlaces`), each native place read by `routerOf`: its router,
or `none` when empty. These lemmas read the native writes to the list as the
RFC state's list operations: a place emptied (`unlistRouter`), a new router
in the first empty place (`listRouter`), a listed router's place rewritten
with its own address (nothing changes). -/

open Aeneas Aeneas.Std
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A native place as the RFC state reads it. -/
private theorem routerOf_eq_none {x : U128} : routerOf x = none ↔ x = 0#u128 := by
  unfold routerOf
  split <;> simp_all

/-- The native places with router `addr`'s emptied, as the RFC state reads
them: its place emptied. -/
theorem unlist_places (l : List nd.Router6) (addr : U128) (nz : addr ≠ 0#u128) :
    _root_.Link.Calls.unlistRouter (l.map (fun r => routerOf r.address)) (ip6Of addr) =
      (l.map (fun r => if r.address = addr then nd.NO_ROUTER6 else r)).map (fun r => routerOf r.address) := by
  unfold _root_.Link.Calls.unlistRouter
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp]
  by_cases h : r.address = addr
  · rw [ite_eq_left h]
    simp [routerOf, h, nz, LinkEffect.no_router6_eq]
  · rw [ite_eq_right h]
    have ne : routerOf r.address ≠ some (ip6Of addr) := by
      unfold routerOf
      split
      · simp
      · intro e
        exact h (ip6Of_inj (Option.some.inj e))
    simp [ne]

/-- Emptying the one place of `addr` is emptying every place holding it. -/
theorem set_eq_map_remove (l : List nd.Router6) (i : Nat) (addr : U128) (hi : i < l.length)
    (at' : l[i].address = addr) (others : ∀ j (hj : j < l.length), j ≠ i → l[j].address ≠ addr) :
    l.set i nd.NO_ROUTER6 = l.map (fun r => if r.address = addr then nd.NO_ROUTER6 else r) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_map]
  by_cases hj : j = i
  · subst hj
    rw [List.getElem_set_self, ite_eq_left at']
  · rw [List.getElem_set_ne (Ne.symm hj), ite_eq_right (others j (by simpa using h1) hj)]

/-- A router not on the list leaves its places as they are when taken off. -/
theorem unlist_absent (places : List (Option _root_.Link.Nd.Ip6)) (a : _root_.Link.Nd.Ip6)
    (absent : some a ∉ places) : _root_.Link.Calls.unlistRouter places a = places := by
  unfold _root_.Link.Calls.unlistRouter
  conv_rhs => rw [← List.map_id places]
  apply List.map_congr_left
  intro p mem
  by_cases h : p = some a
  · subst h; exact absurd mem absent
  · rw [ite_eq_right h]; rfl

/-- A new router written into the first empty native place is the RFC
state's router listed in the first empty place. -/
theorem list_places (l : List nd.Router6) (i : Nat) (row : nd.Router6) (hi : i < l.length)
    (nz : row.address ≠ 0#u128) (empty : l[i].address = 0#u128)
    (first : ∀ j (hj : j < i), (l[j]'(Nat.lt_trans hj hi)).address ≠ 0#u128) :
    _root_.Link.Calls.listRouter (l.map (fun r => routerOf r.address)) (ip6Of row.address) =
      (l.set i row).map (fun r => routerOf r.address) := by
  have found : (l.map (fun r => routerOf r.address)).findIdx? (· = none) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simpa using hi, ?_, ?_⟩
    · simp only [List.getElem_map, decide_eq_true_eq]
      exact routerOf_eq_none.mpr empty
    · intro j hj
      simp only [List.getElem_map, decide_eq_true_eq]
      intro none
      exact first j hj (routerOf_eq_none.mp none)
  unfold _root_.Link.Calls.listRouter
  rw [found, List.map_set]
  simp [routerOf, nz]

/-- A listed router's place rewritten with its own address leaves the RFC
state's places as they are. -/
theorem refresh_places (l : List nd.Router6) (i : Nat) (row : nd.Router6) (hi : i < l.length)
    (same : l[i].address = row.address) :
    (l.set i row).map (fun r => routerOf r.address) = l.map (fun r => routerOf r.address) := by
  rw [List.map_set]
  have get : routerOf row.address = (l.map (fun r => routerOf r.address))[i]'(by simpa using hi) := by
    simp [same]
  rw [get, List.set_getElem_self]

/-- The RFC state's places hold exactly the routers it lists. -/
theorem placesAgree_of_inv {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (x : _root_.Link.Nd.Ip6) :
    (q.nd.routers x).isSome = true ↔ some x ∈ q.nd.routerPlaces := by
  rw [inv.routers_eq, Option.isSome_map, List.find?_isSome, inv.router_places, List.mem_map]
  constructor
  · rintro ⟨r, mem, h⟩
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    exact ⟨r, mem, by simp [routerOf, h.1, h.2]⟩
  · rintro ⟨r, mem, eq⟩
    unfold routerOf at eq
    by_cases z : r.address = 0#u128
    · rw [ite_eq_left z] at eq; cases eq
    · rw [ite_eq_right z, Option.some.injEq] at eq
      exact ⟨r, mem, by simp [z, eq]⟩

end LinkLayerNdCore
