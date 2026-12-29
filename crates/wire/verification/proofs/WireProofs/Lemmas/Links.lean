module

public import WireProofs.Lemmas.Ranked

@[expose] public section

/-! # The links, and the ranks they carry

A link is its own part (its delay, its rows and whether it is a gateway) and
its rank. The ranking writes ranks alone, so what it does to the links is
said in two halves: `ranksOf` and `bodies`.
-/

open Aeneas Aeneas.Std
open fictionet_core NetBasic

namespace NetRanked

variable {R : Type}

/-- A link over rows of any kind. -/
abbrev LinkOver (R : Type) := fictionet_wire.setup.Link R

/-- The links' ranks. -/
def ranksOf (ls : List (LinkOver R)) : List Rank := ls.map (·.rank)

/-- The links with an empty rank: what the ranking never writes. -/
def bodies (ls : List (LinkOver R)) : List (LinkOver R) :=
  ls.map ({ · with rank := ⟨0#usize, none, none⟩ })

theorem length_ranksOf (ls : List (LinkOver R)) : (ranksOf ls).length = ls.length := by simp [ranksOf]

theorem port_eq (ls : List (LinkOver R)) (i : Nat) (h : i < ls.length) :
    ls[i].rank.port.val = ordAt (ranksOf ls) i := by simp [ordAt, ranksOf, h]

theorem row_eq (ls : List (LinkOver R)) (i : Nat) (h : i < ls.length) :
    ls[i].rank.row.map (·.val) = rowOf (ranksOf ls) i := by simp [rowOf, ranksOf, h]

theorem time_eq (ls : List (LinkOver R)) (i : Nat) (h : i < ls.length) :
    ls[i].rank.time = keyOf (ranksOf ls) i := by simp [keyOf, ranksOf, h]

/-- Writing one link's rank changes that rank. -/
theorem ranksOf_set (ls : List (LinkOver R)) (i : Nat) (h : i < ls.length) (f : Rank → Rank) :
    ranksOf (ls.set i { ls[i] with rank := f ls[i].rank }) = (ranksOf ls).modify i f := by
  apply List.ext_getElem?
  intro j
  simp only [ranksOf, List.getElem?_map, List.getElem?_set, List.getElem?_modify]
  grind

/-- Writing one link's rank changes no link's own part. -/
theorem bodies_set (ls : List (LinkOver R)) (i : Nat) (h : i < ls.length) (rank : Rank) :
    bodies (ls.set i { ls[i] with rank := rank }) = bodies ls := by
  apply List.ext_getElem?
  intro j
  simp only [bodies, List.getElem?_map, List.getElem?_set]
  grind

/-- Writing a link and not its rank changes no rank. -/
theorem ranksOf_keep (ls : List (LinkOver R)) (i : Nat) (h : i < ls.length) (l : LinkOver R)
    (hl : l.rank = ls[i].rank) : ranksOf (ls.set i l) = ranksOf ls := by
  apply List.ext_getElem?
  intro j
  simp only [ranksOf, List.getElem?_map, List.getElem?_set]
  grind

/-- Links with the same bodies have the same own part, port by port. -/
theorem bodies_at {ls ls' : List (LinkOver R)} (h : bodies ls' = bodies ls) (i : Nat)
    (hi : i < ls.length) (hi' : i < ls'.length) : ls'[i] = { ls[i] with rank := ls'[i].rank } := by
  have := congrArg (·[i]?) h
  simp only [bodies, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
    Option.map_some, Option.some.injEq, fictionet_wire.setup.Link.mk.injEq] at this
  obtain ⟨h1, h2, h3, h4, _⟩ := this
  simp only [← h1, ← h2, ← h3, ← h4]

theorem bodies_length {ls ls' : List (LinkOver R)} (h : bodies ls' = bodies ls) :
    ls'.length = ls.length := by simpa [bodies] using congrArg List.length h

end NetRanked
