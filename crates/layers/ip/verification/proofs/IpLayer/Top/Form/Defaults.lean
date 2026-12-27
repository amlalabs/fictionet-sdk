import Aeneas

/-! Which of several default routes a host uses. "If it is the current default that failed, the IP layer MUST select a
different default gateway (assuming more than one default is known) for the failed route and for establishing new routes"
(RFC 1122 3.3.1.5). A host uses the first live one, till the link says that its router did not answer. Then it uses the next live
one, and after the last the first again. -/

open Aeneas.Std

set_option autoImplicit false

namespace IpLayerTop

variable {α : Type}

/-- The list in the order of a round that begins at the place `first`. -/
def roundFrom (first : Nat) (rows : List α) : List α := rows.drop first ++ rows.take first

/-- The routes in the order they are tried: those of a prefix longer than 0 as they were set, then the default routes in the round
that begins at the place `first`. With one default route, or with `first` at 0, the earliest of the longest prefix is the same as
in the list as it was set. -/
def triedOrder (width : α → U8) (first : Nat) (rows : List α) : List α :=
  rows.filter (width · ≠ 0#u8) ++ (roundFrom first rows).filter (width · = 0#u8)

/-- It holds the same routes. -/
theorem mem_triedOrder {width : α → U8} {first : Nat} {rows : List α} {r : α} :
    r ∈ triedOrder width first rows ↔ r ∈ rows := by
  have round : r ∈ roundFrom first rows ↔ r ∈ rows := by
    rw [roundFrom, List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]
  grind [triedOrder]

/-- The place of the default route in use: the first live one (`live`) of the round from `first`. -/
def defaultInUse (live : α → Bool) (first : Nat) (rows : List α) : Option Nat :=
  (roundFrom first (List.range rows.length)).find? fun place => rows[place]?.any live

/-- Where the round begins once a router did not answer: behind the default route in use, if it goes through that router
(`through`); else where it did. -/
def passedDefault (live through : α → Bool) (first : Nat) (rows : List α) : Nat :=
  match defaultInUse live first rows with
  | some place => if rows[place]?.any through then place + 1 else first
  | none => first

end IpLayerTop
