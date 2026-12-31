import LayerJoin.Pair.Merge
import LayerJoin.Recorded

/-! # What a layer asked the one below to carry, in order

`requestsDown` has a request for each unit and for each request that was refused. The lower layer took them in this order
(`LinkedRecords.requests`). -/

open Aeneas Aeneas.Std fictionet_core

set_option autoImplicit false

namespace Machines.Calls

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

def Item.request? : Item Rd Rf → Option Rd
  | .unit rq _ | .request rq => some rq
  | _ => none

def Asked.request? : Asked Rq Ur Q → Option Rq
  | .unit rq _ | .request rq => some rq
  | _ => none

def requestsDown (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Rd := (downs h).filterMap Item.request?

def requestsAbove (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Rq := (aboves h).filterMap Asked.request?

theorem requestsAbove_unlesson (ci : Q → Bool) (ai : A → Bool) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    requestsAbove (unlesson ci ai h) = requestsAbove h := by
  unfold requestsAbove aboves unlesson
  rw [List.filterMap_filterMap, List.filterMap_filterMap, List.filterMap_filter]
  refine List.filterMap_congr fun e _ => ?_
  cases e with
  | above asked => cases asked <;> simp [lessonEv, Ev.asAbove, Asked.request?]
  | up told => cases told <;> simp [lessonEv, Ev.asAbove]
  | _ => simp [lessonEv, Ev.asAbove]

theorem LinkedRecords.requests {Bl₀ Ab' Rq₀ Ur₀ Rd₀ Rf₀ Q₀ A₀ Rq' Ur' Q' A' : Type}
    {lower : List (Ev Bl₀ Bl Rq₀ Ur₀ Rd₀ Rf₀ Q₀ A₀ N)}
    {upper : List (Ev Bl Ab' Rq' Ur' Rq₀ Ur₀ Q' A' N)} (linked : LinkedRecords lower upper) :
    requestsAbove lower = requestsDown upper := by
  unfold requestsAbove requestsDown
  rw [linked.down, List.filterMap_map]
  exact List.filterMap_congr fun item _ => by cases item <;> rfl

theorem requestsAbove_append (xs ys : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    requestsAbove (xs ++ ys) = requestsAbove xs ++ requestsAbove ys := by
  simp only [requestsAbove, aboves_append, List.filterMap_append]

theorem requestsDown_append (xs ys : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    requestsDown (xs ++ ys) = requestsDown xs ++ requestsDown ys := by
  simp only [requestsDown, downs_append, List.filterMap_append]

/-- Two lists that a test tells apart come back out of their interleaving. -/
theorem Interleave.filter_left {α : Type} {merged first second : List α} {test : α → Bool} (run : Interleave merged first second)
    (yes : ∀ x ∈ first, test x = true) (no : ∀ x ∈ second, test x = false) : merged.filter test = first := by
  induction run <;> simp_all

end Machines.Calls
