import StackProofs.Top.Glue.PollNetTraceCrossing

/-! # What one event of UDP's log does, and lists that end alike

An event of a source wrote a datagram, or was refused below, or passed a report up: at most one of
the three. Used by the two proofs that a log of UDP has one reading (UdpCrossedOnce.lean,
UdpItemsOnce.lean). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- An event UDP wrote a datagram at is not one a SEND was refused at. -/
theorem wrote_not_refused {e : PublicSourceEvent} {x y} (w : e.wrote = some x) (r : e.refusedBelow = some y) :
    False := by
  cases e with
  | wildcard ev => cases ev <;> first | (cases w; cases r) | cases w
  | named ev => cases ev <;> first | (cases w; cases r) | cases w
  | bootstrap ev => cases ev <;> first | (cases w; cases r) | cases w
  | _ => cases w

/-- Nor one that passed a report up. -/
theorem wrote_not_passed {e : PublicSourceEvent} {x y} (w : e.wrote = some x) (r : e.passedUp = some y) :
    False := by
  cases e with
  | wildcard ev => cases ev <;> first | (cases w; cases r) | cases w
  | named ev => cases ev <;> first | (cases w; cases r) | cases w
  | bootstrap ev => cases ev <;> first | (cases w; cases r) | cases w
  | _ => cases w

/-- An event a SEND was refused at passed no report up. -/
theorem refused_not_passed {e : PublicSourceEvent} {x y} (w : e.refusedBelow = some x) (r : e.passedUp = some y) :
    False := by
  cases e with
  | wildcard ev => cases ev <;> first | (cases w; cases r) | cases w
  | named ev => cases ev <;> first | (cases w; cases r) | cases w
  | bootstrap ev => cases ev <;> first | (cases w; cases r) | cases w
  | _ => cases w

theorem snoc_inj {α : Type} {a b : List α} {x y : α} (h : a ++ [x] = b ++ [y]) : a = b ∧ x = y := by
  have := List.append_inj' h rfl
  exact ⟨this.1, by simpa using this.2⟩

theorem snoc12_inj {α : Type} {a b : List α} {x u v : α} (h : a ++ [x] = b ++ [u, v]) : a = b ++ [u] ∧ x = v := by
  have h' : a ++ [x] = (b ++ [u]) ++ [v] := by simpa using h
  exact snoc_inj h'

end StackAccept
