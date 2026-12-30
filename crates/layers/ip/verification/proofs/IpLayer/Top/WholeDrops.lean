import RfcRefines
import RfcFormIpHost

/-! # Datagrams that go whole from the front of what is owed

A fragment that can't go takes the rest of its datagram with it (`Whole.Step.outUnsent`, `outTooBig`). -/

open Machines
open FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerFrontFitting

/-- A step from `q0` to `q1` followed by a run from `q1` is a run from `q0`. -/
theorem runs_cons {α β : Type} {S : α → β → α → Prop} {q0 q1 q2 : α} {e : β} {es : List β}
    (h1 : S q0 e q1) (h2 : Rfc.Runs (· = q1) S es q2) :
    Rfc.Runs (· = q0) S (e :: es) q2 := by
  induction h2 with
  | nil h =>
    subst h
    have h0 : Rfc.Runs (· = q0) S [] q0 := .nil rfl
    simpa using Rfc.Runs.snoc h0 h1
  | snoc _ hstep ih => exact .snoc ih hstep

/-- The frames `goes`, each `big`, go from the front of `owed` one after the other, each with the rest of its datagram.
`left` stay. -/
inductive WholeDrops (big : StackBoundary.Frame → Prop) :
    List StackBoundary.Frame → List StackBoundary.Frame → List StackBoundary.Frame → Prop
  | nil {left} : WholeDrops big left [] left
  | cons {f rest goes left} (here : big f) (more : WholeDrops big (rest.dropWhile laterFragment) goes left) :
      WholeDrops big (f :: rest) (f :: goes) left

namespace WholeDrops

variable {big : StackBoundary.Frame → Prop} {owed goes left : List StackBoundary.Frame}

theorem suffix (drops : WholeDrops big owed goes left) : left <:+ owed := by
  induction drops with
  | nil => exact List.suffix_rfl
  | cons _ _ more => exact (more.trans (List.dropWhile_suffix _)).trans (List.suffix_cons _ _)

/-- Each drop takes at least one frame. -/
theorem length (drops : WholeDrops big owed goes left) : left.length + goes.length ≤ owed.length := by
  induction drops with
  | nil => simp
  | @cons _ rest _ _ _ _ more =>
    have := (List.dropWhile_suffix (l := rest) laterFragment).length_le
    simp only [List.length_cons]
    omega

theorem owed_of_nil (drops : WholeDrops big owed [] left) : owed = left := by cases drops; rfl

/-- What stays says what went. -/
theorem same_goes {others : List StackBoundary.Frame} (drops : WholeDrops big owed goes left)
    (again : WholeDrops big owed others left) :
    goes = others := by
  induction drops generalizing others with
  | nil => cases again with
    | nil => rfl
    | cons here more => have := (WholeDrops.cons here more).length; simp at this
  | cons here more ih => cases again with
    | nil => have := (WholeDrops.cons here more).length; simp at this
    | cons _ again => rw [ih again]

/-- One more drop at the end. -/
theorem snoc {f : StackBoundary.Frame} {rest : List StackBoundary.Frame} (drops : WholeDrops big owed goes (f :: rest))
    (here : big f) : WholeDrops big owed (goes ++ [f]) (rest.dropWhile laterFragment) := by
  generalize is : f :: rest = left at drops
  induction drops with
  | nil => subst is; exact .cons here .nil
  | cons first _ more => exact .cons first (more is)

theorem imp {other : StackBoundary.Frame → Prop} (drops : WholeDrops big owed goes left) (all : ∀ f ∈ owed, big f → other f) :
    WholeDrops other owed goes left := by
  induction drops with
  | nil => exact .nil
  | cons here _ more =>
    exact .cons (all _ List.mem_cons_self here)
      (more fun f there => all f (List.mem_cons_of_mem _ ((List.dropWhile_suffix _).subset there)))

/-- The drops are events, one for each datagram. `at_` is the state that owes a list of messages. -/
theorem run {α β : Type} {S : α → β → α → Prop} (drops : WholeDrops big owed goes left) (at_ : List StackBoundary.Frame → α)
    (event : StackBoundary.Frame → β)
    (step : ∀ f, big f → ∀ rest, S (at_ (f :: rest)) (event f) (at_ (rest.dropWhile laterFragment))) :
    Rfc.Runs (· = at_ owed) S (goes.map event) (at_ left) := by
  induction drops with
  | nil => exact .nil rfl
  | cons here _ more => exact runs_cons (step _ here _) more

end WholeDrops

end IpLayerFrontFitting
