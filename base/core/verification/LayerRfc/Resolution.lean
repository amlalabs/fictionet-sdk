module
public import LayerRfc.Form
@[expose] public section

/-! # IPv6 address resolution across a side: what was handed up as failed,
taken as failed, answered as resolving and recorded as waiting

The four resolution events of `Ev` (`failedUp`, `failed`, `resolving`,
`waiting`) in order, as `came` and `ups` read records. A join links the
lower layer's `failedUps` with the upper layer's `faileds`, and the lower
layer's `resolvings` with the upper layer's `waitings` (`Linked`). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Machines
namespace Calls

section Resolution

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- The resolution failures handed up, in order. -/
def failedUps (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Nat :=
  h.filterMap fun
    | .failedUp t => some t
    | _ => none

/-- The resolution failures taken from below, in order. -/
def faileds (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Nat :=
  h.filterMap fun
    | .failed t => some t
    | _ => none

/-- The resolutions answered to the layer above as holding its unit, in order. -/
def resolvings (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Nat :=
  h.filterMap fun
    | .resolving t => some t
    | _ => none

/-- The resolutions recorded as what a deferred output waits on, in order. -/
def waitings (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Nat :=
  h.filterMap fun
    | .waiting t => some t
    | _ => none

@[simp] theorem failedUps_nil : failedUps ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem faileds_nil : faileds ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem resolvings_nil : resolvings ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem waitings_nil : waitings ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl

@[simp] theorem failedUps_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    failedUps (h ++ h') = failedUps h ++ failedUps h' := List.filterMap_append
@[simp] theorem faileds_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    faileds (h ++ h') = faileds h ++ faileds h' := List.filterMap_append
@[simp] theorem resolvings_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    resolvings (h ++ h') = resolvings h ++ resolvings h' := List.filterMap_append
@[simp] theorem waitings_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    waitings (h ++ h') = waitings h ++ waitings h' := List.filterMap_append

@[simp] theorem failedUps_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    failedUps (e :: h) = (match e with | .failedUp t => [t] | _ => []) ++ failedUps h := by
  cases e <;> rfl
@[simp] theorem faileds_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    faileds (e :: h) = (match e with | .failed t => [t] | _ => []) ++ faileds h := by
  cases e <;> rfl
@[simp] theorem resolvings_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    resolvings (e :: h) = (match e with | .resolving t => [t] | _ => []) ++ resolvings h := by
  cases e <;> rfl
@[simp] theorem waitings_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    waitings (e :: h) = (match e with | .waiting t => [t] | _ => []) ++ waitings h := by
  cases e <;> rfl

@[simp] theorem failedUps_map_lost (ls : List (Told Ab A N)) :
    failedUps (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by
  induction ls <;> simp_all
@[simp] theorem faileds_map_lost (ls : List (Told Ab A N)) :
    faileds (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by
  induction ls <;> simp_all
@[simp] theorem resolvings_map_lost (ls : List (Told Ab A N)) :
    resolvings (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by
  induction ls <;> simp_all
@[simp] theorem waitings_map_lost (ls : List (Told Ab A N)) :
    waitings (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by
  induction ls <;> simp_all
@[simp] theorem failedUps_replicate_deferred (k now : Nat) :
    failedUps (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem faileds_replicate_deferred (k now : Nat) :
    faileds (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem resolvings_replicate_deferred (k now : Nat) :
    resolvings (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem waitings_replicate_deferred (k now : Nat) :
    waitings (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]

end Resolution

end Calls
end Machines
