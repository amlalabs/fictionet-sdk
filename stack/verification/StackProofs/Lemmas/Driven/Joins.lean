import StackForm
import StackProofs.Lemmas.Driven.Merge

/-! # The driven stack's joins: `Joins`

The stack crate's fused calls (`Stack::deliver_frame`, the prepares and
emits, `Transports`) call the link, IP and the two transports one layer at a
time, not through core's `Chain` and `Pair`. So the driven relation
(`Top/Driven/Rel.lean`) states the joins on the four layers' logs of what
crossed their sides directly, as `ChainInv` and `PairInv` do
(`LayerJoin.lean`), with one difference: a layer's own API calls and their
answers are no part of what it passes to the layer next to it. The fused
stack configures the link (`LinkCall::Address4`) and tells IP a learned path
MTU through their own API, and neither is a record or unit the other layer
took.

* `handedUp h`: the records and SEND errors a layer handed up through the
  trait, in order (`ups` less the API's answers).
* `fromAbove h`: the units, refusals and SEND requests a layer took from
  above through the trait, in order (`aboves` less the API's calls).
* `Passed lower upper`: what the lower layer handed up is what came to the
  upper layer from below, taken or not, and what the lower layer took from
  above is what the upper layer handed down. `Linked` gives it
  (`Passed.of_linked`); it also holds with API calls on either side.
* `Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H`: link `h₁` and IP `h₂` passed; IP and
  the transports' merged log `hp` passed; `hp` a `Merge` of the transports'
  `h₃` and `h₄` by their numbers `n₁ n₂`; what crossed the stack's outer
  sides `H` is the link's below and down, and the transports' above and up.

`Joins.append` grows all six logs by segments that are themselves joined;
`Up.lean`, `Down.lean` and `Api.lean` give the segments one crossing at a
time, lifted from the bodies of `chain_arrive`, `chain_prepare`,
`pair_arrive` and `pair_prepare`. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

/-! ## What crossed through the trait -/

section Trait

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- What a layer handed up through the trait, in order: each record and
each SEND error, not the answers to its API's calls. -/
def handedUp (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Took Ab N) :=
  h.filterMap fun
    | .up (.record a) => some (.record a)
    | .up (.never f) => some (.never f)
    | _ => none

/-- What a layer took from above through the trait, in order: each unit,
refusal and SEND request, not its API's calls. -/
def fromAbove (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Item Rq Ur) :=
  h.filterMap fun
    | .above (.unit r o) => some (.unit r o)
    | .above (.refusal w) => some (.refusal w)
    | .above (.request r) => some (.request r)
    | _ => none

@[simp] theorem handedUp_nil : handedUp ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem fromAbove_nil : fromAbove ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl

@[simp] theorem handedUp_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    handedUp (h ++ h') = handedUp h ++ handedUp h' := List.filterMap_append

@[simp] theorem fromAbove_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    fromAbove (h ++ h') = fromAbove h ++ fromAbove h' := List.filterMap_append

@[simp] theorem handedUp_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    handedUp (e :: h) = (match e with
      | .up (.record a) => [Took.record a] | .up (.never f) => [.never f] | _ => []) ++
      handedUp h := by
  rcases e with _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ <;> rfl

@[simp] theorem fromAbove_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    fromAbove (e :: h) = (match e with
      | .above (.unit r o) => [Item.unit r o] | .above (.refusal w) => [.refusal w]
      | .above (.request r) => [.request r] | _ => []) ++ fromAbove h := by
  rcases e with _ | _ | _ | _ | (_ | _ | _ | _) | _ | _ | _ <;> rfl

/-- A record or SEND error told up, as taken from below; an API answer is
none. -/
def Told.took : Told Ab A N → Option (Took Ab N)
  | .record a => some (.record a)
  | .never f => some (.never f)
  | .answer _ => none

/-- A unit, refusal or SEND request asked from above, as an item; an API
call is none. -/
def Asked.item : Asked Rq Ur Q → Option (Item Rq Ur)
  | .unit r o => some (.unit r o)
  | .refusal w => some (.refusal w)
  | .request r => some (.request r)
  | .call _ => none

theorem handedUp_eq_ups (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    handedUp h = (ups h).filterMap Told.took := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    rcases e with _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ <;> simp [ih, Told.took, List.filterMap_cons]

theorem fromAbove_eq_aboves (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    fromAbove h = (aboves h).filterMap Asked.item := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    rcases e with _ | _ | _ | _ | (_ | _ | _ | _) | _ | _ | _ <;> simp [ih, Asked.item, List.filterMap_cons]

end Trait

/-! ## Two adjacent layers -/

section Passed

variable {Bl Ab Ab' Rq Rq' Ur Ur' Rd Rf Q A Q' A' N : Type}

/-- Two adjacent layers joined through the trait: what the lower layer
handed up is what came to the upper layer from below (taken or not), and
what the lower layer took from above is what the upper layer handed down,
refusals and SEND requests included. Each layer's own API calls and answers
are left out. -/
structure Passed (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N))
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) : Prop where
  up : handedUp h₁ = came h₂
  down : fromAbove h₁ = downs h₂

/-- Core's `Linked` (every item the lower layer told up came to the upper
layer, every item it was asked came from it) gives `Passed`. -/
theorem Passed.of_linked {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} (lk : Linked h₁ h₂) : Passed h₁ h₂ where
  up := by
    have e : (Told.took (A := A) ∘ Took.told (A := A) : Took Ab N → Option (Took Ab N)) = some := by
      funext t
      cases t <;> rfl
    rw [handedUp_eq_ups, lk.up, List.filterMap_map, e, List.filterMap_some]
  down := by
    have e : (Asked.item (Q := Q) ∘ Item.asked (Q := Q) : Item Rq Ur → Option (Item Rq Ur)) = some := by
      funext d
      cases d <;> rfl
    rw [fromAbove_eq_aboves, lk.down, List.filterMap_map, e, List.filterMap_some]

theorem Passed.nil : Passed ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N))
    ([] : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) := ⟨rfl, rfl⟩

theorem Passed.append {h₁ e₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ e₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} (p : Passed h₁ h₂) (q : Passed e₁ e₂) :
    Passed (h₁ ++ e₁) (h₂ ++ e₂) where
  up := by rw [handedUp_append, came_append, p.up, q.up]
  down := by rw [fromAbove_append, downs_append, p.down, q.down]

end Passed

/-! ## The four layers -/

section Joins

variable {Bl Ab Rq Ur Rd Rf Q₁ A₁ Ab' Rq₀ Rf' Q₂ A₂ Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Q₃ Q₄ X₃ X₄ N : Type}

/-- What crossed the sides of the two transports taken together: records
from IP, the transports' records, units, refusals and API calls, and the
refusals answered to IP, the transports' own refusal or `Neither`. -/
abbrev PairEv (Ab' Rq₀ Rf' Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Q₃ Q₄ X₃ X₄ N : Type) : Type :=
  Ev Ab' (layer.Either Ab₃ Ab₄) (layer.Either Rq₃ Rq₄) (layer.Either Ur₃ Ur₄) Rq₀
    (layer.PairRefusal Ab' Rf') (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N

/-- **The driven stack's joins.** The link's log `h₁` and IP's `h₂` are
passed; IP's and the transports' merged log `hp` are passed; `hp` is a
merge of the first transport's `h₃` and the second's `h₄`, a record from IP
going to the transport its number (`num`) names, `n₁` or `n₂`, or refused
with `Neither`; and what crossed the stack's outer sides `H` is what crossed
the link's below and down and the transports' above and up. -/
structure Joins (num : layer.Routed Ab') (n₁ n₂ : U8)
    (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q₁ A₁ N))
    (h₂ : List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N))
    (hp : List (PairEv Ab' Rq₀ Rf' Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Q₃ Q₄ X₃ X₄ N))
    (h₃ : List (Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N))
    (h₄ : List (Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N))
    (H : List (StackEv Bl Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Rd Rf Q₃ X₃ Q₄ X₄ N)) : Prop where
  /-- The link and IP are joined. -/
  lower : Passed h₁ h₂
  /-- IP and the transports are joined. -/
  upper : Passed h₂ hp
  /-- The transports' log is a merge of each one's by number. -/
  merge : Merge num n₁ n₂ hp h₃ h₄
  /-- The stack took from below what the link took. -/
  below_eq : belows H = belows h₁
  /-- What came to the stack from below came to the link. -/
  came_eq : came H = came h₁
  /-- The stack handed down what the link handed down. -/
  down_eq : downs H = downs h₁
  /-- The stack took from above what the transports took. -/
  above_eq : aboves H = aboves hp
  /-- The stack made up what the transports handed up. -/
  out_eq : outs H = ups hp

variable {num : layer.Routed Ab'} {n₁ n₂ : U8}

/-- Nothing crossed. -/
theorem Joins.nil : Joins num n₁ n₂ ([] : List (Ev Bl Ab Rq Ur Rd Rf Q₁ A₁ N))
    ([] : List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N))
    ([] : List (PairEv Ab' Rq₀ Rf' Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Q₃ Q₄ X₃ X₄ N))
    ([] : List (Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)) ([] : List (Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N))
    ([] : List (StackEv Bl Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Rd Rf Q₃ X₃ Q₄ X₄ N)) :=
  ⟨Passed.nil, Passed.nil, .nil, rfl, rfl, rfl, rfl, rfl⟩

/-- **Joins grow by joined segments.** -/
theorem Joins.append {h₁ e₁ : List (Ev Bl Ab Rq Ur Rd Rf Q₁ A₁ N)}
    {h₂ e₂ : List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N)}
    {hp ep : List (PairEv Ab' Rq₀ Rf' Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Q₃ Q₄ X₃ X₄ N)}
    {h₃ e₃ : List (Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)}
    {h₄ e₄ : List (Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)}
    {H E : List (StackEv Bl Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Rd Rf Q₃ X₃ Q₄ X₄ N)}
    (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (k : Joins num n₁ n₂ e₁ e₂ ep e₃ e₄ E) :
    Joins num n₁ n₂ (h₁ ++ e₁) (h₂ ++ e₂) (hp ++ ep) (h₃ ++ e₃) (h₄ ++ e₄) (H ++ E) where
  lower := j.lower.append k.lower
  upper := j.upper.append k.upper
  merge := Merge.append j.merge k.merge
  below_eq := by rw [belows_append, belows_append, j.below_eq, k.below_eq]
  came_eq := by rw [came_append, came_append, j.came_eq, k.came_eq]
  down_eq := by rw [downs_append, downs_append, j.down_eq, k.down_eq]
  above_eq := by rw [aboves_append, aboves_append, j.above_eq, k.above_eq]
  out_eq := by rw [outs_append, ups_append, j.out_eq, k.out_eq]

/-- The joins of one stack: link and IP joined as core's chain joins them
when no API call crossed either. -/
theorem Joins.linked {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q₁ A₁ N)}
    {h₂ : List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N)}
    {hp : List (PairEv Ab' Rq₀ Rf' Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Q₃ Q₄ X₃ X₄ N)}
    {h₃ : List (Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)} {h₄ : List (Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)}
    {H : List (StackEv Bl Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Rd Rf Q₃ X₃ Q₄ X₄ N)}
    (l₁ : Linked h₁ h₂) (l₂ : Linked h₂ hp) (mg : Merge num n₁ n₂ hp h₃ h₄)
    (eb : belows H = belows h₁) (ec : came H = came h₁) (ed : downs H = downs h₁)
    (ea : aboves H = aboves hp) (eo : outs H = ups hp) :
    Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H :=
  ⟨Passed.of_linked l₁, Passed.of_linked l₂, mg, eb, ec, ed, ea, eo⟩

end Joins

end StackDriven
