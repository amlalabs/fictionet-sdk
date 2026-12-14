module
public import FictionetCore
public import LayerOnTime
public import JoinDeferred
@[expose] public section

/-! # The stack meets its RFC specs: `StackMeetsRfc`

The form a stack's top theorem concludes, for the four-layer stack nested
right, `Chain l₁ (Chain l₂ (Pair u₁ u₂))` (the shape of `stack/src`'s
`Stack::deliver_frame`): a link-like layer `l₁`, a network-like layer `l₂`
over it, and two transport-like layers `u₁` and `u₂` side by side over
`l₂`. Nothing here names a protocol.

**The stack's log (`Part`).** One list of the four parts' events: each
part's log is its projection (`bottoms`, `middles`, `firsts`, `seconds`),
in its own order. The order between events of different parts carries no
meaning.

**What the form says (`StackMeetsRfc`).** On the states `Rel` relates to a
log and to what crossed the stack's two outer sides:
* `parts`: each layer meets its own RFC spec (`MeetsRfc`, every clause),
  and every related state has each layer related to its part of the log and
  to what crossed its own sides, the parts linked as the joins pass records
  (`StackRel`: the two `ChainInv` and the `PairInv` of `LayerJoin.lean`).
  So every state the stack reaches has each part's log allowed by its own
  RFC spec, taking exactly what crossed its sides and making exactly what it
  handed over, adjacent parts joined (`StackMeetsRfc.joined`); the stack's
  frames below and down are the bottom layer's, and what crossed its top
  side (the transports' API calls and their answers, units and refusals) is
  the pair's (`StackMeetsRfc.joined`).
* `step`, `answers`: every call of the stack at a time `T` (an arrival, a
  refusal from above, a transport's API call, a poll, a send) returns,
  keeps `Rel`, and grows each part's log by events timed at the clock that
  part reads at `T`, keeping each part's log finishable from that clock
  (`StackWithin`): `MeetsRfc`'s per-call timing, for the stack's calls.

From the form alone: every state the stack's calls reach is related
(`StackMeetsRfc.reach`); and on a driven run, whose calls come no later
than the wake the stack asked for, no part misses a deadline its RFC spec
sets (`StackMeetsRfc.on_time`).

**From the four layers (`stack_meets_rfc`).** The four layers' `MeetsRfc`,
the joins' side conditions (`PadsNothing` of the upper layers, every record
`num` can number, the lengths' bound) and the layers' start states give
the form. `stack_on_time` is its driven-run consequence. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## The stack's log -/

/-- An event of one of the stack's four parts. -/
inductive Part (E₁ E₂ E₃ E₄ : Type) where
  /-- An event of the bottom layer. -/
  | bottom (e : E₁)
  /-- An event of the middle layer. -/
  | middle (e : E₂)
  /-- An event of the pair's first layer. -/
  | first (e : E₃)
  /-- An event of the pair's second layer. -/
  | second (e : E₄)

section Parts

variable {E₁ E₂ E₃ E₄ : Type}

/-- The bottom layer's log. -/
def bottoms : List (Part E₁ E₂ E₃ E₄) → List E₁ :=
  List.filterMap fun | .bottom e => some e | _ => none

/-- The middle layer's log. -/
def middles : List (Part E₁ E₂ E₃ E₄) → List E₂ :=
  List.filterMap fun | .middle e => some e | _ => none

/-- The first upper layer's log. -/
def firsts : List (Part E₁ E₂ E₃ E₄) → List E₃ :=
  List.filterMap fun | .first e => some e | _ => none

/-- The second upper layer's log. -/
def seconds : List (Part E₁ E₂ E₃ E₄) → List E₄ :=
  List.filterMap fun | .second e => some e | _ => none

/-- Four parts' events, as one log. -/
def gather (es₁ : List E₁) (es₂ : List E₂) (es₃ : List E₃) (es₄ : List E₄) :
    List (Part E₁ E₂ E₃ E₄) :=
  es₁.map .bottom ++ es₂.map .middle ++ es₃.map .first ++ es₄.map .second

@[simp] theorem bottoms_nil : bottoms ([] : List (Part E₁ E₂ E₃ E₄)) = [] := rfl
@[simp] theorem middles_nil : middles ([] : List (Part E₁ E₂ E₃ E₄)) = [] := rfl
@[simp] theorem firsts_nil : firsts ([] : List (Part E₁ E₂ E₃ E₄)) = [] := rfl
@[simp] theorem seconds_nil : seconds ([] : List (Part E₁ E₂ E₃ E₄)) = [] := rfl

@[simp] theorem bottoms_append (g g' : List (Part E₁ E₂ E₃ E₄)) :
    bottoms (g ++ g') = bottoms g ++ bottoms g' := List.filterMap_append
@[simp] theorem middles_append (g g' : List (Part E₁ E₂ E₃ E₄)) :
    middles (g ++ g') = middles g ++ middles g' := List.filterMap_append
@[simp] theorem firsts_append (g g' : List (Part E₁ E₂ E₃ E₄)) :
    firsts (g ++ g') = firsts g ++ firsts g' := List.filterMap_append
@[simp] theorem seconds_append (g g' : List (Part E₁ E₂ E₃ E₄)) :
    seconds (g ++ g') = seconds g ++ seconds g' := List.filterMap_append

@[simp] theorem bottoms_gather (es₁ : List E₁) (es₂ : List E₂) (es₃ : List E₃) (es₄ : List E₄) :
    bottoms (gather es₁ es₂ es₃ es₄) = es₁ := by
  simp only [gather, bottoms, List.filterMap_append, List.filterMap_map]
  induction es₁ <;> simp_all

@[simp] theorem middles_gather (es₁ : List E₁) (es₂ : List E₂) (es₃ : List E₃) (es₄ : List E₄) :
    middles (gather es₁ es₂ es₃ es₄) = es₂ := by
  simp only [gather, middles, List.filterMap_append, List.filterMap_map]
  induction es₂ <;> simp_all

@[simp] theorem firsts_gather (es₁ : List E₁) (es₂ : List E₂) (es₃ : List E₃) (es₄ : List E₄) :
    firsts (gather es₁ es₂ es₃ es₄) = es₃ := by
  simp only [gather, firsts, List.filterMap_append, List.filterMap_map]
  induction es₃ <;> simp_all

@[simp] theorem seconds_gather (es₁ : List E₁) (es₂ : List E₂) (es₃ : List E₃) (es₄ : List E₄) :
    seconds (gather es₁ es₂ es₃ es₄) = es₄ := by
  simp only [gather, seconds, List.filterMap_append, List.filterMap_map]
  induction es₄ <;> simp_all

end Parts

/-! ## The stack -/

section Stack

variable {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
  Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}

/-- The state of the four-layer stack nested right. -/
abbrev StackState (L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB : Type) : Type :=
  layer.Chain L (layer.Chain L₂ (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (layer.Either Rq₁ Rq₂) Rq₀ N) (layer.Either Rq₁ Rq₂) Rq N

variable {Lesson₁ Lesson₂ : Type} {tell₂ : layer.Told L₂ Lesson₂} {read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂}
  {tell₁ : layer.Told L Lesson₁} {read₁ : layer.Learns (layer.Chain L₂ (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (layer.Either Rq₁ Rq₂) Rq₀ N) Lesson₁}

/-- The four-layer stack nested right, `Chain l₁ (Chain l₂ (Pair u₁ u₂))`,
as a layer. -/
abbrev stackT (num : layer.Routed Ab') (l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂)
    (u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA)
    (u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB)
    (tell₂ : layer.Told L₂ Lesson₂) (read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂)
    (tell₁ : layer.Told L Lesson₁) (read₁ : layer.Learns (layer.Chain L₂ (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (layer.Either Rq₁ Rq₂) Rq₀ N) Lesson₁) :
    layer.Takes (StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB) Bl (layer.Either Ab₁ Ab₂) Rf (layer.Either Ur₁ Ur₂) (layer.Either Rq₁ Rq₂) Rd N
       (layer.Either KA KB) :=
  chainT (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) l₁ tell₁ read₁

/-- The stack's API: the transports' calls. -/
abbrev stackApi (a₃ : Api A₀ Q₃ X₃) (a₄ : Api B₀ Q₄ X₄) :
    Api (StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB)
      (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) :=
  chainApi (L := L)
    (chainApi (L := L₂) (pairApi a₃ a₄))

/-- The stack's `prepare` defers inside: the bottom layer answers `Later`
for an output of the inner chain, or the middle layer for one of the pair
(`ChainInside`); the four layers defer nothing inside on their own. -/
abbrev stackInside (num : layer.Routed Ab') (l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂)
    (u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA)
    (u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB)
    (tell₂ : layer.Told L₂ Lesson₂) (read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂) :
    StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB →
      U64 → Prop :=
  ChainInside l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) (fun _ _ => False)
    (ChainInside l₂ (pairT num u₂ u₁) (fun _ _ => False)
      (PairInside u₁ u₂ (fun _ _ => False) (fun _ _ => False)))

/-- The stack's state from the invariants of its four parts: the outer
chain's `ChainInv` over the bottom layer's and the inner chain's, the inner
chain's over the middle layer's and the pair's `PairInv`. -/
abbrev StackInv (num : layer.Routed Ab') (l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂)
    (u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA)
    (u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB)
    (tell₂ : layer.Told L₂ Lesson₂) (read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂)
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (I₂ : L₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop)
    (I₃ : A₀ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop)
    (I₄ : B₀ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop)
    (s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB)
    (H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)) : Prop :=
  ChainInv l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) I₁ (ChainInv l₂ (pairT num u₂ u₁) I₂ (PairInv num I₃ I₄))
    s H

/-- Each part related by its relation to its part of the stack's log `g`,
and to what crossed its own sides. -/
abbrev StackRel {E₁ E₂ E₃ E₄ : Type} (num : layer.Routed Ab')
    (l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂)
    (u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA)
    (u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB)
    (tell₂ : layer.Told L₂ Lesson₂) (read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂)
    (Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop)
    (Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop)
    (Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop)
    (g : List (Part E₁ E₂ E₃ E₄)) :=
  StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (fun t h => Rel₁ t (bottoms g) h) (fun t h => Rel₂ t (middles g) h)
    (fun t h => Rel₃ t (firsts g) h) (fun t h => Rel₄ t (seconds g) h)

/-- Within the stack's calls at `T` from the log `g`: the state is related
to a log each of whose parts is `g`'s part grown by events timed at the
clock that part reads at `T`, finishable from that clock if `g`'s part
was. -/
def StackWithin {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ S H : Type}
    (r₁ : Rfc E₁ B₁ U₁ W₁ D₁) (r₂ : Rfc E₂ B₂ U₂ W₂ D₂) (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄) (Rel : S → List (Part E₁ E₂ E₃ E₄) → List H → Prop)
    (g : List (Part E₁ E₂ E₃ E₄)) (T : U64) (s : S) (h : List H) : Prop :=
  ∃ g', Rel s g' h ∧ Stamped r₁ (bottoms g) T (bottoms g') ∧ Stamped r₂ (middles g) T (middles g') ∧
    Stamped r₃ (firsts g) T (firsts g') ∧ Stamped r₄ (seconds g) T (seconds g')

/-- **The stack meets its RFC specs.** The four-layer stack
`Chain l₁ (Chain l₂ (Pair u₁ u₂))` meets the RFC specs `r₁ … r₄` of its
layers, read by `rd₁ … rd₄`, on the states `Rel` relates to a log of its
four parts and to what crossed its two outer sides: each layer meets its
own (`parts`), every related state has its parts related and joined
(`StackRel`), and every call of the stack at a time `T` keeps the relation,
each part's events timed at the clock it reads at `T` and its log kept
finishable from it (`step`, `answers`). -/
structure StackMeetsRfc {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    (num : layer.Routed Ab') (l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂)
    (u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA)
    (u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB)
    (tell₂ : layer.Told L₂ Lesson₂) (read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂)
    (tell₁ : layer.Told L Lesson₁) (read₁ : layer.Learns (layer.Chain L₂ (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (layer.Either Rq₁ Rq₂) Rq₀ N) Lesson₁)
    (api₁ : Api L Q A) (api₂ : Api L₂ Q₂ A₂) (a₃ : Api A₀ Q₃ X₃) (a₄ : Api B₀ Q₄ X₄)
    (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (r₂ : Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf'))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf'))
    (b₁ b₂ b₃ b₄ : Nat) (back : Rf → Bl → Prop) (bk₁ : Ur → Ab → Prop) (bk₂ : Rf' → Ab' → Prop)
    (u₃ : Ur₁ → Ab₁ → Prop) (u₄ : Ur₂ → Ab₂ → Prop)
    (Rel : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB →
      List (Part E₁ E₂ E₃ E₄) → List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N) → Prop)
    (sz₀ : Rd → Nat → Prop := fun _ _ => True) (sz₁ : Rq → Nat → Prop := fun _ _ => True)
    (sz₂ : Rq₀ → Nat → Prop := fun _ _ => True) (sz₃ : Rq₁ → Nat → Prop := fun _ _ => True)
    (sz₄ : Rq₂ → Nat → Prop := fun _ _ => True) (ev₃ : Option (Ab' → Prop) := none)
    (ev₄ : Option (Ab' → Prop) := none) : Prop where
  /-- Each layer meets its own RFC spec, and every related state has each
  layer related to its part of the log and to what crossed its own sides,
  the parts linked. -/
  parts : ∃ (Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
      (Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop)
      (Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop)
      (Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop),
    MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ ∧
    MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ ∧
    MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ false ev₃ ∧
    MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ false ev₄ ∧
    ∀ {s g H}, Rel s g H → StackRel num l₁ l₂ u₁ u₂ tell₂ read₂ Rel₁ Rel₂ Rel₃ Rel₄ g s H
  /-- Every call of the stack at `T` returns and keeps the relation, each
  part's events timed at the clock it reads at `T`, its log kept finishable
  from it. -/
  step : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
    Lawful (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (b₁ + (b₂ + max b₃ b₄)) back
      (pairBackUp u₃ u₄) (StackWithin r₁ r₂ r₃ r₄ Rel g T) (pairSized sz₃ sz₄) sz₀ (fun now => now = T)
      (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂)
  /-- A refusal from above of a record the stack handed up, at `T`, is
  taken, keeping the same. -/
  answers : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
    Answers (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (pairBackUp u₃ u₄) (StackWithin r₁ r₂ r₃ r₄ Rel g T)
      (fun now => now = T)

/-! ### The stack's invariant, part by part -/

section Inv

variable {num : layer.Routed Ab'} {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
  {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
  {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
  {I₁ I₁' : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ I₂' : L₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
  {I₃ I₃' : A₀ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
  {I₄ I₄' : B₀ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
  {s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
  {H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)}

/-- The stack's invariant holds with weaker invariants of its parts. -/
theorem StackInv.mono (f₁ : ∀ t h, I₁ t h → I₁' t h) (f₂ : ∀ t h, I₂ t h → I₂' t h)
    (f₃ : ∀ t h, I₃ t h → I₃' t h) (f₄ : ∀ t h, I₄ t h → I₄' t h)
    (i : StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ I₁ I₂ I₃ I₄ s H) : StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ I₁' I₂' I₃' I₄' s H := by
  obtain ⟨h₁, hI, i₁, ⟨h₂, Hp, i₂, ⟨h₃, h₄, i₃, i₄, mg⟩, rest₂⟩, rest₁⟩ := i
  exact ⟨h₁, hI, f₁ _ _ i₁, ⟨h₂, Hp, f₂ _ _ i₂, ⟨h₃, h₄, f₃ _ _ i₃, f₄ _ _ i₄, mg⟩, rest₂⟩, rest₁⟩

/-- Each part's invariant holds of the part, with what crossed its sides. -/
theorem StackInv.leaves (i : StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ I₁ I₂ I₃ I₄ s H) :
    (∃ h, I₁ s.lower h) ∧ (∃ h, I₂ s.upper.lower h) ∧ (∃ h, I₃ s.upper.upper.first h) ∧
      ∃ h, I₄ s.upper.upper.second h := by
  obtain ⟨h₁, hI, i₁, ⟨h₂, Hp, i₂, ⟨h₃, h₄, i₃, i₄, -⟩, -⟩, -⟩ := i
  exact ⟨⟨_, i₁⟩, ⟨_, i₂⟩, ⟨_, i₃⟩, ⟨_, i₄⟩⟩

/-- A witness each part's invariant chose, for the whole stack. -/
theorem StackInv.choose {Y₁ Y₂ Y₃ Y₄ : Type} {P₁ : Y₁ → L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {P₂ : Y₂ → L₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {P₃ : Y₃ → A₀ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {P₄ : Y₄ → B₀ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    (i : StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (fun t h => ∃ x, P₁ x t h) (fun t h => ∃ x, P₂ x t h)
      (fun t h => ∃ x, P₃ x t h) (fun t h => ∃ x, P₄ x t h) s H) :
    ∃ x₁ x₂ x₃ x₄, StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (P₁ x₁) (P₂ x₂) (P₃ x₃) (P₄ x₄) s H := by
  obtain ⟨h₁, hI, ⟨x₁, i₁⟩, ⟨h₂, Hp, ⟨x₂, i₂⟩, ⟨h₃, h₄, ⟨x₃, i₃⟩, ⟨x₄, i₄⟩, mg⟩, rest₂⟩, rest₁⟩ := i
  exact ⟨x₁, x₂, x₃, x₄, h₁, hI, i₁, ⟨h₂, Hp, i₂, ⟨h₃, h₄, i₃, i₄, mg⟩, rest₂⟩, rest₁⟩

end Inv

/-! ### Within an instant, part by part -/

section Within

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
  {num : layer.Routed Ab'} {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
  {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
  {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
  {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
  {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}

/-- Within the stack's calls at `T`, on the parts' relations, is each part
within its own calls at `T`. -/
theorem stackWithin_iff (g : List (Part E₁ E₂ E₃ E₄)) (T : U64)
    (s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB)
    (H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)) :
    StackWithin r₁ r₂ r₃ r₄
        (fun s g H => StackRel num l₁ l₂ u₁ u₂ tell₂ read₂ Rel₁ Rel₂ Rel₃ Rel₄ g s H) g T s H ↔
      StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (Within Rel₁ r₁ (bottoms g) T) (Within Rel₂ r₂ (middles g) T)
        (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T) s H := by
  constructor
  · rintro ⟨g', hr, st₁, st₂, st₃, st₄⟩
    exact StackInv.mono (fun _ _ r => ⟨_, r, st₁⟩) (fun _ _ r => ⟨_, r, st₂⟩)
      (fun _ _ r => ⟨_, r, st₃⟩) (fun _ _ r => ⟨_, r, st₄⟩) hr
  · intro i
    obtain ⟨x₁, x₂, x₃, x₄, i'⟩ := StackInv.choose
      (P₁ := fun l t h => Rel₁ t l h ∧ Stamped r₁ (bottoms g) T l)
      (P₂ := fun l t h => Rel₂ t l h ∧ Stamped r₂ (middles g) T l)
      (P₃ := fun l t h => Rel₃ t l h ∧ Stamped r₃ (firsts g) T l)
      (P₄ := fun l t h => Rel₄ t l h ∧ Stamped r₄ (seconds g) T l) i
    obtain ⟨⟨-, -, st₁⟩, ⟨-, -, st₂⟩, ⟨-, -, st₃⟩, ⟨-, -, st₄⟩⟩ := i'.leaves
    obtain ⟨es₁, e₁, -⟩ := id st₁
    obtain ⟨es₂, e₂, -⟩ := id st₂
    obtain ⟨es₃, e₃, -⟩ := id st₃
    obtain ⟨es₄, e₄, -⟩ := id st₄
    refine ⟨g ++ gather es₁ es₂ es₃ es₄, StackInv.mono ?_ ?_ ?_ ?_ i', ?_, ?_, ?_, ?_⟩
    · rintro t h ⟨r, -⟩; simpa [e₁] using r
    · rintro t h ⟨r, -⟩; simpa [e₂] using r
    · rintro t h ⟨r, -⟩; simpa [e₃] using r
    · rintro t h ⟨r, -⟩; simpa [e₄] using r
    · simpa [← e₁] using st₁
    · simpa [← e₂] using st₂
    · simpa [← e₃] using st₃
    · simpa [← e₄] using st₄

end Within

/-! ### From the four layers -/

section Meets

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
  {num : layer.Routed Ab'} {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
  {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
  {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
  {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
    (Item Rq Ur)}
  {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
  {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
  {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
  {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
  {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
  {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
  {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
  {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}

/-- **The four layers give the stack's form.** Four layers, each meeting
its own RFC spec, the joins' side conditions holding (the upper layers pad
nothing behind their headers, every record from the middle layer has a
number, the lengths add up inside a `usize`), and each layer related to the
empty log with nothing crossed: the stack built of them, from the layers
just built, meets `StackMeetsRfc`. -/
theorem stack_meets_rfc_ev
    {valid₁ : Lesson₁ → Prop} {valid₂ : Lesson₂ → Prop}
    (inner : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂ (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂)
    (outer : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁)
    (ri : ∀ g T, (inner g T).Operations) (ro : ∀ g T, (outer g T).Operations)
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ false ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ false ev₄)
    (hand₂ : HandsOff (fun s h => ∃ l, Rel₂ s l h) (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {s₀ : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back bk₁
        bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ := by
  refine ⟨fun s g H => StackRel num l₁ l₂ u₁ u₂ tell₂ read₂ Rel₁ Rel₂ Rel₃ Rel₄ g s H, ?_, ?_⟩
  · exact ⟨[], [], start₁, ⟨[], [], start₂, ⟨[], [], start₃, start₄, .nil⟩, ⟨rfl, rfl⟩, rfl, rfl,
      rfl, rfl, rfl, Or.inl rfl, ⟨List.Subset.refl _, List.Subset.refl _⟩⟩, ⟨rfl, rfl⟩, rfl, rfl,
      rfl, rfl, rfl, Or.inl rfl, ⟨List.Subset.refl _, List.Subset.refl _⟩⟩
  have lawful : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      Lawful (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (b₁ + (b₂ + max b₃ b₄)) back
        (pairBackUp u₃ u₄)
        (StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (Within Rel₁ r₁ (bottoms g) T) (Within Rel₂ r₂ (middles g) T)
          (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairSized sz₃ sz₄) sz₀ (fun now => now = T) (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) ∧
      Answers (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (pairBackUp u₃ u₄)
        (StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (Within Rel₁ r₁ (bottoms g) T) (Within Rel₂ r₂ (middles g) T)
          (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (fun now => now = T) := by
    intro g T
    have w₁ := m₁.lawfulWithin (bottoms g) T
    have w₂ := m₂.lawfulWithin (middles g) T
    have w₃ := m₃.lawfulWithin (firsts g) T
    have w₄ := m₄.lawfulWithin (seconds g) T
    have pw₂ : PadsNothing l₂ (fun t => ∃ h, Within Rel₂ r₂ (middles g) T t h) :=
      fun s prepared rq hd ⟨h, l, rel, _⟩ e => p₂ s prepared rq hd ⟨l, h, rel⟩ e
    have pw₃ : PadsNothing u₁ (fun t => ∃ h, Within Rel₃ r₃ (firsts g) T t h) :=
      fun s prepared rq hd ⟨h, l, rel, _⟩ e => p₃ s prepared rq hd ⟨l, h, rel⟩ e
    have pw₄ : PadsNothing u₂ (fun t => ∃ h, Within Rel₄ r₄ (seconds g) T t h) :=
      fun s prepared rq hd ⟨h, l, rel, _⟩ e => p₄ s prepared rq hd ⟨l, h, rel⟩ e
    have hp := pair_lawful (num := num) w₃ w₄ fwd₃ fwd₄ total
    have hap := pair_answers (num := num) w₃ w₄ (m₃.answersWithin _ T) (m₄.answersWithin _ T) total
    have pp := pair_padsNothing (num := num) pw₃ pw₄
    have hi := chain_lawful (inner g T).toHeldLessons (ri g T) w₂ (m₂.answersWithin _ T) hp pp (by omega)
      (fun s h x ⟨l, rel, _⟩ hx => hand₂ s h x ⟨l, rel⟩ hx)
    have hai := chain_answers (inner g T) w₂ (m₂.answersWithin _ T) hp hap
      (fun s h x ⟨l, rel, _⟩ hx => hand₂ s h x ⟨l, rel⟩ hx)
    exact ⟨chain_lawful (outer g T).toHeldLessons (ro g T) w₁ (m₁.answersWithin _ T) hi (chain_padsNothing w₂ hp (by omega) pw₂ pp) hb
        (fun _ _ _ _ _ => trivial),
      chain_answers (outer g T) w₁ (m₁.answersWithin _ T) hi hai (fun _ _ _ _ _ => trivial)⟩
  have same : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      StackWithin r₁ r₂ r₃ r₄ (fun s g H => StackRel num l₁ l₂ u₁ u₂ tell₂ read₂ Rel₁ Rel₂ Rel₃ Rel₄ g s H) g T =
        StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (Within Rel₁ r₁ (bottoms g) T) (Within Rel₂ r₂ (middles g) T)
          (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T) :=
    fun g T => funext fun s => funext fun H => propext (stackWithin_iff (tell₂ := tell₂) (read₂ := read₂) g T s H)
  exact ⟨⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, fun h => h⟩,
    fun g T => by rw [same]; exact (lawful g T).1, fun g T => by rw [same]; exact (lawful g T).2⟩


/-- The four layers give the stack's form (`stack_meets_rfc_ev` with transports that
declare no arrival evidence). -/
theorem stack_meets_rfc
    {valid₁ : Lesson₁ → Prop} {valid₂ : Lesson₂ → Prop}
    (inner : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂ (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂)
    (outer : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁)
    (ri : ∀ g T, (inner g T).Operations) (ro : ∀ g T, (outer g T).Operations)
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {s₀ : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back bk₁
        bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ :=
  stack_meets_rfc_ev inner outer ri ro m₁ m₂ m₃ m₄ (fun _ _ _ _ _ => ⟨trivial, trivial⟩) p₂ p₃ p₄ total hb
    fwd₃ fwd₄ start₁ start₂ start₃ start₄
end Meets

/-! ### What the form gives -/

section Gives

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
  {num : layer.Routed Ab'} {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
  {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
  {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
  {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
    (Item Rq Ur)}
  {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
  {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
  {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
  {Rel : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB →
    List (Part E₁ E₂ E₃ E₄) → List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N) → Prop}
  {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
  {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}
  {ev₃ ev₄ : Option (Ab' → Prop)}

/-- One call of the stack at `T`, from a related state, brings it to a
related state, what crossed the stack grown (its new deferrals the ones the
call made), each part's log grown by events timed at the clock it reads at
`T`, finishable from it if it was. -/
theorem StackMeetsRfc.call
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄)
    {s s' : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {g : List (Part E₁ E₂ E₃ E₄)} {H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)}
    {T : U64} (rel : Rel s g H)
    {k : CallKind}
    (c : OneCall (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄) (pairSized sz₃ sz₄) T s s'
      k) :
    ∃ H', H <+: H' ∧ deferreds H' ⊆ deferreds H ++ k.made (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s T ∧
      StackWithin r₁ r₂ r₃ r₄ Rel g T s' H' :=
  (hm.step g T).oneCall (hm.answers g T) rfl c
    ⟨g, rel, Stamped.refl _ T, Stamped.refl _ T, Stamped.refl _ T, Stamped.refl _ T⟩

/-- **Every state the stack's calls reach is related.** -/
theorem StackMeetsRfc.reach
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄)
    {s₀ s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start : Rel s₀ [] [])
    (run : Reach (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s) :
    ∃ g H, Rel s g H :=
  run.oneCall (P := fun s => ∃ g H, Rel s g H) ⟨[], [], start⟩ fun _ _ ⟨g, H, rel⟩ c => by
    obtain ⟨H', -, -, g', rel', -⟩ := hm.call rel c
    exact ⟨g', H', rel'⟩

/-- **A related state, read in RFC terms.** Each part's log is allowed by
its own RFC spec, took exactly what crossed its sides, read, and made
exactly what it handed over; the bottom and middle layers are joined, and
the middle layer is joined to the pair, each upper layer having been
offered exactly the records whose number is its own. The stack's frames
below and down are the bottom layer's (`belows`, `came`, `downs`); what was
taken from above the stack (the transports' units, refusals and API calls)
is what the pair took (`aboves`); what the stack made up is what the inner
chain handed up (`outs H = ups hI`), and what the inner chain made up is
what the pair handed up (`outs hI = ups Hp`): a record a join let go is
`lost`, which happens only where the layer below can hold a unit and the
layer above can hand a record up. -/
theorem StackMeetsRfc.joined
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄)
    {s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {g : List (Part E₁ E₂ E₃ E₄)} {H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)}
    (rel : Rel s g H) :
    ∃ h₁ h₂ h₃ h₄, ∃ hI : List (Ev Ab (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂)
        (layer.Either Ur₁ Ur₂) Rq Ur (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N), ∃ Hp,
      Joined r₁ rd₁ r₂ rd₂ (bottoms g) h₁ (middles g) h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        (middles g) h₂ (firsts g) h₃ (seconds g) h₄ Hp ∧
      belows H = belows h₁ ∧ came H = came h₁ ∧ downs H = downs h₁ ∧
      aboves H = aboves Hp ∧ outs H = ups hI ∧ outs hI = ups Hp ∧
      (losts H = [] ∨
        ((∃ t now b t', l₁.arrive t now b = ok (.Held, t')) ∧
         (∃ t now b y t', (chainT (pairT num u₂ u₁) l₂ tell₂ read₂).arrive t now b = ok (.Up y, t')))) ∧
      (losts hI = [] ∨
        ((∃ t now b t', l₂.arrive t now b = ok (.Held, t')) ∧
         (∃ t now b y t', (pairT num u₂ u₁).arrive t now b = ok (.Up y, t')))) ∧
      deferreds h₁ ⊆ deferreds H ∧ deferreds h₂ ⊆ deferreds H ∧ deferreds h₃ ⊆ deferreds H ∧
      deferreds h₄ ⊆ deferreds H := by
  obtain ⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, parts⟩ := hm.parts
  obtain ⟨h₁, hI, rel₁, ⟨h₂, Hp, rel₂, ⟨h₃, h₄, rel₃, rel₄, mg⟩, lk₂, eb₂, ev₂, ed₂, eu₂, ea₂, eh₂,
    kd₂⟩, lk₁, eb₁, ev₁, ed₁, eu₁, ea₁, eh₁, kd₁⟩ := parts rel
  refine ⟨h₁, h₂, h₃, h₄, hI, Hp,
    ⟨m₁.kept rel₁, m₂.kept rel₂, ⟨lk₁.up.trans (by rw [ev₂]), lk₁.down.trans (by rw [ed₂])⟩⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, lk₂, mg⟩, eb₁, ev₁, ed₁, ea₁.trans ea₂, eu₁, eu₂,
    eh₁, eh₂, kd₁.lower, List.Subset.trans kd₂.lower kd₁.upper,
    List.Subset.trans mg.deferreds_first (List.Subset.trans kd₂.upper kd₁.upper),
    List.Subset.trans mg.deferreds_second (List.Subset.trans kd₂.upper kd₁.upper)⟩

/-- **No deadline missed when polled.** On a driven run of the stack's
calls from a related start (each call no earlier than the one before and no
later than the wake the stack asked for), with RFC specs that ask nothing
by time 0 of a side that did nothing, the state reached at the time `T` of
the last call is related to a log and to what crossed the stack `H`, whose
deferrals are all ones the run made (`D`), and each part of the log missed
no deadline its RFC spec set before `T`: every event of the part is at `T`
or before, and the part can still be finished from `T`. The deadlines are
the ones the part's own RFC spec sets, deferrals in its log included. -/
theorem StackMeetsRfc.on_time
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄)
    {s₀ s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {T : Nat} (start : Rel s₀ [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0) (fin₃ : r₃.Recoverable [] 0)
    (fin₄ : r₄.Recoverable [] 0)
    {D : List Nat}
    (run : DrivenReach (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄)
      (pairSized sz₃ sz₄) (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s₀ T s D) :
    ∃ g H, Rel s g H ∧ deferreds H ⊆ D ∧ OnTimeAt r₁ (bottoms g) T ∧
      OnTimeAt r₂ (middles g) T ∧ OnTimeAt r₃ (firsts g) T ∧ OnTimeAt r₄ (seconds g) T := by
  obtain ⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, parts⟩ := hm.parts
  induction run with
  | start =>
    exact ⟨[], [], start, by simp, by simpa using OnTimeAt.start fin₁,
      by simpa using OnTimeAt.start fin₂, by simpa using OnTimeAt.start fin₃,
      by simpa using OnTimeAt.start fin₄⟩
  | @step T s s' now D k _ le wk c ih =>
    obtain ⟨g, H, rel, dH, o₁, o₂, o₃, o₄⟩ := ih
    -- Time passes from `T` to the call's time, no later than the wake.
    have k₁ : ∀ {T s h}, AtTime Rel₁ r₁ (bottoms g) T s h → ∃ w, l₁.LayerInst.wake s = ok w :=
      fun ⟨r, _⟩ => let ⟨w, e, _⟩ := m₁.wake r; ⟨w, e⟩
    have k₂ : ∀ {T s h}, AtTime Rel₂ r₂ (middles g) T s h → ∃ w, l₂.LayerInst.wake s = ok w :=
      fun ⟨r, _⟩ => let ⟨w, e, _⟩ := m₂.wake r; ⟨w, e⟩
    have k₃ : ∀ {T s h}, AtTime Rel₃ r₃ (firsts g) T s h → ∃ w, u₁.LayerInst.wake s = ok w :=
      fun ⟨r, _⟩ => let ⟨w, e, _⟩ := m₃.wake r; ⟨w, e⟩
    have k₄ : ∀ {T s h}, AtTime Rel₄ r₄ (seconds g) T s h → ∃ w, u₂.LayerInst.wake s = ok w :=
      fun ⟨r, _⟩ => let ⟨w, e, _⟩ := m₄.wake r; ⟨w, e⟩
    have wP : Waits (pairT num u₂ u₁)
        (fun T => PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T)) :=
      pair_wait (IA := AtTime Rel₃ r₃ (firsts g))
      (IB := AtTime Rel₄ r₄ (seconds g)) (m₃.waits (firsts g)) (m₄.waits (seconds g)) k₃ k₄
    have kP : ∀ {T s h}, PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T) s h →
        ∃ w, (pairT num u₂ u₁).LayerInst.wake s = ok w :=
      fun i => pair_wake_of (IA := AtTime Rel₃ r₃ (firsts g)) (IB := AtTime Rel₄ r₄ (seconds g)) k₃ k₄ i
    have wI : Waits (chainT (pairT num u₂ u₁) l₂ tell₂ read₂)
        (fun T => ChainInv l₂ (pairT num u₂ u₁) (AtTime Rel₂ r₂ (middles g) T)
          (PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T))) :=
      chain_wait (I₁ := AtTime Rel₂ r₂ (middles g))
      (I₂ := fun T => PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T))
      (m₂.waits (middles g)) wP k₂ kP
    have kI : ∀ {T s h}, ChainInv l₂ (pairT num u₂ u₁) (AtTime Rel₂ r₂ (middles g) T)
        (PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T)) s h →
        ∃ w, (chainT (pairT num u₂ u₁) l₂ tell₂ read₂).LayerInst.wake s = ok w :=
      fun i => chain_wake_of (I₁ := AtTime Rel₂ r₂ (middles g)) (I₂ := fun T => PairInv num (AtTime Rel₃ r₃ (firsts g) T)
        (AtTime Rel₄ r₄ (seconds g) T)) k₂ kP i
    have wS : Waits (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁)
        (fun T => StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (AtTime Rel₁ r₁ (bottoms g) T)
          (AtTime Rel₂ r₂ (middles g) T) (AtTime Rel₃ r₃ (firsts g) T)
          (AtTime Rel₄ r₄ (seconds g) T)) :=
      chain_wait (I₁ := AtTime Rel₁ r₁ (bottoms g))
      (I₂ := fun T => ChainInv l₂ (pairT num u₂ u₁) (AtTime Rel₂ r₂ (middles g) T)
        (PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T)))
      (m₁.waits (bottoms g)) wI k₁ kI
    have atT : StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (AtTime Rel₁ r₁ (bottoms g) T) (AtTime Rel₂ r₂ (middles g) T)
        (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T) s H :=
      StackInv.mono (fun _ _ r => ⟨r, o₁⟩) (fun _ _ r => ⟨r, o₂⟩) (fun _ _ r => ⟨r, o₃⟩)
        (fun _ _ r => ⟨r, o₄⟩) (parts rel)
    obtain ⟨w, ew⟩ := chain_wake_of (tells := tell₁) (learns := read₁) (I₁ := AtTime Rel₁ r₁ (bottoms g))
      (I₂ := fun T => ChainInv l₂ (pairT num u₂ u₁) (AtTime Rel₂ r₂ (middles g) T)
        (PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T))) k₁ kI atT
    have atNow : StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (AtTime Rel₁ r₁ (bottoms g) (callTime now))
        (AtTime Rel₂ r₂ (middles g) (callTime now)) (AtTime Rel₃ r₃ (firsts g) (callTime now))
        (AtTime Rel₄ r₄ (seconds g) (callTime now)) s H := by
      have := wk w ew
      by_cases c' : callTime now ≤ w.val
      · exact wS atT ew le c'
      · have e : callTime now = T := by omega
        rw [e]; exact atT
    obtain ⟨⟨-, -, n₁⟩, ⟨-, -, n₂⟩, ⟨-, -, n₃⟩, ⟨-, -, n₄⟩⟩ := atNow.leaves
    -- The call at that time keeps every part on time.
    obtain ⟨H', -, dH', g', rel', st₁, st₂, st₃, st₄⟩ := hm.call rel c
    have grow : ∀ {E B U W D : Type} {r : Rfc E B U W D} {l l' : List E},
        OnTimeAt r l (callTime now) → Stamped r l now l' → OnTimeAt r l' (callTime now) := by
      intro E B U W D r l l' o ⟨es, e, at', on⟩
      rw [o.clock] at at' on
      rw [e]; exact o.step at' on
    -- Every deferral recorded in what crossed is one the run made.
    have dD : deferreds H' ⊆ D ++ k.made (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s now :=
      List.Subset.trans dH' (List.append_subset.mpr ⟨List.Subset.trans dH
        (List.subset_append_left _ _), List.subset_append_right _ _⟩)
    exact ⟨g', H', rel', dD, grow n₁ st₁, grow n₂ st₂, grow n₃ st₃, grow n₄ st₄⟩

end Gives

/-! ### The four layers, on a driven run -/

section Driven

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
  {num : layer.Routed Ab'} {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
  {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
  {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
  {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
    (Item Rq Ur)}
  {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
  {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
  {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
  {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
  {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
  {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
  {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
  {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}

/-- **The four-layer stack on a driven run.** Four layers, each meeting its
own RFC spec, under the joins' side conditions, from layers just built:
every state a driven run of the stack's calls reaches at the time `T` of
its last call has every part's log allowed by its own RFC spec, taking
exactly what crossed its sides and making exactly what it handed over,
adjacent parts joined, and each part's log missed no deadline its RFC spec
set before `T`. Each part's deferral events each take a deferral
recorded in what crossed its sides (`Kept.below`, in `Joined` and
`JoinedPair`), and every one of those is one the run made (`D`): no part's
log holds a deferral the layer below did not answer. -/
theorem stack_on_time
    {valid₁ : Lesson₁ → Prop} {valid₂ : Lesson₂ → Prop}
    (inner : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂ (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂)
    (outer : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁)
    (ri : ∀ g T, (inner g T).Operations) (ro : ∀ g T, (outer g T).Operations)
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {s₀ s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0) (fin₃ : r₃.Recoverable [] 0)
    (fin₄ : r₄.Recoverable [] 0) {T : Nat} {D : List Nat}
    (run : DrivenReach (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄)
      (pairSized sz₃ sz₄) (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s₀ T s D) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ Hp, ∃ H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N),
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ Hp ∧
      belows H = belows h₁ ∧ came H = came h₁ ∧ downs H = downs h₁ ∧ aboves H = aboves Hp ∧
      deferreds H ⊆ D ∧ deferreds h₁ ⊆ D ∧ deferreds h₂ ⊆ D ∧ deferreds h₃ ⊆ D ∧
      deferreds h₄ ⊆ D ∧
      OnTimeAt r₁ g₁ T ∧ OnTimeAt r₂ g₂ T ∧ OnTimeAt r₃ g₃ T ∧ OnTimeAt r₄ g₄ T := by
  obtain ⟨Rel, st, hm⟩ := stack_meets_rfc (u₃ := u₃) (u₄ := u₄) (sz₀ := sz₀) (sz₁ := sz₁)
    (sz₂ := sz₂) (sz₃ := sz₃) (sz₄ := sz₄) inner outer ri ro m₁ m₂ m₃ m₄ p₂ p₃ p₄ total hb fwd₃ fwd₄ start₁ start₂ start₃ start₄
  obtain ⟨g, H, rel, dH, o₁, o₂, o₃, o₄⟩ := hm.on_time st fin₁ fin₂ fin₃ fin₄ run
  obtain ⟨h₁, h₂, h₃, h₄, -, Hp, j, jp, eb, ec, ed, ea, -, -, -, -, d₁, d₂, d₃, d₄⟩ := hm.joined rel
  exact ⟨_, h₁, _, h₂, _, h₃, _, h₄, Hp, H, j, jp, eb, ec, ed, ea, dH, List.Subset.trans d₁ dH, List.Subset.trans d₂ dH,
    List.Subset.trans d₃ dH, List.Subset.trans d₄ dH, o₁, o₂, o₃, o₄⟩

end Driven

end Stack

#print axioms stack_meets_rfc
#print axioms StackMeetsRfc.reach
#print axioms StackMeetsRfc.joined
#print axioms StackMeetsRfc.on_time
#print axioms stack_on_time

end Calls
end Machines
