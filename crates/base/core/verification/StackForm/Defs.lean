module
public import FictionetCore
public import LayerOnTime
public import JoinDeferred
@[expose] public section

/-! # The stack meets its RFC specs: `StackMeetsRfc`

The form a stack's top theorem concludes, for the four-layer stack nested
right, `Chain l₁ (Chain l₂ (Pair u₁ u₂))` (the shape of `crates/stack/src`'s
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

end Stack

end Calls
end Machines
