import LinkLayer.Lemmas.NoHangs.Bounds
import LinkLayer.Lemmas.NoHangs.Defs
import LinkLayer.Inv.State.Memory
import LayerNoHangs

/-! # What `link_no_hangs` reads of the work on `NhGround`

The lemmas on `NhGround` states that the top theorems of `link_no_hangs`
(one per Ethernet relation) take, written once so each assembly states
them the same way.

* `RestLater`: a poll that finds nothing leaves a wake after `now`.
* `RankStep`, `RankRest`: no silent move of a due link raises `nhRank`.
* `RankWake`: a due link that rests with a later wake has no wake left or a
  lower `nhRank`.
* `SilentLe`: at most `silentTicks` silent moves in a row from a state of
  any set `G` of `NhGround` states that every `Step` keeps and on which
  every poll that finds nothing leaves a later wake. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A poll that finds nothing leaves a wake after `now`. -/
def RestLater : Prop :=
  ∀ {s s' : lm.State} {now w : U64}, NhGround s → now.val < U64.max / 2 →
    Rest lm.takes now s s' → lm.takes.LayerInst.wake s' = ok w → now.val < w.val

/-- No silent `Step` of a due link raises `nhRank`. -/
def RankStep : Prop :=
  ∀ {s s' : lm.State} {now w : U64}, NhGround s → now.val < U64.max / 2 →
    lm.takes.LayerInst.wake s = ok w → w.val ≤ now.val →
    Step lm.takes now s false s' → nhRank s' ≤ nhRank s

/-- No `Rest` of a due link raises `nhRank`. -/
def RankRest : Prop :=
  ∀ {s s' : lm.State} {now w : U64}, NhGround s → now.val < U64.max / 2 →
    lm.takes.LayerInst.wake s = ok w → w.val ≤ now.val →
    Rest lm.takes now s s' → nhRank s' ≤ nhRank s

/-- A due link that rests with a later wake has no wake left or a lower
`nhRank`. -/
def RankWake : Prop :=
  ∀ {s s' : lm.State} {now w w' : U64}, NhGround s → now.val < U64.max / 2 →
    lm.takes.LayerInst.wake s = ok w → w.val ≤ now.val →
    Rest lm.takes now s s' → lm.takes.LayerInst.wake s' = ok w' → now.val < w'.val →
    w'.val = U64.max ∨ nhRank s' < nhRank s

/-- At most `silentTicks` silent moves in a row from a state of any set `G` of
`NhGround` states that every `Step` keeps and on which a poll that finds
nothing leaves a later wake. -/
def SilentLe : Prop :=
  ∀ {G : lm.State → Prop} {s s' : lm.State} {now : U64} {n : Nat},
    (∀ {a : lm.State}, G a → NhGround a) → now.val < U64.max / 2 →
    (∀ {a b : lm.State} {sent : Bool}, G a → Step lm.takes now a sent b → G b) →
    (∀ {a b : lm.State} {w : U64}, G a → Rest lm.takes now a b →
      lm.takes.LayerInst.wake b = ok w → now.val < w.val) →
    G s → Silent lm.takes now s n s' → n ≤ silentTicks s.neighbours.val.length s.nd.cache.val.length

end LinkNoHangs
