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
* `SilentLe ticks`: at most `ticks` silent moves in a row from a state of
  any set `G` of `NhGround` states that every `Step` keeps and on which
  every poll that finds nothing leaves a later wake. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

/-- A poll that finds nothing leaves a wake after `now`. -/
def RestLater : Prop :=
  ∀ {s s' : ArrayLink} {now w : U64}, NhGround s → now.val < U64.max / 2 →
    Rest linkTakes now s s' → linkTakes.LayerInst.wake s' = ok w → now.val < w.val

/-- No silent `Step` of a due link raises `nhRank`. -/
def RankStep : Prop :=
  ∀ {s s' : ArrayLink} {now w : U64}, NhGround s → now.val < U64.max / 2 →
    linkTakes.LayerInst.wake s = ok w → w.val ≤ now.val →
    Step linkTakes now s false s' → nhRank s' ≤ nhRank s

/-- No `Rest` of a due link raises `nhRank`. -/
def RankRest : Prop :=
  ∀ {s s' : ArrayLink} {now w : U64}, NhGround s → now.val < U64.max / 2 →
    linkTakes.LayerInst.wake s = ok w → w.val ≤ now.val →
    Rest linkTakes now s s' → nhRank s' ≤ nhRank s

/-- A due link that rests with a later wake has no wake left or a lower
`nhRank`. -/
def RankWake : Prop :=
  ∀ {s s' : ArrayLink} {now w w' : U64}, NhGround s → now.val < U64.max / 2 →
    linkTakes.LayerInst.wake s = ok w → w.val ≤ now.val →
    Rest linkTakes now s s' → linkTakes.LayerInst.wake s' = ok w' → now.val < w'.val →
    w'.val = U64.max ∨ nhRank s' < nhRank s

/-- At most `ticks` silent moves in a row from a state of any set `G` of
`NhGround` states that every `Step` keeps and on which a poll that finds
nothing leaves a later wake. -/
def SilentLe (ticks : Nat) : Prop :=
  ∀ {G : ArrayLink → Prop} {s s' : ArrayLink} {now : U64} {n : Nat},
    (∀ {a : ArrayLink}, G a → NhGround a) → now.val < U64.max / 2 →
    (∀ {a b : ArrayLink} {sent : Bool}, G a → Step linkTakes now a sent b → G b) →
    (∀ {a b : ArrayLink} {w : U64}, G a → Rest linkTakes now a b →
      linkTakes.LayerInst.wake b = ok w → now.val < w.val) →
    G s → Silent linkTakes now s n s' → n ≤ ticks

end LinkNoHangs
