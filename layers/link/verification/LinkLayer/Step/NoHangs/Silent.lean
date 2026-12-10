import LinkLayer.Step.NoHangs.SilentUnsent
import LinkLayer.Lemmas.NoHangs.BurstBound
import LayerNoHangs

/-! # The silent moves of the Ethernet link at one time are bounded

A silent run at `now` (`Machines.Calls.Silent`) is made of pulls that took a
record, `unsent`s, `deferred`s and rests whose wake has come. A pull never
answers `Taken` (`LinkLayerTop.pull_ne_taken`), and the rests are ruled out
by `restLater`. Every `unsent` lowers `silentMeasure`
(`unsent_measure_lt`). A `deferred` leaves the deferral mark at the clock
(`deferred_held`), and `prepare` offers no frame while it is there
(`prepare_some_unheld`), so a `deferred` ends the run. So a run is at most
`silentMeasure now s + 1` moves, and `silentMeasure ≤ 5 * 1389 + 4`
(`linkBurst_le`, `ownSum_unrefused_le`). Natively the worst silent run is 4
(7 in the run from the clock's end) over 2.9M moves. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

/-- The bound on the silent moves of the Ethernet link at one time. -/
def silentTicks : Nat := 5 * burstBound + 5

theorem silentMeasure_le {s : ArrayLink} {now : U64} (g : NhGround s) :
    silentMeasure now s ≤ 5 * burstBound + 4 := by
  obtain ⟨c, q, inv, -, -⟩ := g
  have := linkBurst_le inv
  have := ownSum_unrefused_le (LinkEffect.advancedNow s.now now) s
  unfold silentMeasure
  omega

/-- After a `deferred` at `now`, no move at `now` is silent. -/
theorem deferred_ends {G : ArrayLink → Prop} {s s' : ArrayLink} {now : U64} {n : Nat}
    (g : NhGround s) (held : heldAt now s = true)
    (restLater : ∀ {a b : ArrayLink} {w : U64}, G a → Rest linkTakes now a b →
      linkTakes.LayerInst.wake b = ok w → now.val < w.val)
    (gs : G s) (run : Silent linkTakes now s n s') : n = 0 := by
  obtain ⟨c, q, inv, -, -⟩ := id g
  cases run with
  | nil => rfl
  | step st _ =>
    cases st with
    | taken e => exact absurd e (LinkLayerTop.pull_ne_taken _ _ _)
    | unsent e _ =>
      rw [prepare_some_unheld inv e] at held
      cases held
    | deferred e _ =>
      rw [prepare_some_unheld inv e] at held
      cases held
  | rest re ew le _ _ =>
    have := restLater gs re ew
    omega

theorem silent_le_measure {G : ArrayLink → Prop} {s s' : ArrayLink} {now : U64} {n : Nat}
    (ground : ∀ {a : ArrayLink}, G a → NhGround a)
    (keepStep : ∀ {a b : ArrayLink} {sent : Bool}, G a → Step linkTakes now a sent b → G b)
    (restLater : ∀ {a b : ArrayLink} {w : U64}, G a → Rest linkTakes now a b →
      linkTakes.LayerInst.wake b = ok w → now.val < w.val)
    (g : G s) (run : Silent linkTakes now s n s') : n ≤ silentMeasure now s + 1 := by
  induction run with
  | nil => omega
  | @step a b c m st rest ih =>
    have gb := keepStep g st
    cases st with
    | taken e => exact absurd e (LinkLayerTop.pull_ne_taken _ _ _)
    | unsent e u =>
      have := ih gb
      have := unsent_measure_lt (ground g) e u
      omega
    | deferred e d =>
      have := deferred_ends (ground gb) (deferred_held d) restLater gb rest
      omega
  | rest re ew le _ _ _ =>
    have := restLater g re ew
    omega

/-- **The silent moves of the Ethernet link at one time are bounded**, on
any states `G` that are `NhGround`, kept by every `Step` at `now`, and on
which a poll that finds nothing leaves a later wake. -/
theorem silent_le {G : ArrayLink → Prop} {s s' : ArrayLink} {now : U64} {n : Nat}
    (ground : ∀ {a : ArrayLink}, G a → NhGround a)
    (early : now.val < U64.max / 2)
    (keepStep : ∀ {a b : ArrayLink} {sent : Bool}, G a → Step linkTakes now a sent b → G b)
    (restLater : ∀ {a b : ArrayLink} {w : U64}, G a → Rest linkTakes now a b →
      linkTakes.LayerInst.wake b = ok w → now.val < w.val)
    (g : G s) (run : Silent linkTakes now s n s') : n ≤ silentTicks := by
  -- the bound holds at every time; `early` is the shape `NoHangs.silent` asks
  have _atAnyTime := early
  have := silent_le_measure ground keepStep restLater g run
  have := silentMeasure_le (now := now) (ground g)
  unfold silentTicks
  omega

#print axioms silent_le

end LinkNoHangs
