import LinkLayer.Effect.Unsent
import LinkLayer.Lemmas.NoHangs.RankEmit
import LinkLayer.Lemmas.NoHangs.RankPrepare

/-! # `unsent` does not raise `nhRank`

It notes a refused address test (`dad_refused_rank`), or prepares the frame again (`prepare_rank`) and writes it into
a buffer that goes nowhere (`emit_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **`unsent` does not raise the rank.** -/
theorem unsent_rank {c : _root_.Link.Calls.Config} {s s' : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {now : U64} {why : fictionet_interface_datagrams.SendRefusal} (run : lm.layer.unsent s now why = ok s') :
    nhRank s' ≤ nhRank s := by
  obtain ⟨⟨_, inv1⟩, same, -⟩ := advance_inv inv (LinkEffect.advance_eq lm.mem s now)
  rw [← same]
  cases LinkEffect.unsent_effect.mp run with
  | tested _ _ inside run => exact dad_refused_rank inv1 inside run
  | dropped _ run =>
    cases LinkEffect.drop_unsent_run run with
    | kept prepared => exact (prepare_rank inv1 prepared).1
    | written prepared _ emitted =>
      obtain ⟨lower, ⟨_, inv2⟩, -⟩ := prepare_rank inv1 prepared
      exact (emit_rank inv2 emitted).trans lower

end LinkNoHangs
