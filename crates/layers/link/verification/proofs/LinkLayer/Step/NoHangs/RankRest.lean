import LinkLayer.Lemmas.NoHangs.RankPrepare
import LinkLayer.Lemmas.NoHangs.RankPull
import LayerNoHangs

/-! # No rest of the link raises `nhRank`

A `Rest` is `prepare` answering nothing, then `pull` answering nothing.
Neither raises the rank (`prepare_rank`, `pull_rank`), so no rest does
(`rank_rest`, the second clause of `NoHangs.wakes`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

set_option linter.unusedVariables false in
/-- **No rest of a due link raises the rank.** -/
theorem rank_rest {s s' : lm.State} {now w : U64} (g : NhGround s) (early : now.val < U64.max / 2)
    (ew : lm.takes.LayerInst.wake s = ok w) (due : w.val ≤ now.val)
    (rest : Rest lm.takes now s s') : nhRank s' ≤ nhRank s := by
  obtain ⟨c, q, inv, -, -⟩ := g
  obtain ⟨s₁, hp, hpull⟩ := rest
  obtain ⟨r1, ⟨q1, inv1⟩, hn1⟩ := prepare_rank inv hp
  have le : min now.val (U64.max - 1) ≤ s₁.now.val := by rw [hn1]; omega
  exact Nat.le_trans (pull_rank inv1 le hpull) r1

#print axioms rank_rest

end LinkNoHangs
