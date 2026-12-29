import LinkLayer.Lemmas.NoHangs.RankPrepare
import LinkLayer.Lemmas.NoHangs.RankEmit
import LinkLayer.Effect.Deferred
import LinkLayer.Top.Deps.TopDeps
import LayerNoHangs

/-! # No silent move of the link raises `nhRank`

A silent `Step` of the link is `prepare` answering a frame, then `unsent`
or `deferred` (a pull never answers `Taken`). `prepare` does not raise the
rank (`prepare_rank`), nor does `unsent` (`unsent_rank`), and `deferred`
moves only the clock and the deferral marks, which the rank does not read
(`rank_step`, the first clause of `NoHangs.wakes`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

set_option linter.unusedVariables false in
/-- **No silent move of a due link raises the rank.** -/
theorem rank_step {s s' : lm.State} {now w : U64} (g : NhGround s) (early : now.val < U64.max / 2)
    (ew : lm.takes.LayerInst.wake s = ok w) (due : w.val ≤ now.val)
    (st : Step lm.takes now s false s') : nhRank s' ≤ nhRank s := by
  obtain ⟨c, q, inv, -, -⟩ := g
  cases st with
  | taken h => exact absurd h (LinkLayerTop.pull_ne_taken s now s')
  | unsent hp hu =>
    rename_i s₁ hd f
    obtain ⟨r1, ⟨q1, inv1⟩, -⟩ := prepare_rank inv hp
    have hu' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s₁ now f =
        ok s' := hu
    exact Nat.le_trans (unsent_rank inv1 hu') r1
  | deferred hp hd =>
    rename_i s₁ hd'
    obtain ⟨r1, -, -⟩ := prepare_rank inv hp
    have e := LinkEffect.deferred_eq lm.mem s₁ now
    have h' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred lm.mem s₁ now =
        ok s' := hd
    rw [h', ok.injEq] at e
    subst e
    exact r1

#print axioms rank_step

end LinkNoHangs
