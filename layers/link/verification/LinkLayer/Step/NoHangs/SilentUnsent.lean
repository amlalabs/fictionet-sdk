import LinkLayer.Lemmas.NoHangs.Defs
import LinkLayer.Lemmas.NoHangs.Held
import LinkLayer.Lemmas.NoHangs.PrefixOwn
import LinkLayer.Lemmas.NoHangs.Unrefused
import LinkLayer.Top.Deps.Wake
import LinkLayer.Top.Deps.SilentAtRuns
import LinkLayer.Top.Nd.Bridge

/-! # Every `unsent` at one time lowers the silent measure

`silentMeasure now s = 5 * linkBurst s + unrefused tentative addresses`.
`MeetsRfc.progress` already has that an `unsent` lowers `linkBurst`, or
refuses the ready DAD solicitation (`LinkLayerTop.prepare_some_burst_lt`).
A fall of `linkBurst` outweighs the at most 4 unrefused addresses. A
refusal keeps `linkBurst` from the link `prepare` left (no higher than
before, `prepare_some_burst_lt` third conjunct), the prefix of `prepare`
does not raise the unrefused count (`settle_ownSum_le`), and the refusal
takes the refused address out of it (`dad_refused_unrefused`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- **`unsent` lowers the silent measure.** -/
theorem unsent_measure_lt {s s₁ s' : ArrayLink} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {f : fictionet_interface_datagrams.SendRefusal}
    (g : NhGround s) (hp : linkLayer.prepare s now = ok (some hd, s₁))
    (hu : linkLayer.unsent s₁ now f = ok s') :
    silentMeasure now s' < silentMeasure now s := by
  obtain ⟨c, q, inv, hsol, -⟩ := g
  have pb := LinkLayerTop.prepare_some_burst_lt (LinkLayerNdBridge.topDeps c) now hd inv hsol hp
  rcases pb.2.1 f s' hu with hlt | ⟨-, -, s1, s2, q', idx, o, settle, inv', hidx, ho, hst, hsent,
      hpass, hrun⟩
  · have := ownSum_unrefused_le (LinkEffect.advancedNow s'.now now) s'
    unfold silentMeasure
    omega
  · obtain ⟨hlb, -⟩ := LinkLayerTop.dad_refused_burst inv' idx hidx o ho hst hsent hpass hrun
    have hle := pb.2.2.1
    obtain ⟨hcount, hnow'⟩ := dad_refused_unrefused inv' idx hidx o ho hst hsent hpass hrun
    have k := LinkLayerDeferred.settle_keeps inv settle
    have a := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at a
    have e : s₁.now = LinkEffect.advancedNow s.now now := by rw [k.now_eq, ← a]; rfl
    have hT : LinkEffect.advancedNow s'.now now = s₁.now := by
      rw [hnow', e, advancedNow_twice]
    have hpre := settle_ownSum_le inv settle (unrefusedAt s₁.now) (unrefusedAt_tentOnly _)
    unfold silentMeasure
    rw [hT, ← e]
    omega

#print axioms unsent_measure_lt

end LinkNoHangs
