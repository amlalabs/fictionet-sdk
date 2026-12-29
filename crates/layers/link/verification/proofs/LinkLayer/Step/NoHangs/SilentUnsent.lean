import LinkLayer.Lemmas.NoHangs.Defs
import LinkLayer.Lemmas.NoHangs.Held
import LinkLayer.Lemmas.NoHangs.Tight
import LinkLayer.Top.Deps.WakeTight
import LinkLayer.Top.Nd.Bridge

/-! # Every `unsent` at one time lowers what the link can still offer

`tightMeasure now s` is `tightAt` at the clock a call at `now` moves the
link to: the frames owed, the ARP, Router and Neighbor Solicitations left,
and the tentative addresses whose solicitation was not refused at that
clock. `prepare` then `unsent` lowers it and leaves the link at that clock
(`LinkLayerTop.prepare_some_unsent_tight_lt`), so the next call at `now`
reads the same clock (`advancedNow_twice`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **`unsent` lowers what the link can still offer at one time.** -/
theorem unsent_tight_lt {s s₁ s' : lm.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {f : fictionet_interface_datagrams.SendRefusal}
    (g : NhGround s) (hp : lm.layer.prepare s now = ok (some hd, s₁))
    (hu : lm.layer.unsent s₁ now f = ok s') :
    tightMeasure now s' < tightMeasure now s := by
  obtain ⟨c, q, inv, hsol, -⟩ := g
  obtain ⟨hlt, hnow⟩ :=
    LinkLayerTop.prepare_some_unsent_tight_lt (LinkLayerNdBridge.topDeps c) now hd inv hsol hp f hu
  unfold tightMeasure
  rw [hnow, advancedNow_twice]
  exact hlt

#print axioms unsent_tight_lt

end LinkNoHangs
