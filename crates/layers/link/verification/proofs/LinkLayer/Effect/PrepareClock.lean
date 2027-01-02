import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.Deps.NdReady

/-! # The clock `prepare` leaves -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The clock after `prepare`'s timers and prune: the clock `advance` set. -/
private theorem settle_now {s₀ s1 s2 s3 : lm.State} {now : U64}
    (settle : LinkEffect.PrepareSettle lm.mem s₀ now s1 s2 s3) :
    s3.now.val = max s₀.now.val (min now.val (U64.max - 1)) := by
  have hadv := settle.advance
  have hnow1 : s1.now.val = max s₀.now.val (min now.val (U64.max - 1)) := by
    rw [advance_spec, ok.injEq] at hadv; rw [← hadv]
    exact advance_now_val s₀ now
  have h2 : s2.now = s1.now := by
    have timers := settle.timers
    cases timers with
    | due _ run => exact (timers_now_solicit run).1
    | early _ => rfl
  have h3 : s3.now = s2.now := by
    have prune := settle.prune
    cases prune with
    | owed _ run => exact (prune_owed_now_solicit run).1
    | empty _ => rfl
  rw [h3, h2]; exact hnow1

theorem prepare_now_eq {s₀ s : lm.State} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : lm.layer.prepare s₀ now = ok (o, s)) : s.now.val = max s₀.now.val (min now.val (U64.max - 1)) := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s₀ now = ok (o, s) at h
  cases (LinkEffect.prepare_effect lm.mem s₀ now o s).mp h with
  | asks settle _ ask | owed settle _ ask | rest settle _ ask => exact (congrArg (·.now.val) ask.frame).trans (settle_now settle)
  | held settle _ held => exact (congrArg (·.now.val) held.with_due).trans (settle_now settle)

theorem prepare_now_ge {s₀ s : lm.State} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : lm.layer.prepare s₀ now = ok (o, s)) : min now.val (U64.max - 1) ≤ s.now.val := by
  rw [prepare_now_eq h]; exact le_max_right _ _

end LinkLayerTop
