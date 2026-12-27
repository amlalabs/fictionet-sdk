import LinkLayer.Top.Form.Rule

/-! # The empty log of the link's form is recoverable at time `0` -/

set_option autoImplicit false

namespace LinkLayerForm

/-- The empty log of `linkConfigRfc c₀` is recoverable at time `0`: `linkConfigInit c₀` is already
`Done`. -/
theorem link_recoverable_start (c₀ : _root_.Link.Calls.Config) :
    (linkConfigRfc c₀).Recoverable [] 0 := by
  refine ⟨[], (fun _ h => by cases h), (fun _ h => by cases h),
    linkConfigInit c₀, .nil rfl, ?_⟩
  change _root_.Link.Calls.Done
    (effectiveConfig c₀ ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, _root_.Link.Calls.State.initial c₀⟩)
    (_root_.Link.Calls.State.initial c₀)
  rw [effectiveConfig_start]
  refine ⟨⟨rfl, fun _ h => by cases h⟩, rfl, rfl, fun _ => ?_⟩
  refine ⟨rfl, rfl, (fun _ h => by cases h), ?_, ?_, ⟨rfl, rfl⟩⟩
  · intro _ _ h; simp [_root_.Link.Calls.State.initial] at h
  · intro _; rfl

#print axioms link_recoverable_start

end LinkLayerForm
