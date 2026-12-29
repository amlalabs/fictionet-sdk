import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Top.Form.BareIp.Rel

/-! # The clock of a bare IP link -/

open Aeneas Aeneas.Std Result
open LinkLayerState LinkLayerBareIp

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A bare IP link's clock moves by a tick. -/
theorem BareIpConfigRel.tick_to {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv}
    {h : LinkCrossed} (rel : BareIpConfigRel c₀ s l h) (now : U64) :
    ∃ ticks : List _root_.Link.Calls.Ev, (OnlyTime (LinkEffect.advancedNow s.now now).val ticks ∧
        .tick (LinkEffect.advancedNow s.now now).val ∈ ticks) ∧
      BareIpConfigRel c₀ (LinkEffect.advancedLink s now) (l ++ ticks.map .normal) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨-, -, step, inv⟩ := bare_tick body.inv now
  have after := body.extend_normal (s' := LinkEffect.advancedLink s now)
    (LinkLayerProgress.runs_single_step step) inv body.used_le (xs := [])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  rw [List.append_nil] at after
  exact ⟨[.tick (LinkEffect.advancedNow s.now now).val],
    ⟨fun e member => .inl (List.mem_singleton.mp member), List.mem_singleton_self _⟩, _, after⟩

#print axioms BareIpConfigRel.tick_to

end LinkLayerForm
