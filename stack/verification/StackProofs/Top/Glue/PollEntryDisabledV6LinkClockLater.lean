import StackProofs.Top.Glue.PollEntryDisabledV6LinkClock
import LinkLayer.Step.DisabledV6Eth.Tick

/-! # Time passes with no call, on Ethernet without IPv6 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerDisabledV6Eth

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- The relation of the same Link at a later clock, for the whole range of the facade's clock. -/
theorem DisabledV6EthConfigRel.tick_to {c₀ : _root_.Link.Calls.Config} {s : StackDriven.LinkState}
    {later : U64} {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h)
    (le : s.now.val ≤ later.val) (cap : later.val < U64.max) :
    ∃ ticks : List _root_.Link.Calls.Ev,
      DisabledV6EthConfigRel c₀ { s with now := later } (l ++ ticks.map LinkConfigEv.normal) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨ticks, q, _, value, _, _, runs, silent, _, _, _, inv⟩ := disabled_tick body.inv later
  have clock : (if callNow later > s.now then callNow later else s.now) = later :=
    UScalar.eq_of_val_eq (by rw [value]; omega)
  rw [clock] at inv
  have none_ : ∀ {β : Type} (f : _root_.Link.Calls.Ev → List β), (∀ e ∈ ticks, f e = []) → ticks.flatMap f = [] :=
    fun f all => List.flatMap_eq_nil_iff.mpr all
  have after := body.extend_normal (xs := []) runs
    (by rw [none_ _ fun e found => (silent e found).1]; rfl)
    (by rw [none_ _ fun e found => (silent e found).2.1]; rfl)
    (by rw [none_ _ fun e found => (silent e found).2.2.1]; exact .nil)
    (by rw [none_ _ fun e found => (silent e found).2.2.2.1]; exact .nil)
    inv
  rw [List.append_nil] at after
  exact ⟨ticks, _, after⟩

theorem DisabledV6EthClockRel.later {c₀ : _root_.Link.Calls.Config} {s : StackDriven.LinkState}
    {target later : U64} {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthClockRel c₀ s target l h)
    (le : target.val ≤ later.val) (cap : later.val < U64.max) :
    ∃ ticks : List _root_.Link.Calls.Ev,
      DisabledV6EthClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h := by
  obtain ⟨ticks, after⟩ := rel.at_target.tick_to le cap
  exact ⟨ticks, rel.clock_le.trans le, after⟩

#print axioms DisabledV6EthClockRel.later

end StackGlue.Poll
