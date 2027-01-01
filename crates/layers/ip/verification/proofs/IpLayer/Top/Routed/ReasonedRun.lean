import IpLayer.Lemmas.Id4.SixOwes
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Runs.Counted4
import IpLayer.Top.Runs.LeftHops4

/-! # Steps with their reason, and the counters of IPv4 Identifications

`ReasonedRun` is a run of such steps, with the counters after each. An event about an IPv6 packet leaves them
(`routedEv_ids`). -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerId4 IpLayerOwedSource
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c c₀ : Config} {st st' : IpEvolvedState} {ev : Whole.Ev} {now : U64} {address : TakenAddress}
  {router : Option U128} {q q' : State} {i : Ids4}

/-- A run of steps with their reason, which takes the counters of Identifications from `i` to `i'`. -/
abbrev ReasonedRun (c₀ : Config) := CountedRun (ReasonedStep c₀) c₀

/-- A run of no step stays where it is. -/
theorem ReasonedRun.stays {es : List IpNativeRoutedEv} {i' : Ids4} (run : ReasonedRun c₀ st i es st' i')
    (none_ : es = []) : st' = st := by
  cases run.runs with
  | nil same => exact same
  | snoc _ _ => simp at none_

private theorem ids_of_plain6 (six : ev.Answers6) (plain : ∀ f ∈ owedMadeBy ev, Plain6 f.bytes) : IdsStep c q i ev q' i := by
  have owes : IdsOwe c q.owed i (owedMadeBy ev) i := .undrawn (.refl _) fun f made =>
    ite_eq_left (decide_eq_true ⟨(plain f made).long, (plain f made).version⟩)
  cases ev <;> first | exact six.elim | exact owes

/-- An event that owes nothing, or answers an IPv6 packet, leaves the counters. -/
theorem routedEv_ids (step : IpNativeRoutedStep c₀ st (routedEv ev now address router) st')
    (kind : ev.Silent4 ∨ ev.Answers6) : RoutedIds c₀ st i (routedEv ev now address router) st' i := by
  rcases kind with silent | six
  · unfold routedEv
    split
    · exact .still silent
    · cases router <;> exact .still silent
  have ⟨ordinary, reads, leaves⟩ : ¬ ev.Reconfig ∧ ev.readsIds4 = false ∧ touchesHops4 ev = false := by
    cases ev <;> first | exact six.elim | exact ⟨id, rfl, rfl⟩
  have own {cfg : HostConfig} {q q' : State} (step : Whole.Step cfg ipChoices q ev q') :
      ∀ f ∈ owedMadeBy ev, Plain6 f.bytes := fun _ =>
    takenStep_makes6 (cfg := cfg) leaves (by rw [takenStep_self]; exact step)
  unfold routedEv at step ⊢
  split at step
  · rename_i taken
    rw [ite_eq_left taken]
    obtain ⟨⟨_, _, _, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩, -⟩ := step
    exact ids_of_plain6 six fun _ => takenStep_makes6 leaves one
  · rename_i free
    rw [ite_eq_right free]
    cases router with
    | none =>
      obtain ⟨⟨⟨_, _, went, rfl⟩, -⟩, -⟩ := step
      exact ids_of_plain6 six (own ((Whole.hostStep_iff ordinary).1 (went.silentHost reads)))
    | some _ =>
      obtain ⟨⟨_, _, _, _, _, _, went, rfl⟩, -⟩ := step
      exact ids_of_plain6 six (own (went.silentStep ordinary reads))

end IpLayerTop
