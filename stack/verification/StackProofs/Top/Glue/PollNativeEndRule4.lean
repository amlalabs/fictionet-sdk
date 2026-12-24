import StackProofs.Top.Glue.PollNativeEndReason6
import StackProofs.Top.Glue.PollNativeRouter4Hop
import IpLayer.Top.Runs.TakenStep
import IpLayer.Lemmas.SpecFields.FragEvent4

/-! # The ends of a run of the timer are read with working IPv4 routes

An event of the timer changes neither the IPv4 routes nor the routers known to have failed. So when a
run of the timer starts with a native table and no failed router, each of its events does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

private theorem end4_paths {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {now : Nat} {k : Key}
    {owe : List StackBoundary.Frame} (step : Whole.Step cfg ch q (.expireReasm4 now k owe) q') : q'.paths = q.paths := by
  obtain ⟨_, facts⟩ := step_expire_reasm4_facts step
  rw [facts.state_eq]

private theorem end6_paths {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {now : Nat} {k : Key}
    {owe : Option StackBoundary.Frame} (step : Whole.Step cfg ch q (.expireReasm6 now k owe) q') : q'.paths = q.paths := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := step
  cases owe <;> rfl

/-- An event that ends a reassembly at its deadline leaves the paths and the IPv4 routes. -/
theorem step_end_keeps {x : Nat × Key} (step : IpNativeRoutedStep c₀ st e st') (ends : e.reasmEnd = some x) :
    st'.q.paths = st.q.paths ∧ st'.routes4 = st.routes4 := by
  cases e with
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | routedRedirect4 => cases ends
  | evolved e =>
    obtain ⟨moved, timeout, -⟩ := step
    cases e with
    | normal ev =>
      obtain ⟨⟨_, _, host, rfl⟩, -⟩ := moved
      cases ev <;> first
        | (cases ends; done)
        | exact ⟨end4_paths ((Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 host), rfl⟩
        | exact ⟨end6_paths ((Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 host), rfl⟩
    | routed ev =>
      obtain ⟨_, _, _, _, _, _, whole, rfl⟩ := moved
      cases ev <;> first | (cases ends; done) | exact ⟨end4_paths whole, rfl⟩ | exact ⟨end6_paths whole, rfl⟩
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, _, taken, rfl⟩ := moved
      cases ev <;> first
        | (cases ends; done)
        | exact ⟨end4_paths (takenStep_plain rfl taken), rfl⟩
        | exact ⟨end6_paths (takenStep_plain rfl taken), rfl⟩
    | configuredExpire4 => cases timeout
    | _ => cases ends

/-- An event of the timer leaves working IPv4 routes working. -/
theorem TimerEvent.keeps_routes (event : TimerEvent c₀ st e) (step : IpNativeRoutedStep c₀ st e st')
    (works : WorkingRoutes4 st) : WorkingRoutes4 st' := by
  have ended {x : Nat × Key} (ends : e.reasmEnd = some x) : WorkingRoutes4 st' := by
    obtain ⟨paths, routes⟩ := step_end_keeps step ends
    exact ⟨by rw [paths]; exact works.1, by rw [routes]; exact works.2⟩
  cases event with
  | clock =>
    obtain ⟨⟨⟨_, _, host, rfl⟩, -⟩, -⟩ := step
    obtain ⟨_, _, rfl⟩ := (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 host
    exact works
  | tooBig =>
    obtain ⟨⟨⟨_, _, host, rfl⟩, -⟩, -⟩ := step
    obtain ⟨_, _, _, _, rfl⟩ := (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 host
    exact works
  | end4 ends _ => exact ended ends
  | end6 _ => exact ended rfl
  | end6Over _ _ _ => exact ended rfl

/-- A run of the timer from working IPv4 routes has them at each of its events, and at its end. -/
theorem TimerRun.working {es : List IpNativeRoutedEv} (works : WorkingRoutes4 st) (run : TimerRun c₀ st es st') :
    WorkingRoutes4 st' ∧ Machines.Rfc.Runs (· = st)
      (fun a e b => IpNativeRoutedStep c₀ a e b ∧ WorkingRoutes4 a ∧ TimerEvent c₀ a e) es st' := by
  induction run with
  | nil here => subst here; exact ⟨works, .nil rfl⟩
  | snoc _ step grown =>
    obtain ⟨before, runs⟩ := grown
    exact ⟨step.2.keeps_routes step.1 before, runs.snoc ⟨step.1, before, step.2⟩⟩

#print axioms step_end_keeps
#print axioms TimerEvent.keeps_routes
#print axioms TimerRun.working

end StackGlue.Poll
