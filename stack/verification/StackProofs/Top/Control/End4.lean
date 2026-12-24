import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollControlEndV6
import StackProofs.Top.Glue.PollNativeEndRule4
import StackProofs.Top.Glue.PollNativeOwedHopTaken4

/-! # The timer ends a reassembly of either version

The end of an IPv4 reassembly about an address the host takes in owes a message to a first hop of its
own path. The other ends of one are events the text asks nothing of. With the IPv6 ends, every event
of the timer is explained, and a run of it extends a record in which every event is. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {past : List Nat} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

private theorem end6_key {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {now : Nat} {k : Key}
    {owe : Option StackBoundary.Frame} (step : Whole.Step cfg ch q (.expireReasm6 now k owe) q') :
    ∃ source destination id, k = .v6 source destination id := by
  obtain ⟨_, _, six, _⟩ := step; exact six

/-- The end of an IPv4 reassembly has all three. -/
theorem controlled_expire4 {now : Nat} {k : Key} (works : WorkingRoutes4 st) (step : IpNativeRoutedStep c₀ st e st')
    (ends : e.reasmEnd = some (now, k)) (four : ∀ source destination id, k ≠ .v6 source destination id) :
    Accounted c₀ past st e st' := by
  cases e with
  | orderedExpire4 => exact ⟨trivial, fun some_ => absurd rfl some_, trivial⟩
  | routedRedirect4 => cases ends
  | evolved e =>
    obtain ⟨moved, timeout, _⟩ := id step
    cases e with
    | normal ev =>
      obtain ⟨⟨_, _, host, -⟩, -⟩ := moved
      cases ev <;> first
        | (cases ends; done)
        | (cases timeout; done)
        | (cases ends
           obtain ⟨_, _, _, six⟩ := end6_key ((Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 host)
           exact absurd six (four _ _ _))
    | routed ev =>
      obtain ⟨_, _, _, _, _, _, whole, -⟩ := moved
      cases ev <;> first
        | (cases ends; done)
        | (cases timeout; done)
        | (cases ends
           obtain ⟨_, _, _, six⟩ := end6_key whole
           exact absurd six (four _ _ _))
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, _, taken, -⟩ := moved
      cases ev with
      | expireReasm4 now' _ _ =>
        refine ⟨trivial, fun _ more added f inside => ⟨now', .inr rfl, ?_⟩, trivial⟩
        obtain ⟨version4, first⟩ := taken_expire4_routed works step added f inside
        rw [ite_eq_right (by unfold version; omega)]
        exact first
      | expireReasm6 =>
        cases ends
        obtain ⟨_, _, _, six⟩ := end6_key (takenStep_plain rfl taken)
        exact absurd six (four _ _ _)
      | _ => cases ends
    | configuredExpire4 => cases timeout
    | _ => cases ends

/-- Every event of the timer has all three. -/
theorem TimerEvent.accounted (event : TimerEvent c₀ st e) (works : WorkingRoutes4 st)
    (step : IpNativeRoutedStep c₀ st e st') : Accounted c₀ past st e st' := by
  by_cases six : ∀ now k, e.reasmEnd = some (now, k) → ∃ source destination id, k = .v6 source destination id
  · exact event.controlled step six
  · simp only [not_forall, not_exists] at six
    obtain ⟨_, _, ends, four⟩ := six
    exact controlled_expire4 works step ends four

/-- A run of the timer extends a record in which every event is explained. -/
theorem TimerRun.control {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv} (works : WorkingRoutes4 st)
    (run : TimerRun c₀ st es st') (before : ControlRun c₀ start l st) : ControlRun c₀ start (l ++ es) st' := by
  have working := (run.working works).2
  clear run
  induction working with
  | nil here => subst here; rw [List.append_nil]; exact before
  | snoc _ step grown =>
    obtain ⟨explained, routed, arrived⟩ := step.2.2.accounted step.2.1 step.1
    rw [← List.append_assoc]
    exact .next grown step.1 explained routed arrived

/-- A run of the timer is a run of judged steps. -/
theorem TimerRun.judged {es : List IpNativeRoutedEv} (works : WorkingRoutes4 st) (run : TimerRun c₀ st es st') :
    Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st' :=
  runs_step_imp (fun one => ⟨one.1, fun _ _ => one.2.2.accounted one.2.1 one.1⟩) (run.working works).2

/-- The host's IPv4 routes are those of its table, and it knows of no failed router. -/
theorem IpNativeRoutedInv.working4 {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (routes4 : st.routes4 = r4) : WorkingRoutes4 { st with q := q } :=
  ⟨inv.paths.failed, s.host.routes4.to_slice, s.host.routes4_len, by
    rw [Array.val_to_slice]; exact inv.routes4Take.trans routes4.symm⟩

#print axioms controlled_expire4
#print axioms TimerEvent.accounted
#print axioms TimerRun.control
#print axioms TimerRun.judged
#print axioms IpNativeRoutedInv.working4

end StackGlue.Poll
