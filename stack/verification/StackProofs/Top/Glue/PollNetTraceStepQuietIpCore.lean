import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore

/-! # Quiet IP event bridge from `PreservesSix`

Every `IpNativeRoutedEv` that preserves `q.six` is quiet (neither `.commit`
nor `.setting`). -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The events that keep `q.six`. The commits and the settings calls are not among them. -/
def _root_.IpLayerTop.IpEvolvedEv.PreservesSix : IpEvolvedEv → Prop
  | .normal ev => ¬ ev.Reconfig
  | .routed .. => True
  | .taken .. => True
  | .routedWrap4 .. => True
  | .routedWrap6 .. => True
  | .configuredOut .. => True
  | .configuredOutUnsent .. => True
  | .configuredExpire4 .. => True
  | .commit .. => False
  | .setting .. => False
  | .configuredReconfig6 .. => False

/-- Any timed `IpEvolvedEv` keeps `q.six`. -/
theorem _root_.IpLayerTop.IpEvolvedEv.preservesSix_of_time_some {c₀ : Config} {e : IpEvolvedEv} {t : Nat}
    (ht : ipEvolvedTime c₀ e = some t) : e.PreservesSix := by
  cases e with
  | normal ev =>
    intro hr
    cases ev <;> simp [Whole.Ev.Reconfig] at hr
    all_goals cases ht
  | routed _ _ _ _ => trivial
  | taken _ _ _ _ _ => trivial
  | routedWrap4 _ _ _ _ _ _ => trivial
  | routedWrap6 _ _ _ _ => trivial
  | configuredOut _ _ => trivial
  | configuredOutUnsent _ _ => trivial
  | configuredExpire4 _ _ _ => trivial
  | commit _ => cases ht
  | setting _ => cases ht
  | configuredReconfig6 _ _ _ _ _ => cases ht

/-- The routed events that keep `q.six`. -/
def _root_.IpLayerTop.IpNativeRoutedEv.PreservesSix : IpNativeRoutedEv → Prop
  | .evolved ev => ev.PreservesSix
  | .orderedExpire4 .. => True
  | .routedRedirect4 .. => True

theorem _root_.IpLayerTop.IpNativeRoutedEv.preservesSix_of_time_some
    {c₀ : Config} {ev : IpNativeRoutedEv} {t : Nat}
    (timed : ipNativeRoutedTime c₀ ev = some t) : ev.PreservesSix := by
  cases ev with
  | evolved e => exact IpEvolvedEv.preservesSix_of_time_some timed
  | orderedExpire4 _ _ _ | routedRedirect4 => trivial

theorem ipEvQuiet_of_evolved_preservesSix {e : IpEvolvedEv} (h : e.PreservesSix) :
    IpEvQuiet (.evolved e) := by
  cases e
  case commit => exact h.elim
  case setting => exact h.elim
  case configuredReconfig6 => exact h.elim
  all_goals exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩

theorem ipEvQuiet_of_preservesSix {e : IpNativeRoutedEv} (h : e.PreservesSix) :
    IpEvQuiet e := by
  cases e with
  | evolved e' => exact ipEvQuiet_of_evolved_preservesSix h
  | orderedExpire4 _ _ _ => exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
  | routedRedirect4 _ _ _ _ _ _ _ => exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩

end StackGlue.Poll
