import IpLayer.Top.Fragment.Arrive6Shows
import StackProofs.Top.Glue.PollNativeUnifiedIpCrossed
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
  | .groupOut .. => True
  | .groupOutUnsent .. => True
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
  | routedWrap4 _ _ _ _ _ => trivial
  | routedWrap6 _ _ _ _ => trivial
  | configuredOut _ _ => trivial
  | configuredOutUnsent _ _ => trivial
  | groupOut _ _ _ => trivial
  | groupOutUnsent _ _ _ => trivial
  | configuredExpire4 _ _ _ => trivial
  | commit _ => cases ht
  | setting _ => cases ht
  | configuredReconfig6 _ _ _ _ _ => cases ht

/-- The routed events that keep `q.six`. -/
def _root_.IpLayerTop.IpNativeRoutedEv.PreservesSix : IpNativeRoutedEv → Prop
  | .evolved ev => ev.PreservesSix
  | .orderedExpire4 .. | .routedRedirect4 .. | .inHost .. => True

theorem _root_.IpLayerTop.IpNativeRoutedEv.preservesSix_of_time_some
    {c₀ : Config} {ev : IpNativeRoutedEv} {t : Nat}
    (timed : ipNativeRoutedTime c₀ ev = some t) : ev.PreservesSix := by
  cases ev with
  | evolved e => exact IpEvolvedEv.preservesSix_of_time_some timed
  | orderedExpire4 | routedRedirect4 | inHost => trivial

theorem ipEvQuiet_of_evolved_preservesSix {apart : Prop} {e : IpEvolvedEv} (h : e.PreservesSix) :
    IpEvQuiet apart (.evolved e) := by
  cases e
  case commit => exact h.elim
  case setting => exact h.elim
  case configuredReconfig6 => exact h.elim
  all_goals exact ⟨⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩, rfl, nofun⟩

theorem ipEvQuiet_of_preservesSix {apart : Prop} {e : IpNativeRoutedEv} (h : e.PreservesSix) (taken : e.refusedInside = false)
    (crosses : StackAccept.insideOnly e = true → apart) : IpEvQuiet apart e := by
  cases e with
  | evolved e' => exact ipEvQuiet_of_evolved_preservesSix h
  | orderedExpire4 | routedRedirect4 | inHost => exact ⟨⟨nofun, nofun⟩, taken, crosses⟩

/-- An event outside the host is quiet, whether the host takes its own packets in or not. -/
theorem ipEvQuiet_of_outside {apart : Prop} {e : IpNativeRoutedEv} (h : e.PreservesSix)
    (outside : StackAccept.insideOnly e = false) :
    IpEvQuiet apart e :=
  ipEvQuiet_of_preservesSix h (taken_of_outside outside) fun inside => by cases outside.symm.trans inside

/-- The clock's own event is quiet. -/
theorem ipEvQuiet_of_between {apart : Prop} (c₀ : fictionet_layer_ip.Config) {now : Nat} {e : IpNativeRoutedEv}
    (between : Between now e) :
    IpEvQuiet apart e :=
  ipEvQuiet_of_outside (IpNativeRoutedEv.preservesSix_of_time_some (between.timed (c₀ := c₀))) (outside_of_between between)

end StackGlue.Poll
