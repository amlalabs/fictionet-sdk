import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps

/-! # Quiet IP event bridge from `PreservesSix`

Every `IpNativeRoutedEv` that preserves `q.six` is quiet (neither `.commit`
nor `.setting`). -/

open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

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
