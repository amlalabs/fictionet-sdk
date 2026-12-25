import StackProofs.Acceptance.ControlOwed
import StackProofs.Top.Glue.PollNativeEventOwesNothing

/-! # Events that make no message

`routed_of_none`: an event whose rule makes no message has none to route. `redirect4_explained`: a Redirect
makes none, and the text asks nothing of it. Neither says that the host was right to do what it did. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {p : List UInt8}
  {link : StackBoundary.LinkCast} {act : Icmp4Action} {now : Nat}

/-- An event whose rule makes no message makes none. -/
theorem owedMade_of_wholeEvent {ev : Whole.Ev} (is_ : wholeEvent e = some ev) (none_ : owedMadeBy ev = []) :
    owedMade e = [] := by
  unfold wholeEvent at is_
  split at is_ <;> cases is_ <;> first | exact none_ | rfl

/-- An event whose rule makes no message has none to route. -/
theorem routed_of_none {ev : Whole.Ev} (step : IpNativeRoutedStep c₀ st e st')
    (is_ : wholeEvent e = some ev) (none_ : owedMadeBy ev = []) : RoutedOwn c₀ st st' e := by
  intro _ more added f inside
  rw [ipNativeRoutedStep_owes_nothing step (owedMade_of_wholeEvent is_ none_) added] at inside
  cases inside

/-- A Redirect, whole or come in fragments, followed or not. The text asks nothing of this event;
the last clause says that it makes no message. -/
theorem redirect4_explained (past : List Nat) {key : Option Key} {sg : Option U32} {taken : RedirectTaking}
    (step : IpNativeRoutedStep c₀ st (.routedRedirect4 now key p link act sg taken) st') :
    Explained c₀ past st (.routedRedirect4 now key p link act sg taken) ∧
      RoutedOwn c₀ st st' (.routedRedirect4 now key p link act sg taken) ∧
      Arrived c₀ st (.routedRedirect4 now key p link act sg taken) ∧
      ∀ more, st'.q.owed = st.q.owed ++ more → more = [] :=
  ⟨trivial, fun some_ => absurd rfl some_, trivial, fun _ added => ipNativeRoutedStep_owes_nothing step rfl added⟩

end StackGlue.Poll
