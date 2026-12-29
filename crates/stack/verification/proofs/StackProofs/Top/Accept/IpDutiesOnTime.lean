import StackProofs.Top.Accept.WakesForIpDuties
import StackProofs.Top.Glue.PollNativeUnifiedIpDuties

/-! # The events of an IP call are in time under IP's duties too

`ipDuties` counts a setting of the program as a call from above, so a log is finished in time under it only
by what IP does itself. Each call of IP keeps the deadlines of its rules, and leaves IP at a state whose
log IP finishes itself (`IpNativeUnifiedRel.finishes_of_recoverable`). So it keeps the deadlines of its
duties, at the same times. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

/-- Events that keep the deadlines of the rules keep them with the asked events counted as calls, when the
log they leave can be finished by events that nobody asks for. -/
theorem onTime_withAsked {E B U W D : Type} {rules : Machines.Rfc E B U W D} {asked : E → Bool}
    {l es : List E} {t t' : Nat} (onTime : OnTime rules l es t t')
    (itself : rules.Recoverable (l ++ es) t →
      ∃ ext, (∀ e ∈ ext, rules.Own e ∧ asked e = false) ∧ rules.From t ext ∧ rules.Finished (l ++ es ++ ext)) :
    OnTime (withAsked rules asked) l es t t' := fun can => by
  obtain ⟨ext, own, from_, finished⟩ := (withAsked_recoverable rules asked l t').mp can
  exact (withAsked_recoverable rules asked (l ++ es) t).mpr
    (itself (onTime ⟨ext, fun e inside => (own e inside).1, from_, finished⟩))

variable {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {l es : List IpNativeRoutedEv} {h : List IpEv}

/-- **The events of any call that leaves IP at `s` keep the deadlines of its duties wherever they keep those
of its rules.** -/
theorem ip_onTime_duties {s : StackDriven.IpState im} {t t' : Nat}
    (after : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es) h)
    (onTime : OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t') :
    OnTime (withAsked (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) ipAsked) l es t t' :=
  onTime_withAsked onTime fun can =>
    let ⟨ext, own, from_, finished⟩ := after.finishes_of_recoverable can
    ⟨ext, fun e inside => ⟨(own e inside).1, finishes_not_asked e (own e inside).2⟩, from_, finished⟩

#print axioms onTime_withAsked
#print axioms ip_onTime_duties

end StackAcceptJoin
