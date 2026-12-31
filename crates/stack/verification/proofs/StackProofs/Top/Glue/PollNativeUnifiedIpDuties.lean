import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! What IP's log still needs to be finished in time, IP does by itself. Whenever a log that IP reaches can
be finished from `t` on, it can be finished by the timer, which ends the open reassemblies, and by the
messages IP owes. No call and no setting of the program is needed. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}

/-- **At every state of IP, a log that can be finished from `t` on can be finished so by the timer and by
the messages IP owes.** -/
theorem IpNativeUnifiedRel.finishes_of_recoverable {s : StackDriven.IpState im} {t : Nat}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (can : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t) :
    ∃ ext, (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e ∧ e.finishes = true) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From t ext ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Finished (l ++ ext) := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨_, _, _, finished⟩ := id can
  exact ipNativeRouted_finishes_of_not_overdue atSt.floor atSt.runs (.of_finishes finished)
    atSt.inv.heldNone (atSt.inv.owedFits atSt.mtu_eq_base) atSt.reportsGo t fun over =>
      ipNativeRouted_overdue_not_recoverable atSt.runsInit (fun k r inside _ => atSt.inv.sound k r inside) over can

#print axioms IpNativeUnifiedRel.finishes_of_recoverable

end StackGlue.Poll
