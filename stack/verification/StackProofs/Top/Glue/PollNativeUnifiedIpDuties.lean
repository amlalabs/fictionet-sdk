import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! What IP's log still needs to be finished in time, IP does by itself. Whenever a log that IP reaches can
be finished from `t` on, it can be finished by the timer, which ends the open reassemblies, and by the
messages IP owes. No call and no setting of the program is needed. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}

/-- A log that can be finished from `t` on can be finished so by the events of `finishes`. -/
theorem ipNativeRouted_finishes_of_recoverable {st : IpEvolvedState} {t : Nat}
    (run : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st)
    (sound : ∀ k r, (k, r) ∈ st.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (held : st.q.held = none) (owed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0)
    (can : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t) :
    ∃ ext, (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e ∧ e.finishes = true) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From t ext ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Finished (l ++ ext) := by
  obtain ⟨ext, _, _, ⟨_, inTime⟩⟩ := id can
  exact ipNativeRouted_finishes_of_not_overdue run
    (fun pre e post st' at_ eq before time =>
      inTime pre e (post ++ ext) st' at_ (by simp [eq, List.append_assoc]) before time)
    held owed t fun over => ipNativeRouted_overdue_not_recoverable run sound over can

/-- **At every state of IP, a log that can be finished from `t` on can be finished so by the timer and by
the messages IP owes.** -/
theorem IpNativeUnifiedRel.finishes_of_recoverable {s : StackDriven.IpState R MB} {t : Nat}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (can : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t) :
    ∃ ext, (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e ∧ e.finishes = true) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From t ext ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Finished (l ++ ext) := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact ipNativeRouted_finishes_of_recoverable atSt.runsInit
    (fun k r inside _ => atSt.inv.shadowRouted.sound k r inside) atSt.inv.shadowRouted.heldNone
    (fun f inside => by rw [← atSt.mtu_eq_base]; exact atSt.inv.shadowRouted.owedWire f inside) can

#print axioms ipNativeRouted_finishes_of_recoverable
#print axioms IpNativeUnifiedRel.finishes_of_recoverable

end StackGlue.Poll
