import StackProofs.Top.Glue.PollControlRunSteps

/-! # The events that are about no packet to be judged

A datagram sent, an owed message that leaves, a call or a report that changes the host, the clock,
and an IPv4 datagram or fragment that arrives without an ICMP message in it: they make no message,
and the text asks no reason of them. A report of a multicast group makes one, and the text says of it
what IP's rules do.

The end of an IPv4 reassembly by the host's routes, an IPv4 Redirect by them and a change of the settings
are no events of the rules' own (`wholeEvent` is none). The text asks nothing of them here: what holds of
their messages is in their step, which `ControlRun` asks for as well. -/

open Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

/-- The event makes no message, and is neither an IPv6 packet that arrived or was put together, nor
the end of an IPv6 reassembly, nor a refused datagram. -/
def plainEvent : Whole.Ev → Bool
  | .recv6 .. | .reject6 .. | .icmp6 .. | .frag6 .. | .completeReasm6 .. | .completeReasmIcmp6 ..
  | .completeReasmFrag6 .. | .completeReasmReject6 .. | .dropReasm6 .. | .expireReasm6 .. => false
  | .handBack4 .. | .handBack6 .. => false
  | .icmp4 .. | .completeReasmIcmp4 .. | .expireReasm4 .. => false
  | _ => true

/-- An event that is about no packet to be judged is accounted for. -/
theorem controlled_plain {c₀ : Config} {log : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (plain : ∀ ev, wholeEvent e = some ev → plainEvent ev = true) (quiet : e.leavesRoute = false) : Accounted c₀ log st e st' := by
  cases known : wholeEvent e with
  | none =>
    refine ⟨?_, fun some => absurd known some, ?_, .other (fun _ is_ => nomatch known.symm.trans is_),
      (fun _ _ _ _ _ is_ => nomatch known.symm.trans is_), quiet⟩
    · unfold Explained; rw [known]; trivial
    · unfold Arrived; rw [known]; trivial
  | some ev =>
    have kind := plain ev known
    refine ⟨?_, routedOwn_of_none step ?_, ?_, .other fun ev' is_ => ?_, fun _ _ _ _ _ is_ => ?_, quiet⟩
    · unfold Explained; rw [known]
      cases ev <;> trivial
    · have made : owedMadeBy ev = [] := by cases ev <;> first | rfl | cases kind
      cases e with
      | evolved e => cases e <;> cases known <;> first | exact made | rfl
      | orderedExpire4 => cases known
      | routedRedirect4 => cases known
    · unfold Arrived; rw [known]
      cases ev <;> trivial
    · cases Option.some.inj (known.symm.trans is_)
      cases ev <;> first | exact id | cases kind
    · cases known.symm.trans is_; cases kind

/-- A run of events about no packet to be judged is accounted for at each step. -/
theorem AccountedRun.of_plain {c₀ : Config} {st st' : IpEvolvedState} {es : List IpNativeRoutedEv}
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (plain : ∀ e ∈ es, ∀ ev, wholeEvent e = some ev → plainEvent ev = true) (quiet : ∀ e ∈ es, e.leavesRoute = false) :
    AccountedRun c₀ st es st' :=
  runs_step_mem run fun e inside _ _ step => ⟨step, fun _ => controlled_plain step (plain e inside) (quiet e inside)⟩

end StackGlue.Poll
