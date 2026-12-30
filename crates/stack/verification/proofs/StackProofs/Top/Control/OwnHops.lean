import IpLayer.Top.Runs.LegalHops
import IpLayer.Top.Runs.RestStep
import IpLayer.Top.Runs.Unheld6
import StackProofs.Top.Control.PublicRecord

/-! # Where a message that IP owes goes

In a record in which every event is accounted for, each message goes by its own route when it is made, so it goes to a
station of its own family (`OwnHops`), and no router at a broadcast address gets it (`LegalHops`). While the host holds no IPv6
address, an IPv6 message goes to a group (`Unheld6`). The later fragments that go next are of the datagram whose fragment left last
on the link (`RestFollows`). -/

open Aeneas.Std
open FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
  {e : IpNativeRoutedEv}

private theorem rule_whole {ev : FictionetSpec.Ip.Host.Whole.Ev} {address : TakenAddress} (rule : e.rule = some (ev, address)) :
    wholeEvent e = some ev := by
  cases e with
  | evolved e => cases e <;> cases rule <;> rfl
  | inHost => cases rule; rfl
  | _ => cases rule

theorem AccountedLog.own_hops (run : AccountedLog c₀ start log st) (begins : ∀ {st}, start st → OwnHops st) :
    OwnHops st := by
  induction run with
  | nil made => exact begins made
  | @next _ st _ e _ step accounted before =>
    have own : OwnGateways (st.hostConfig c₀) := before.gateways
    have seen : OwnGateways (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e))) := by
      unfold seenBy; split <;> exact own
    refine before.step step (fun ev _ rule four f member long version => ?_)
      fun ev _ rule adds f member long version => ?_
    · have asks : Asks4 ev := by cases ev <;> trivial
      obtain ⟨_, -, -, first⟩ := accounted.2.2.2.1.routed ev (rule_whole rule) asks f member version
      exact (orderedFirstHop_own first seen before.routes (key4_own long)).octets
    · obtain ⟨_, -, _, host, first⟩ := accounted.2.1 (by simp [rule_whole rule]) _ adds f member
      rw [StackAccept.version, ite_eq_left version] at first
      refine orderedFirstHop_own first ?_ before.routes (key6_own long)
      rcases host with rfl | ⟨-, rfl⟩
      · exact seen
      · exact own

theorem AccountedLog.legal_hops (run : AccountedLog c₀ start log st) (none_ : ∀ {st}, start st → st.q.owed = []) : LegalHops c₀
    st := by
  induction run with
  | nil made => intro f inside; rw [none_ made] at inside; cases inside
  | next _ step accounted before =>
    refine before.step step fun ev _ rule four f member version => ?_
    obtain ⟨_, -, -, first⟩ := accounted.2.2.2.1.routed ev (rule_whole rule) (by cases ev <;> trivial) f member version
    rw [frameKey4 version]
    exact legal_of_broadcast4 (by unfold seenBy; split <;> rfl) first.legal

theorem AccountedLog.unheld6 (run : AccountedLog c₀ start log st) (begins : ∀ {st}, start st → OwnHops st)
    (none_ : ∀ {st}, start st → st.q.owed = []) : Unheld6 st := by
  induction run with
  | nil made => intro _ f inside; rw [none_ made] at inside; cases inside
  | next run step _ before => exact before.step (run.own_hops begins) step

theorem AccountedLog.rest_follows (run : AccountedLog c₀ start log st) (begins : ∀ {st}, start st → OwnHops st)
    (none_ : ∀ {st}, start st → st.q.owed = []) : RestFollows (log.flatMap owedOnLink).getLast? st.q.owed := by
  induction run with
  | nil made => rw [none_ made]; exact .of_new trivial
  | next run step accounted before =>
    rw [List.flatMap_append, List.flatMap_singleton, List.getLast?_append]
    exact before.step (run.own_hops begins) accounted.2.2.2.2.2.clean step

end StackGlue.Poll
