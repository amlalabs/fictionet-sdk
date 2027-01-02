import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.Id4.IdsOwe

/-! # The events that owe IPv6 packets draw no IPv4 Identification

What an event about an IPv6 packet owes are IPv6 packets (`step_owes6`), and those draw from no counter, so such an event
keeps the counters (`IdsStep.six`). -/

open fictionet_layer_ip IpLayerHost IpLayerOwedSource
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

/-- The events that answer an IPv6 packet. -/
def FictionetSpec.Ip.Host.Whole.Ev.Answers6 : Ev → Prop
  | .reject6 .. | .icmp6 .. | .handBack6 .. | .expireReasm6 .. | .completeReasmIcmp6 .. | .completeReasmReject6 .. => True
  | _ => False

namespace IpLayerId4

/-- What an event about an IPv6 packet owes are IPv6 packets from a unicast address of the host. -/
theorem step_owes6 {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev} (step : Step cfg ch q e q')
    (six : e.Answers6) : ∀ f ∈ e.owes, Sent6 cfg f := by
  intro f member
  cases e <;> try exact six.elim
  case reject6 =>
    have some_ := Option.mem_toList.mp member
    rcases step.1 with sent | silent
    · exact reject6_sent sent f some_
    · rw [silent.1] at some_; cases some_
  case icmp6 =>
    obtain ⟨_, _, _, _, accepted, answer, -⟩ := step
    exact answer6_held (c := q.cfg6 cfg) accepted.1 accepted.2.1 rfl answer f member
  case handBack6 =>
    have some_ := Option.mem_toList.mp member
    rcases step.1 with sent | silent
    · exact handBack6_sent sent f some_
    · rw [silent.1] at some_; cases some_
  case expireReasm6 =>
    obtain ⟨_, _, _, _, _, answer, -⟩ := step
    rw [Option.mem_toList.mp member] at answer
    obtain ⟨z, report, out, x, _, _, sent, rfl, bytes, _⟩ := answer
    exact report6_sent rfl sent bytes
  case completeReasmIcmp6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, accepted, answer, -⟩ := step
    exact answer6_held (c := q.cfg6 cfg) accepted.1 accepted.2.1 rfl answer f member
  case completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, answer, -⟩ := step
    have some_ := Option.mem_toList.mp member
    rcases answer with sent | silent
    · exact reject6_sent sent f some_
    · rw [silent.1] at some_; cases some_

/-- An event about an IPv6 packet keeps the counters. -/
theorem IdsStep.six {cfg : HostConfig} {c : Config} {q q' : State} {i i' : Ids4} {e : Ev}
    (step : Step cfg ipChoices q e q') (six : e.Answers6) (idle : i.Idle i') : IdsStep c q i e q' i' := by
  have none_ : ∀ f ∈ e.owes, owedDatagram4 ipChoices f = none := fun f member =>
    have sent := step_owes6 step six f member
    ite_eq_left (decide_eq_true ⟨sent.long, sent.version⟩)
  have owes : IdsOwe c q.owed i e.owes i' := .undrawn idle none_
  cases e <;> first | exact six.elim | exact owes

/-- The event that takes an IPv6 packet from below keeps the counters. -/
theorem IdsStep.taken6 {H : Hosts} {cfg : HostConfig} {c : Config} {q q' : State} {i i' : Ids4} {e : Ev}
    {packet : List UInt8} {group : Bool} {grows : Prop} (step : LossyStep grows cfg ipChoices q e q')
    (below : (wholeAnyIds4 H ipChoices).below e = [.input (.ipv6 packet group)]) (idle : i.Idle i') :
    IdsStep c q i e q' i' := by
  cases e <;> first
    | exact .six step.kept trivial idle
    | exact .silent rfl idle
    | cases below

end IpLayerId4
