import StackProofs.Top.Glue.PollEntryIpTakenAccept
import StackProofs.Top.Glue.PollNativeAccounted6

/-! # An ICMPv6 message that asks for nothing

An error, a Packet Too Big, an Echo Reply, a message with a wrong checksum and one of any other type owe
no answer. The event of the arrival is accounted for.

Not said here: an Echo Request. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- Only an Echo Request is owed an answer. -/
theorem answer6_owes_nothing {cfg : HostConfig} {ch : Choices} {now : Nat} {paths paths' : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)}
    {frags frags' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame} {had : Bool} {slots : Nat}
    (answer : Answer6 cfg ch now paths sent6 frags p position act owe frags' paths' had slots)
    (other : ¬ ((∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p position (limit6 p - position)) e) ∧
      ∃ c id sq data, icmp6Meaning (slice p position (limit6 p - position)) = some (.echoRequest c id sq data))) :
    owe = [] := by
  obtain ⟨good, bad⟩ := answer
  by_cases wrong : ∃ e, Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p position (limit6 p - position)) e
  · exact (bad wrong).2.1
  · have right := not_exists.mp wrong
    obtain ⟨x, refused, meaning, _, allowed, rest⟩ := good right
    cases act with
    | reply out =>
      exfalso
      clear rest
      cases x with
      | echoRequest c id sq data => exact other ⟨right, c, id, sq, data, meaning⟩
      | packetTooBig mtu quote =>
        simp only [Icmp6AllowedAction, Icmp6MessageAction] at allowed
        split at allowed
        · cases allowed.2
        · replace allowed := allowed.2
          repeat' split at allowed
          all_goals cases allowed
      | _ =>
        simp only [Icmp6AllowedAction, Icmp6MessageAction] at allowed
        replace allowed := allowed.2
        repeat' split at allowed
        all_goals cases allowed
    | toUpperLayer protocol message => cases message <;> exact rest.1
    | _ => exact rest.1

/-- **An ICMPv6 message that is no Echo Request owes no answer, and the event of its arrival is accounted
for.** `short`: the host takes no packet of 2^32 octets for a message. -/
theorem icmp6_not_echo_accounted {now : Nat} {t : U64} {address sg6 : Option U128} {p : List UInt8} {mc : Bool}
    {out : Upward} {act : Icmp6Action} {owe : List StackBoundary.Frame} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.icmp6 now p mc out act owe) t address sg6) st')
    (other : ¬ EchoRequest6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) p) (short : limit6 p < 2 ^ 32) :
    owe = [] ∧ Accounted c₀ past st (arrivalEv6 (.icmp6 now p mc out act owe) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.icmp6 now p mc out act owe) t address sg6
  obtain ⟨position, _, _, facts⟩ := step_icmp6_facts (arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig]))
  have accepted : Accepted6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) p 58 position :=
    ⟨facts.accepted.1, facts.accepted.2.1, by
      rw [← facts.accepted.2.2, walkFrom_same (cfg := hostConfigTaking (st.hostConfig c₀) { v6 := address })
        (other := hostConfigWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) none sg6) rfl rfl]⟩
  have nothing : owe = [] := answer6_owes_nothing facts.answer fun ⟨right, echo⟩ =>
    other ⟨position, accepted.2.2, accepted.1, right, echo⟩
  refine ⟨nothing, ?_, fun _ more added f member => ?_, ?_⟩
  · simp only [StackAccept.Explained, event]
  · rw [ipNativeRoutedStep_owes_nothing step ((arrivalEv6_owedMade _ _ _ _).trans nothing) added] at member
    cases member
  · simp only [StackAccept.Arrived, event, taken, Told6]
    exact ⟨not_dropped6 accepted.1 accepted.2.1 (.inl ⟨_, _, accepted.2.2⟩) rfl short, fun echo => absurd echo other⟩

/-- **The same of a message that came in fragments.** -/
theorem completeReasmIcmp6_not_echo_accounted {now : Nat} {k : Key} {t : U64} {address sg6 : Option U128}
    {p : List UInt8} {mc : Bool} {out : Upward} {act : Icmp6Action} {owe : List StackBoundary.Frame} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.completeReasmIcmp6 now k p mc out act owe) t address sg6) st')
    (other : ¬ EchoRequest6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) p) :
    owe = [] ∧ Accounted c₀ past st (arrivalEv6 (.completeReasmIcmp6 now k p mc out act owe) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.completeReasmIcmp6 now k p mc out act owe) t address sg6
  obtain ⟨position, _, _, read, answer, short, _⟩ := completedIcmp6_read (arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig]))
  have accepted : Accepted6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) p 58 position :=
    ⟨read.1, read.2.1, by
      rw [← read.2.2, walkFrom_same (cfg := hostConfigTaking (st.hostConfig c₀) { v6 := address })
        (other := hostConfigWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) none sg6) rfl rfl]⟩
  have nothing : owe = [] := answer6_owes_nothing answer fun ⟨right, echo⟩ =>
    other ⟨position, accepted.2.2, accepted.1, right, echo⟩
  refine ⟨nothing, ?_, fun _ more added f member => ?_, ?_⟩
  · simp only [StackAccept.Explained, event]
  · rw [ipNativeRoutedStep_owes_nothing step ((arrivalEv6_owedMade _ _ _ _).trans nothing) added] at member
    cases member
  · simp only [StackAccept.Arrived, event, taken, Told6]
    exact ⟨not_dropped6 accepted.1 accepted.2.1 (.inl ⟨_, _, accepted.2.2⟩) rfl short, fun echo => absurd echo other⟩

#print axioms icmp6_not_echo_accounted
#print axioms completeReasmIcmp6_not_echo_accounted

end StackGlue.Poll
