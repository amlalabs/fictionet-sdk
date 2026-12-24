import StackProofs.Top.Glue.PollNativeAccounted6
import StackProofs.Top.Glue.PollNativeGatherReason6

/-! # A completed IPv6 reassembly that asks for a message

The packet it makes is an Echo Request, or has an error that ends its processing.
The host sends the message to a first hop of its own path, or has a reason for none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- The message for an error in a completed packet is the one its event carries. -/
theorem completeReasmReject6_owed {now : Nat} {k : Key} {full : List UInt8} {group : Bool} {e : Ipv6Error}
    {owe : Option StackBoundary.Frame} {t : U64} {address sg6 : Option U128}
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.completeReasmReject6 now k full group e owe) t address sg6) st') :
    st'.q.owed = st.q.owed ++ owe.toList := by
  cases address with
  | some d =>
    obtain ⟨⟨_, _, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := taken
    rfl
  | none =>
    cases sg6 with
    | none =>
      obtain ⟨⟨⟨_, q', taken, rfl⟩, -⟩, -, -⟩ := step
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
        (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 taken
      rfl
    | some gw =>
      obtain ⟨⟨_, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := taken
      rfl

/-- **The answer to an error in a completed packet is accounted for.** `clean`: with static routes to IPv6
networks the host has no IPv6 route from elsewhere. -/
theorem completeReasmReject6_accounted {now : Nat} {k : Key} {full : List UInt8} {group : Bool} {e : Ipv6Error}
    {owe : Option StackBoundary.Frame} {t : U64} {address sg6 : Option U128} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.completeReasmReject6 now k full group e owe) t address sg6) st')
    (reason : GatherReasonAt6 c₀ st (arrivalEv6 (.completeReasmReject6 now k full group e owe) t address sg6))
    (clean : IpNativeStaticRoutes6Clean st.routes6 st.q.paths) :
    Accounted c₀ past st (arrivalEv6 (.completeReasmReject6 now k full group e owe) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.completeReasmReject6 now k full group e owe) t address sg6
  have why := reason _ event
  rw [taken] at why
  obtain ⟨refused, went⟩ := why
  refine ⟨?_, fun _ more added f member => ⟨now, .inr ?_, ?_⟩, ?_⟩
  · simp only [StackAccept.Explained, event]
  · rw [arrivalEv6_time]; rfl
  · obtain rfl : more = owe.toList := List.append_cancel_left (added.symm.trans (completeReasmReject6_owed step))
    obtain ⟨six, hop⟩ := went clean f (Option.mem_toList.mp member)
    rw [ite_eq_left (show StackAccept.version f.bytes = 6 from six), taken]
    exact hop
  · simp only [StackAccept.Arrived, event, taken, Told6]
    exact ⟨refused.not_dropped rfl, refused.stops⟩

/-- **The answer to a completed Echo Request to an address of the host, or its absence, is accounted for.** -/
theorem completeReasmIcmp6_echo_accounted {now : Nat} {k : Key} {full : List UInt8} {group : Bool} {out : Upward}
    {act : Icmp6Action} {owe : List StackBoundary.Frame} {t : U64} {address sg6 : Option U128} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.completeReasmIcmp6 now k full group out act owe) t address sg6) st')
    (reason : GatherReasonAt6 c₀ st (arrivalEv6 (.completeReasmIcmp6 now k full group out act owe) t address sg6))
    (echo : EchoRequest6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) full)
    (clean : IpNativeStaticRoutes6Clean st.routes6 st.q.paths) :
    Accounted c₀ past st (arrivalEv6 (.completeReasmIcmp6 now k full group out act owe) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.completeReasmIcmp6 now k full group out act owe) t address sg6
  have why := reason _ event
  rw [taken] at why
  obtain ⟨went, absent⟩ := why echo clean
  obtain ⟨_, _, _, accepted, _, short, owes⟩ := completedIcmp6_read (arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig]))
  obtain ⟨position, walk, _⟩ := echo
  refine ⟨?_, fun _ more added f member => ⟨st.q.aged, .inl rfl, ?_⟩, ?_⟩
  · simp only [StackAccept.Explained, event]
  · obtain rfl : more = owe := List.append_cancel_left (added.symm.trans owes)
    obtain ⟨six, hop⟩ := went f member
    rw [ite_eq_left (show StackAccept.version f.bytes = 6 from six), taken]
    exact hop
  · simp only [StackAccept.Arrived, event, taken, Told6]
    exact ⟨not_dropped6 accepted.1 accepted.2.1 (.inl ⟨_, _, walk⟩) rfl short, fun _ => absent⟩

#print axioms completeReasmReject6_owed
#print axioms completeReasmReject6_accounted
#print axioms completeReasmIcmp6_echo_accounted

end StackGlue.Poll
