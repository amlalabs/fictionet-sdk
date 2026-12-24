import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent

/-! # The message a step makes owed is the one its event names

A step for a refused IPv6 datagram, for an IPv6 packet with a wrong header, or for the end of an IPv6
reassembly, adds to the owed messages the one its event carries, and no other. So what holds of that
one holds of every message the step makes owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {now : Nat} {t : U64} {address sg6 : Option U128}
  {owe : Option StackBoundary.Frame}

theorem handBack6_owed {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.handBack6 now p link why owe) t address sg6) st') :
    st'.q.owed = st.q.owed ++ owe.toList := by
  cases address with
  | some d =>
    obtain ⟨⟨_, _, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
    obtain ⟨_, rfl⟩ := taken
    rfl
  | none =>
    cases sg6 with
    | none =>
      obtain ⟨⟨⟨_, q', taken, rfl⟩, -⟩, -, -⟩ := step
      obtain ⟨_, rfl⟩ := (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 taken
      rfl
    | some gw =>
      obtain ⟨⟨_, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
      obtain ⟨_, rfl⟩ := taken
      rfl

theorem reject6_owed {p : List UInt8} {group : Bool} {e : Ipv6Error}
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.reject6 now p group e owe) t address sg6) st') :
    st'.q.owed = st.q.owed ++ owe.toList := by
  cases address with
  | some d =>
    obtain ⟨⟨_, _, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
    obtain ⟨_, rfl⟩ := taken
    rfl
  | none =>
    cases sg6 with
    | none =>
      obtain ⟨⟨⟨_, q', taken, rfl⟩, -⟩, -, -⟩ := step
      obtain ⟨_, rfl⟩ := (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 taken
      rfl
    | some gw =>
      obtain ⟨⟨_, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
      obtain ⟨_, rfl⟩ := taken
      rfl

theorem expireReasm6_owed {k : Key}
    (step : IpNativeRoutedStep c₀ st (routedEv6 (.expireReasm6 now k owe) t.val sg6) st') :
    st'.q.owed = st.q.owed ++ owe.toList := by
  cases sg6 with
  | none =>
    obtain ⟨⟨⟨_, q', taken, rfl⟩, -⟩, -, -⟩ := step
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 taken
    rfl
  | some gw =>
    obtain ⟨⟨_, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
    obtain ⟨_, _, _, _, _, _, rfl⟩ := taken
    rfl

/-- What holds of the message an event carries holds of all that its step makes owed. -/
theorem owed_only {before after more : List StackBoundary.Frame} {P : StackBoundary.Frame → Prop}
    (step : after = before ++ owe.toList) (named : ∀ f, owe = some f → P f)
    (added : after = before ++ more) : ∀ f ∈ more, P f := by
  have same : more = owe.toList := List.append_cancel_left (added.symm.trans step)
  subst same
  intro f member
  exact named f (Option.mem_toList.mp member)

#print axioms handBack6_owed
#print axioms reject6_owed
#print axioms expireReasm6_owed
#print axioms owed_only

end StackGlue.Poll
