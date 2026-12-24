import StackProofs.Top.Glue.PollNativeGatherReason6
import StackProofs.Top.Glue.PollEntryIpTakenAccept
import StackProofs.Top.Glue.PollNativeAccounted6
import StackProofs.Top.Glue.PollNativeSweptGather6
import Ip.Facts.HeaderWalk

/-! # An IPv6 fragment the host keeps

It carries data that a slot has room for, its Fragment header starts by octet 128, and its datagram has a
reassembly or a slot is free. No reason to drop it holds, and the event of the arrival is accounted for. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- A fragment that has been kept had no reason to be dropped. -/
theorem Kept6.no_reason {cfg : HostConfig} {q : Whole.State} {p : Bytes} {position : Nat}
    (kept : Kept6 cfg q p position) (now : Nat) : ¬ IpLayerAcceptance.Runs.FragDrop6 cfg q now p position := by
  rintro (empty | far | ⟨long, _⟩ | ⟨absent, full, _⟩)
  · exact kept.first (.inl empty)
  · exact kept.first (.inr (.inl far))
  · exact kept.first (.inr (.inr long))
  · rcases kept.place with ⟨r, held⟩ | free
    · exact absent _ held rfl
    · omega

/-- **The event of a fragment the host keeps is accounted for.** -/
theorem frag6_accounted {now position field : Nat} {t : U64} {address sg6 : Option U128} {p : List UInt8}
    {mc : Bool} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.frag6 now p mc position field) t address sg6) st')
    (reason : GatherReasonAt6 c₀ st (arrivalEv6 (.frag6 now p mc position field) t address sg6)) :
    Accounted c₀ past st (arrivalEv6 (.frag6 now p mc position field) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.frag6 now p mc position field) t address sg6
  have kept := reason _ event
  rw [taken] at kept
  obtain ⟨_, well, addressed, read, _⟩ := arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig])
  have walk : walked (hostConfigTaking (st.hostConfig c₀) { v6 := address }) p = .fragment position field := by
    rw [walked, walkFrom_same (cfg := hostConfigTaking (st.hostConfig c₀) { v6 := address })
      (other := hostConfigWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) none sg6) rfl rfl]
    exact read
  refine ⟨?_, fun _ more added f member => ?_, ?_⟩
  · simp only [StackAccept.Explained, event]
  · rw [ipNativeRoutedStep_owes_nothing step ((arrivalEv6_owedMade _ _ _ _).trans rfl) added] at member
    cases member
  · simp only [StackAccept.Arrived, event, taken, Told6]
    exact ⟨not_dropped6 well addressed (.inr ⟨_, _, walk⟩) rfl
      (Nat.lt_of_le_of_lt (fragment_short walk) (by decide)), kept.no_reason _⟩

#print axioms frag6_accounted

end StackGlue.Poll
