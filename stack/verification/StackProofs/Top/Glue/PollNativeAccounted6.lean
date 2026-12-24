import IpLayer.Top.OverPadded
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import StackProofs.Top.Glue.PollControlRunSteps

/-! # What an IPv6 arrival has to account for

`Explained`, `RoutedOwn` and `Arrived` of the event of one step. A step that makes no message owed and
is silent accounts for itself when the packet has a reason for silence.

Of an IPv6 arrival `Explained` asks something only when the event names an error, so that part of every lemma here is
empty. `RoutedOwn` asks
only about messages owed: where the step makes none, that part says just this. What the lemmas say of the
packet is in `Arrived`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- The messages of an arrival's event are those of the event of the rules. -/
theorem arrivalEv6_owedMade (ev : Whole.Ev) (t : U64) (address sg6 : Option U128) :
    owedMade (arrivalEv6 ev t address sg6) = owedMadeBy ev := by
  cases address <;> cases sg6 <;> rfl

/-- A whole packet for this host that is read to an upper layer or to a fragment is not one to drop whatever it is. -/
theorem not_dropped6 {cfg : HostConfig} {loopback : Bool} {p : List UInt8} (well : WellFormed6 p)
    (addressed : Addressed6 cfg p)
    (read : (∃ protocol position, walked cfg p = .upper protocol position) ∨ ∃ position field, walked cfg p = .fragment position field)
    (same : loopback = cfg.loopback) (short : limit6 p < 2 ^ 32) : ¬ Dropped6 cfg loopback p := by
  obtain ⟨long, version, whole⟩ := well
  rintro (truncated | bad | elsewhere | over | none_ | large)
  · rcases truncated with less | ⟨_, _, less⟩
    · omega
    · exact absurd whole (Nat.not_le.mpr less)
  · exact bad.2 version
  · rcases elsewhere with foreign | ⟨off, scope⟩
    · exact foreign addressed
    · have on := addressed.2.2.2.2.2 scope
      rw [← same, off] at on; cases on
  · rcases read with ⟨_, _, ends⟩ | ⟨_, _, ends⟩ <;>
      rcases OverPadded6.not_read over with ⟨_, _, _, other⟩ | other <;> cases ends.symm.trans other
  · rcases read with ⟨_, _, ends⟩ | ⟨_, _, ends⟩ <;> cases ends.symm.trans none_
  · exact Nat.not_le.mpr short large.1

/-- The step inside the event of an arrival, for the host with the address taken in and the static router
chosen. -/
theorem arrivalEv6_own_step {ev : Whole.Ev} {t : U64} {address sg6 : Option U128}
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 ev t address sg6) st') (ordinary : ¬ ev.Reconfig)
    (plain : sendsError6 ev = false := by rfl) :
    Whole.Step (hostConfigWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) none sg6) ipChoices st.q
      ev st'.q := by
  cases address with
  | some d =>
    obtain ⟨⟨_, _, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
    exact takenStep_plain plain taken
  | none =>
    rw [hostConfigTaking_none]
    cases sg6 with
    | none =>
      obtain ⟨⟨⟨_, q', taken, rfl⟩, -⟩, -, -⟩ := step
      have own := (Whole.hostStep_iff ordinary).1 taken
      rw [show hostConfigWithStatic (st.hostConfig c₀) none none = st.hostConfig c₀ by simp [hostConfigWithStatic]]
      exact own
    | some gw =>
      obtain ⟨⟨_, _, _, _, _, q', taken, rfl⟩, -, -⟩ := step
      exact taken

/-- Silence about a packet is accounted for when the packet has a reason for it. -/
theorem silent6_accounted {p : List UInt8} {mc : Bool} {t : U64} {address sg6 : Option U128} (past : List Nat)
    (silent : Silent6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) st.q st.q.aged p)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.recv6 p mc .none) t address sg6) st') :
    Accounted c₀ past st (arrivalEv6 (.recv6 p mc .none) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.recv6 p mc .none) t address sg6
  refine ⟨?_, fun _ more added f member => ?_, ?_⟩
  · simp only [StackAccept.Explained, event]
  · rw [ipNativeRoutedStep_owes_nothing step ((arrivalEv6_owedMade _ _ _ _).trans rfl) added] at member
    cases member
  · simp only [StackAccept.Arrived, event, taken]
    exact silent

#print axioms silent6_accounted

end StackGlue.Poll
