import IpLayer.Top.OverPadded
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import StackProofs.Top.Glue.PollControlRunSteps

/-! # What an IPv6 arrival has to account for

`Explained`, `RoutedOwn` and `Arrived` of the event of one step. A step that makes no message owed and
is silent accounts for itself when the packet has a reason for silence.

`Explained` asks nothing of any IPv6 arrival, so that part of every lemma about one is empty. `RoutedOwn` asks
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

/-- A packet put together from fragments has fewer than 2^32 octets: a datagram that is too long is not completed. -/
theorem rebuilt6_short {r : Reassembly} {n code : Nat} {z : Zero} {body full : List UInt8} (finished : Finished r n z)
    (short : ¬ r.TooLong) (bytes : Reassembles r.fragments n body) (whole : full = rebuildEcn6 z body code)
    (well : WellFormed6 full) : limit6 full < 2 ^ 32 := by
  have fits := finished.payload_fits short
  have inside : limit6 full ≤ full.length := well.2.2
  have size : full.length = z.header.length + n := (congrArg List.length whole).trans (by
    rw [← bytes.1]; simp [rebuildEcn6, rebuild])
  omega

/-- What the rules say of an ICMPv6 message put together from fragments and its answer. -/
theorem completedIcmp6_read {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {now : Nat} {k : Key} {full : List UInt8}
    {group : Bool} {out : Upward} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    (step : Whole.Step cfg ch q (.completeReasmIcmp6 now k full group out act owe) q') :
    ∃ position paths frags, Accepted6 cfg full 58 position ∧
      Answer6 (q.cfg6 cfg) ch now q.paths q.sent6 q.sent6Frag full position act owe frags paths true q.pmtu6Slots ∧
      limit6 full < 2 ^ 32 ∧ q'.owed = q.owed ++ owe := by
  obtain ⟨_, _, _, _, _, _, _, _, short, finished, bytes, _, whole, _, _, position, paths, frags, accepted, answer, rfl⟩ := step
  exact ⟨position, paths, frags, accepted, answer, rebuilt6_short finished short bytes whole accepted.1, rfl⟩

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

/-- **A fragment dropped for a full table is accounted for.** It has the reason of `FragDrop6` for one: it is of no
datagram that has a slot, no slot is free, and none is past its deadline. `after`: the text reads the deadlines
at the clock of the last aging, which is not after the arrival. -/
theorem dropFull6_accounted {p : List UInt8} {mc : Bool} {now : Nat} {t : U64} {address sg6 : Option U128}
    (past : List Nat) (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.dropFull6 now p mc) t address sg6) st')
    (after : st.q.aged ≤ now) :
    Accounted c₀ past st (arrivalEv6 (.dropFull6 now p mc) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.dropFull6 now p mc) t address sg6
  obtain ⟨_, ⟨position, ⟨_, _, ⟨field, walk⟩, queueable⟩, full, used⟩, _⟩ :=
    arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig])
  refine ⟨?_, fun _ more added f member => ?_, ?_⟩
  · simp only [StackAccept.Explained, event]
  · rw [ipNativeRoutedStep_owes_nothing step ((arrivalEv6_owedMade _ _ _ _).trans rfl) added] at member
    cases member
  · simp only [StackAccept.Arrived, event, taken, Told6]
    refine .inr (.inr ⟨position, field, ?_, ?_, .inr (.inr (.inr
      ⟨fun e held => (used e held).1, full, fun e held => Nat.lt_of_le_of_lt after (used e held).2⟩))⟩)
    · rw [walked, walkFrom_same (cfg := hostConfigTaking (st.hostConfig c₀) { v6 := address })
        (other := hostConfigWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) none sg6) rfl rfl]
      exact walk
    · exact (queueable_same (by rfl)).mp queueable

#print axioms silent6_accounted
#print axioms dropFull6_accounted

end StackGlue.Poll
