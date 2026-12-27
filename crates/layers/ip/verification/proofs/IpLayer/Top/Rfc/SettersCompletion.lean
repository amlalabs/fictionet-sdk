import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.AcquisitionCompletion
import IpLayer.Top.Rfc.Setters

/-! # The setter calls at the total IP call boundary

A taken loopback, `any_ip` or reassembly time-out call completes with unit; a refused time-out answers
`refused`. Each keeps the extended reading, and projecting the new history keeps the ordinary
one. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- One native `any_ip` call returns unit and preserves the extended reading. -/
theorem ipRelWithCompletion_set_any_ip
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEvWithCompletion}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls)
    (now : U64) (on : Bool) :
    ∃ written, (ipTotalApi mem).call ip now (.anyIp on) = ok (.inr (), written) ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setAnyIp on])
        (calls ++ [.above (.call (.anyIp on)), .up (.answer (.inr ()))]) ∧
      let clock := (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now
      (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).At clock [.setAnyIp on] ∧
        OnTime (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) log [.setAnyIp on] clock clock := by
  obtain ⟨written, run, projected⟩ := ipRelHosts_set_any_ip configured live.1 now on
  have outer : IpRelHosts mem hosts c₀ e4 g4 g6 ct written
      (log ++ [.setAnyIp on])
      (List.filterMap forgetIpUnitEvent
        (calls ++ [.above (.call (.anyIp on)), .up (.answer (.inr ()))])) := by
    simpa only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      forgetIpUnitEvent, forgetIpUnitCompletion, Option.map_none] using projected
  obtain ⟨_, _, _, oldState, prior⟩ := live.1
  obtain ⟨c, e6, _, newState, readback⟩ := projected
  have atTime : (Whole.wholeAnyIds4 hosts ipChoices).At ((Whole.wholeAnyIds4 hosts ipChoices).clock log now)
      [.setAnyIp on] := by
    intro event member _ time
    obtain rfl := List.mem_singleton.mp member
    cases time
  have clockEq : (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now =
      (Whole.wholeAnyIds4 hosts ipChoices).clock log now := by
    simp only [Rfc.clock, ipRfcWithCompletion_latest]
  refine ⟨written, by simp [ipTotalApi, run], ⟨outer, ?_⟩, ?_, ?_⟩
  · have retained := live.2
    refine ⟨readback.kept.allowed, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, retained.below, tookBelow_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookBelow]
    · rw [List.flatMap_append, retained.above, tookAbove_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, ipReading, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookAbove]
    · rw [ups_append, Rfc.madeUp, List.flatMap_append]
      exact forall₂_append retained.up (.cons trivial .nil)
    · rw [downs_append, Rfc.madeDown, List.flatMap_append]
      exact forall₂_append retained.down .nil
  · rw [clockEq]
    exact atTime
  · rw [clockEq]
    exact IpLayerSend.onTime_of_runs mem hosts c e4 e6 g4 g6 ip written log _ oldState newState
      prior.runsInit prior.inv readback.host.now readback.runsInit readback.inv _ atTime

/-- One native loopback call returns unit and preserves the extended reading. -/
theorem ipRelWithCompletion_set_loopback
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEvWithCompletion}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls)
    (now : U64) (on : Bool) :
    ∃ written, (ipTotalApi mem).call ip now (.loopback on) = ok (.inr (), written) ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setLoopback on])
        (calls ++ [.above (.call (.loopback on)), .up (.answer (.inr ()))]) ∧
      let clock := (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now
      (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).At clock [.setLoopback on] ∧
        OnTime (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) log [.setLoopback on] clock clock := by
  obtain ⟨written, run, projected⟩ := ipRelHosts_set_loopback configured live.1 on
  have outer : IpRelHosts mem hosts c₀ e4 g4 g6 ct written
      (log ++ [.setLoopback on])
      (List.filterMap forgetIpUnitEvent
        (calls ++ [.above (.call (.loopback on)), .up (.answer (.inr ()))])) := by
    simpa only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      forgetIpUnitEvent, forgetIpUnitCompletion, Option.map_none] using projected
  obtain ⟨_, _, _, oldState, prior⟩ := live.1
  obtain ⟨c, e6, _, newState, readback⟩ := projected
  have atTime : (Whole.wholeAnyIds4 hosts ipChoices).At ((Whole.wholeAnyIds4 hosts ipChoices).clock log now)
      [.setLoopback on] := by
    intro event member _ time
    obtain rfl := List.mem_singleton.mp member
    cases time
  have clockEq : (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now =
      (Whole.wholeAnyIds4 hosts ipChoices).clock log now := by
    simp only [Rfc.clock, ipRfcWithCompletion_latest]
  refine ⟨written, by simp [ipTotalApi, run], ⟨outer, ?_⟩, ?_, ?_⟩
  · have retained := live.2
    refine ⟨readback.kept.allowed, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, retained.below, tookBelow_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookBelow]
    · rw [List.flatMap_append, retained.above, tookAbove_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, ipReading, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookAbove]
    · rw [ups_append, Rfc.madeUp, List.flatMap_append]
      exact forall₂_append retained.up (.cons trivial .nil)
    · rw [downs_append, Rfc.madeDown, List.flatMap_append]
      exact forall₂_append retained.down .nil
  · rw [clockEq]
    exact atTime
  · rw [clockEq]
    exact IpLayerSend.onTime_of_runs mem hosts c e4 e6 g4 g6 ip written log _ oldState newState
      prior.runsInit prior.inv readback.host.now readback.runsInit readback.inv _ atTime

/-- One native reassembly time-out call completes with unit when `reassemblyTimeoutOk` takes the
time-out and answers `refused` otherwise, and preserves the extended reading. -/
theorem ipRelWithCompletion_set_reassembly_timeout
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEvWithCompletion}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls)
    (now : U64) (ms : U64) :
    let answer : IpAnswerWithCompletion :=
      if reassemblyTimeoutOk ms.val then .inr () else .inl .refused
    let event : Whole.Ev := .setReassemblyTimeout ms.val (reassemblyTimeoutOk ms.val)
    ∃ written, (ipTotalApi mem).call ip now (.reassemblyTimeout ms) = ok (answer, written) ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written
        (log ++ [event])
        (calls ++ [.above (.call (.reassemblyTimeout ms)), .up (.answer answer)]) ∧
      let clock := (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now
      (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).At clock [event] ∧
        OnTime (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) log [event] clock clock := by
  intro answer event
  obtain ⟨written, run, projected⟩ := ipRelHosts_set_reassembly_timeout configured live.1 ms
  have outer : IpRelHosts mem hosts c₀ e4 g4 g6 ct written
      (log ++ [event])
      (List.filterMap forgetIpUnitEvent
        (calls ++ [.above (.call (.reassemblyTimeout ms)), .up (.answer answer)])) := by
    cases hacc : reassemblyTimeoutOk ms.val <;>
      simpa only [answer, event, hacc, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        forgetIpUnitEvent, forgetIpUnitCompletion, Option.map_none, Option.map_some,
        Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] using projected
  obtain ⟨_, _, _, oldState, prior⟩ := live.1
  obtain ⟨c, e6, _, newState, readback⟩ := projected
  have atTime : (Whole.wholeAnyIds4 hosts ipChoices).At ((Whole.wholeAnyIds4 hosts ipChoices).clock log now)
      [event] := by
    intro event' member _ time
    obtain rfl := List.mem_singleton.mp member
    cases time
  have clockEq : (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now =
      (Whole.wholeAnyIds4 hosts ipChoices).clock log now := by
    simp only [Rfc.clock, ipRfcWithCompletion_latest]
  refine ⟨written, ?_, ⟨outer, ?_⟩, ?_, ?_⟩
  · cases hacc : reassemblyTimeoutOk ms.val <;> simp [ipTotalApi, run, answer, hacc]
  · have retained := live.2
    refine ⟨readback.kept.allowed, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, retained.below, tookBelow_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookBelow, event]
    · rw [List.flatMap_append, retained.above, tookAbove_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, ipReading, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookAbove,
        event]
    · rw [ups_append, Rfc.madeUp, List.flatMap_append]
      refine forall₂_append retained.up ?_
      cases hacc : reassemblyTimeoutOk ms.val
      · simp only [answer, event, hacc]; exact .cons trivial .nil
      · simp only [answer, event, hacc]; exact .cons trivial .nil
    · rw [downs_append, Rfc.madeDown, List.flatMap_append]
      refine forall₂_append retained.down ?_
      cases hacc : reassemblyTimeoutOk ms.val
      · simp only [event, hacc]; exact .nil
      · simp only [event, hacc]; exact .nil
  · rw [clockEq]
    exact atTime
  · rw [clockEq]
    exact IpLayerSend.onTime_of_runs mem hosts c e4 e6 g4 g6 ip written log _ oldState newState
      prior.runsInit prior.inv readback.host.now readback.runsInit readback.inv _ atTime

end IpLayerTop
