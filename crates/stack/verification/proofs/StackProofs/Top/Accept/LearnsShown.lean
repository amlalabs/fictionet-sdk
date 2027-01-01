import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.CrossedLowerLeftOut

/-! # Learning a neighbour in the reached public run

The native teaching either records the supplied pair or leaves the ARP table
unchanged for a reason described by the earlier public record. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem CallRan.learns (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ a m, step.call = .learn4 a m →
      let address := FictionetSpec.Ip.natBytes 4 a.val
      let mac := m.val.map _root_.Link.ofWire
      .neighbour address mac ∈ (recordsSeen seen items).linkLog ∨ NotLearned s r address mac := by
  intro address mac teaches
  have said := c.ran.shown.said.symm.trans teaches
  have reached := c.stood.with_.reached
  have shown := c.low
  cases call <;> simp only [shownBy, ProgramCall.learn4.injEq, reduceCtorEq] at said
  case learnNeighbour4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    obtain ⟨rfl, rfl⟩ := said
    exact StackAcceptJoin.learned_or_refused_of_arp_record reached c.stood.with_.holds c.stood.starts
      c.stood.with_.records c.stood.with_.sizes.neighbours took shown.2

#print axioms CallRan.learns

end StackAccept
