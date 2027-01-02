import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollReturnsInsideSearch

/-! # Where the egress loop ends, the search for a message owed to the host itself finds none

`InsideSettled.first`: the search finds none once nothing owed is for the host itself. `egress_loop_inside_settled`: that is so
where the loop ends, also when the device refused a frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop IpLayerWire
open FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **Then `Stack::first_owed_inside` finds no message.** -/
theorem InsideSettled.first {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {h : Hosted} {s : stackOn! lm im} {st : IpEvolvedState}
    (settled : InsideSettled s) (at_ : RoutedAt (ipMem im) c₀ h s.ip st) :
    tx.Stack.first_owed_inside lm.mem im.mem s = ok s.ip.host.icmp.len := by
  obtain ⟨_, owes, leaves⟩ := settled
  obtain ⟨place, first, -⟩ := first_owed_inside_returns at_
  by_cases none_ : place = s.ip.host.icmp.len
  · exact none_ ▸ first
  obtain ⟨_, medium, apart⟩ := first_owed_inside_apart first none_
  obtain ⟨_, again, -, where_⟩ := first_owed_inside_reads at_ medium apart
  cases Library.ok_inj (first.symm.trans again)
  obtain ⟨f, message, self⟩ := where_.resolve_left none_
  obtain ⟨g, there, key⟩ := message.leaves_frame owes.owes
  obtain ⟨to_, is, goes⟩ := leaves g there
  obtain ⟨_, taken, means⟩ := at_.takes_itself to_
  rw [is, key] at means
  rw [StackEffect.Tx.turns_back_eq] at goes
  simp only [medium, apart, taken, bind_ok, means.mpr self, Bool.false_eq_true, ↓reduceIte] at goes
  cases Library.ok_inj goes

/-- What IP hears of room on the link changes nothing of that. -/
private theorem InsideSettled.told {im : IpMemory} {s : stackOn! lm im} {ip : StackDriven.IpState im} {lookups : Lookups}
    (settled : InsideSettled s)
    (heard : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
        (StackEffect.stackMem im) s.ip =
      ok ip) : InsideSettled { s with ip, lookups } := by
  obtain ⟨frames, ⟨owes, clock, routes, payload, later⟩, leaves⟩ := settled
  rw [unblocked_shape heard]
  exact ⟨frames, ⟨owes, clock, routes, payload, later⟩, leaves⟩

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp udpEmpty : Bool}

/-- **Nothing that IP owes is for the host itself where the loop ends**, also when a step of it answered Full. -/
theorem egress_loop_inside_settled (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) : InsideSettled out.ifaceState.stack :=
  (run.settles laws here (Settled := fun s => InsideSettled s.ifaceState.stack) (fun _ _ => {
    lower := fun here _ ran => (here.lower_step laws ran).2
    last := fun here _ ran => (here.lower_step laws ran).2
    clocks := fun here _ clocked => (here.clocks laws clocked).settled
    inner := fun here _ _ ran => (here.turn laws ran).settled
    gave := fun settled => settled
    quiet := fun settled _ => settled
    turn := fun here _ _ ran => have after := (here.turn laws ran).settled; ⟨after, fun _ => after⟩
    inside := fun here _ settles => (here.inside laws settles).2 })
    (fun here settled ran => (EgressEnd.settle_keeps (public_settle_keeps laws (Held := fun s => InsideSettled s.ifaceState.stack)
      (fun {s _} taken ⟨frames, owes, leaves⟩ => by
        have medium := taken.keeps_link (Kept := fun _ link => link.medium = s.ifaceState.stack.link.medium)
          (fun same ran => (LinkLayerTop.Later.want ran).medium.trans same) rfl
        exact ⟨frames, by rw [taken.frame]; exact owes, fun f left => have ⟨to_, named, away⟩ := leaves f left
          ⟨to_, named, (StackEffect.Tx.turns_back_reads (by rw [taken.frame]) medium to_).trans away⟩⟩)
      (fun turned settled => by
        cases turned with
        | turn => exact settled
        | told _ _ heard => exact settled.told heard)
      (fun _ settled => settled) (fun _ _ settled => settled)) ran ⟨here, settled⟩).2)
    fun here settles => (here.inside laws settles).2).2

#print axioms InsideSettled.first
#print axioms egress_loop_inside_settled

end StackGlue.Poll
