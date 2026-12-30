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
  unfold tx.Stack.turns_back fictionet_layer_ip.Ip.loopback at goes
  simp only [medium, apart, taken, bind_ok, means.mpr self, Bool.false_eq_true, ↓reduceIte] at goes
  cases Library.ok_inj goes

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty : Bool}

/-- **Nothing that IP owes is for the host itself where the loop ends**, also when a step of it answered Full. -/
theorem egress_loop_inside_settled (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) : InsideSettled out.ifaceState.stack :=
  (run.settles laws here (Settled := fun s => InsideSettled s.ifaceState.stack) (fun _ _ => {
    lower := fun ⟨⟨_, at_, _⟩, settled⟩ _ ran => laws.lower_settled ran at_ settled
    drained := fun here _ drain => (here.drained laws drain).settled
    pull := fun settled _ => settled
    pullTurn := fun settled _ => settled
    quiet := fun settled _ => settled
    turn := fun here _ _ ran => have after := (here.turn laws ran).settled; ⟨after, fun _ => after⟩
    inside := fun here _ settles => (here.inside laws settles).2 })
    { lookups := fun turned settled => by
        cases turned with
        | turn => exact settled
        | told _ heard =>
          obtain ⟨frames, ⟨owes, clock, routes, payload, later⟩, leaves⟩ := settled
          rw [unblocked_shape heard]
          exact ⟨frames, ⟨owes, clock, routes, payload, later⟩, leaves⟩
      textWaits := fun _ settled => settled
      runTimers := fun _ settled => settled }
    fun here settles => (here.inside laws settles).2).2

#print axioms InsideSettled.first
#print axioms egress_loop_inside_settled

end StackGlue.Poll
