import StackProofs.Acceptance.Rules
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryReplay
import UdpLayer.Top.ReceiveStays

/-! # A datagram that a RECEIVE may give waits on the port of the slot asked

`receive_given` reads the datagram off the events of the RECEIVE, and `receive_waits` its place off UDP's run on
record, by the layer's `receive_stays` and `receive_allowed_iff`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls UdpLayerTop UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- Two items that are read as a RECEIVE that gave a datagram are its call and its answer. -/
theorem receive_items {items : List UdpEv} {slot : Usize}
    {held : fictionet_interface_datagrams_with_ports.Held Usize} {octets options : List U8}
    (calls : udpCalls items = [.received slot held octets options]) (two : items.length = 2) :
    ∃ named out out', items = [.above (.call (.inl (.inl (.Receive slot, out)))),
      .up (.answer (.inl (.inl (some (.Received named (some held)), out'))))] ∧
        octets = out'.val.take held.datagram.data.val ∧
        options = (out'.val.drop held.datagram.data.val).take held.options.val := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp two
  unfold udpCalls at calls
  split at calls
  · rename_i call answer rest is
    cases is
    simp only [udpCalls, List.append_nil] at calls
    unfold udpCallOf at calls
    split at calls <;> (try split at calls) <;> cases calls
    exact ⟨_, _, _, rfl, rfl, rfl⟩
  · cases calls
  · rename_i is
    cases is
    unfold udpCalls at calls
    split at calls <;> simp_all [udpCalls]
  · cases calls

/-- What the events of a RECEIVE that gave a datagram hand up is that datagram. -/
theorem receive_given {s : Settings} {run steps : List RetainedUdpEvent} {log : List UdpEv} {asked slot : Usize}
    {out out' : Slice U8} {held : fictionet_interface_datagrams_with_ports.Held Usize}
    (past : Kept (udpRules s) udpReading run log)
    (kept : Kept (udpRules s) udpReading (run ++ steps) (log ++ [.above (.call (.inl (.inl (.Receive asked, out)))),
      .up (.answer (.inl (.inl (some (.Received slot (some held)), out'))))])) :
    steps.flatMap (udpRules s).up = [.inl (.result (.received (some (heldOf held out'.val))))] := by
  obtain ⟨_, _, answer, _⟩ := past.step kept
  generalize steps.flatMap (udpRules s).up = made at answer
  change List.Forall₂ udpReading.up [.answer (.inl (.inl (some (.Received slot (some held)), out')))] made at answer
  cases answer with
  | @cons _ up _ _ is none_ =>
    cases none_
    cases up with
    | inl up =>
      have is := (udpReading_up_iff (.answer (some (.Received slot (some held)), out')) up).mp is
      exact congrArg (fun up => [Sum.inl up]) is
    | inr _ => exact (show False from is).elim

theorem receive_waits {s : Settings} {run steps : List RetainedUdpEvent} {log : List UdpEv} {q : RunWithConfig}
    {asked slot : Usize} {out out' : Slice U8} {held : fictionet_interface_datagrams_with_ports.Held Usize}
    (ran : Rfc.Runs (udpConfiguredInit s.udpFacts) (RetainedUdpEvent.step s.udpFacts s.udpStart) run q)
    (past : Kept (udpRules s) udpReading run log)
    (kept : Kept (udpRules s) udpReading (run ++ steps) (log ++ [.above (.call (.inl (.inl (.Receive asked, out)))),
      .up (.answer (.inl (.inl (some (.Received slot (some held)), out'))))])) :
    heldOf held out'.val ∈ waitingOn q.res.udp.host (handlePort (publicUdpPortHistory log) asked) := by
  obtain ⟨silent, call, _, _⟩ := past.step kept
  have call : steps.flatMap (udpRules s).above =
      [.inl (.receive (handlePort (publicUdpPortHistory log) asked) (some out.length))] := by
    refine call.trans ((publicUdpReading_above_layer log [.above (.call (.inl (.Receive asked, out)))]).trans ?_)
    change [udpPullReading.above (ups (publicUdpLayerItems log)) (.call (.inl (.Receive asked, out)))] = _
    rw [udpPullReading_above_call_inl, publicUdpPortHistory_eq]
    rfl
  have may := receive_stays (more := []) kept.allowed call (receive_given past kept) silent
    (by simpa using past.allowed) (by simp)
  rw [List.append_nil] at may
  exact (receive_allowed_iff ran).mp may

#print axioms receive_given
#print axioms receive_waits

end StackAccept
