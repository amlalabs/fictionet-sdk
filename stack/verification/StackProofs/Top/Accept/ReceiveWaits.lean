import StackProofs.Acceptance.Rules
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryReplay
import UdpLayer.Top.ReceiveStays

/-! # A datagram that a RECEIVE may give waits on the port of the slot asked

`receive_waits` reads this off UDP's run on record, by the layer's `receive_stays` and `receive_allowed_iff`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls UdpLayerTop UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem receive_waits {s : Settings} {run steps : List RetainedUdpEvent} {log : List UdpEv} {q : RunWithConfig}
    {asked slot : Usize} {out out' : Slice U8} {held : fictionet_interface_datagrams_with_ports.Held Usize}
    (ran : Rfc.Runs (udpConfiguredInit s.udpFacts) (RetainedUdpEvent.step s.udpFacts s.udpStart) run q)
    (past : Kept (udpRules s) udpReading run log)
    (kept : Kept (udpRules s) udpReading (run ++ steps) (log ++ [.above (.call (.inl (.inl (.Receive asked, out)))),
      .up (.answer (.inl (.inl (some (.Received slot (some held)), out'))))])) :
    heldOf held out'.val ∈ waitingOn q.res.udp.host (handlePort (publicUdpPortHistory log) asked) := by
  obtain ⟨silent, call, answer, _⟩ := past.step kept
  have call : steps.flatMap (udpRules s).above =
      [.inl (.receive (handlePort (publicUdpPortHistory log) asked) (some out.length))] := by
    refine call.trans ((publicUdpReading_above_layer log [.above (.call (.inl (.Receive asked, out)))]).trans ?_)
    change [udpPullReading.above (ups (publicUdpLayerItems log)) (.call (.inl (.Receive asked, out)))] = _
    rw [udpPullReading_above_call_inl, publicUdpPortHistory_eq]
    rfl
  have given : steps.flatMap (udpRules s).up = [.inl (.result (.received (some (heldOf held out'.val))))] := by
    generalize steps.flatMap (udpRules s).up = made at answer
    change List.Forall₂ udpReading.up [.answer (.inl (.inl (some (.Received slot (some held)), out')))] made at answer
    cases answer with
    | @cons _ up _ _ is none_ =>
      cases none_
      cases up with
      | inl up => exact congrArg (fun up => [Sum.inl up]) ((udpReading_up_iff (.answer (some (.Received slot (some held)), out')) up).mp is)
      | inr _ => exact (show False from is).elim
  have may := receive_stays (more := []) kept.allowed call given silent (by simpa using past.allowed) (by simp)
  rw [List.append_nil] at may
  exact (receive_allowed_iff ran).mp may

#print axioms receive_waits

end StackAccept
