import ControlRun
import DnsControl
import UdpControl

namespace EndToEnd.Control
open DnsEngine.Satisfiable Ingress Aeneas.Std UdpClosed

def crossing (id : UInt8) (used : id = 1 ∨ id = 3) (ordinal : Nat) : Crossing (Reply.packet id) where
  delivery := Ingress.delivery .query
  datagram := Ingress.datagram .query
  receipt := Ingress.receipt .query
  wire := wwwAnswerBytes
  command := Reply.command
  outgoing := Reply.outgoing
  send := Reply.request
  offered := admitted
  replyOffered := admitted
  queryOrdinal := ordinal
  replyOrdinal := ordinal + 1
  fromIp := ip_to_udp .query
  toDns := udp_to_dns .query
  fromDns := ⟨rfl, serverResponse_writes⟩
  toUdp := rfl
  toIp := rfl
  payload := by rcases used with rfl | rfl <;> decide +kernel
  admitted := ⟨rfl, rfl, rfl⟩
  admittedReply := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
theorem controls : Controls history := by
  refine ⟨Reply.packet 1, Reply.packet 3, ordinal .malformed, crossing 1 (.inl rfl) (ordinal .first),
    crossing 3 (.inr rfl) (ordinal .repeatQuery),
    Reply.agent_answer 1 (.inl rfl), Reply.agent_answer 3 (.inr rfl), ?_, rfl⟩
  change List.Sublist _ schedule
  repeat first | exact List.Sublist.slnil | apply List.Sublist.cons_cons | apply List.Sublist.cons

/-- The UDP protocol relation on the observations of all seventeen Rust calls.
The IP provider supplies the source choice. Each input gets its specific
destination from the converted delivery on this same trace. -/
theorem udp_wire : ∀ o ∈ (udpCalls history).map Prod.snd,
    o.OnWireAt [serverAddress] udpConfig.requireChecksum := by
  obtain ⟨_, _, _, _, run, _⟩ := UdpControl.persistent
  apply (UdpSpec.run_refines_protocol_fixed udpConfig [serverAddress] services Reply.ip_below
    run ?_ ?_).1
  · intro i hi
    simp only [UdpControl.actions, UdpControl.sampleActions, UdpControl.sendAction,
      Ingress.listen, Ingress.incoming, List.mem_append, List.mem_cons, List.not_mem_nil,
      UdpSpec.Action.ipStep.injEq, Option.some.injEq, reduceCtorEq, false_or, or_false] at hi
    rcases hi with (rfl | rfl) | rfl <;> exact (rfl : serverAddress = serverAddress)
  · intro v hv
    simp [UdpControl.actions, UdpControl.sampleActions, UdpControl.sendAction,
      Ingress.listen, Ingress.incoming] at hv

/-- Data returned by the actual translated UDP calls, including acknowledgements
and all three reads, agree with the chronological world transcript. The same
initial DNS engine runs through both identical requests and the malformed one. -/
theorem control_run :
    Conforms history ∧
    (modelEngine.run (modelEngine.start modelConfig) ((dnsCalls history).map Prod.fst)).1 =
      (dnsCalls history).map Prod.snd ∧
    ∀ t, Reply.host.write (output t) = some (serverRoute, bytes t) := by
  obtain ⟨start, last, made, executed, udp, _⟩ := UdpControl.persistent
  exact ⟨⟨⟨start, last, made, executed⟩, network_execution, ⟨_, _, ip_initial, ip_execution⟩,
    ⟨_, udp⟩, ⟨_, DnsControl.persistent.1⟩⟩, congrArg Prod.fst DnsControl.persistent.2, writer⟩

#print axioms udp_wire
#print axioms control_run
end EndToEnd.Control
