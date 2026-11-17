import SshSatisfiable.SessionWire

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def packets : List Packet := pktPart closed.output.tail

theorem packet_payloads : msgsOf packets = sendPayloads := rfl

theorem packet_stamps (i : Nat) (within : i < packets.length) :
    ∃ s, epochAt toyPrims .s2c [kexOutput]
      (epochIdxExcept [] (msgsOf packets) i) = some s ∧
      stampState packets[i] = some s := by
  have size : packets.length = 11 := rfl
  rw [size] at within
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | exact ⟨_, rfl, rfl⟩ | omega

theorem writer_bytes : impl.write closed.output = identLine config.identification ++ sendWire := by
  change greet config.identification ++ SshSpec.Satisfiable.packetBytes packets = _
  rw [packetBytes_encode_of_stamps packet_stamps, packet_payloads]
  have greeting : greet config.identification = identLine config.identification := by
    unfold greet
    rw [ite_eq_right (by decide)]
  rw [greeting]
  rfl

/-- The selected session records each received packet and each newly
committed send. All received packets in this session are processed. -/
noncomputable def stepEvents (n : Nat) : Trace :=
  let before := scheduleStates n
  let after := scheduleStates (n + 1)
  let received := match scheduleInputs n with
    | .receive p => [.recv before.receiveSequence.toNat p.message .processed]
    | _ => []
  received ++ ((after.output.drop before.output.length).filterMap fun out =>
    match out with | .packet p => some (.send p.message) | _ => none)

theorem session_trace : (List.range 59).flatMap stepEvents = events := by rfl

def inputPayload : Input → Bytes
  | .receive p => p.payload
  | _ => []

theorem session_delivery (n : Nat)
    (received : n ∈ [5, 6, 11, 12, 16, 20, 25, 30, 35, 38, 47]) :
    impl.deliver (scheduleStates n) (inputPayload (scheduleInputs n)) = scheduleInputs n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at received
  rcases received with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply deliver_of (by decide +kernel) (by apply ok_of_check; decide +kernel)

theorem receive_materials :
    MaterialsAt prims .c2s s12.receiveMaterial.toList [kexOutput] := by
  refine ⟨rfl, ?_⟩
  intro e m material
  rcases e with _ | e
  · have actual : s12.receiveMaterial.toList[0]? = s12.receiveMaterial := rfl
    rw [actual] at material
    rw [← material]
    rfl
  · have length : s12.receiveMaterial.toList.length = 1 := rfl
    have missing : s12.receiveMaterial.toList[e + 1]? = none :=
      List.getElem?_eq_none_iff.mpr (by omega)
    rw [missing] at material
    cases material

theorem session_reader : receivePayloads <+: impl.payloads s12.receiveMaterial.toList [] receiveWire := by
  have framed : DirectionWire SendPacket prims .c2s [kexOutput] ownLimits
      receivePayloads receiveWire [] true := by
    change DirectionWire SendPacket toyPrims .c2s [kexOutput] ownLimits
      receivePayloads receiveWire [] true
    have direction : SendDirectionOk toyPrims .c2s [kexOutput] ownLimits receivePayloads receiveWire :=
      receive_direction
    exact dw_allowEmpty direction
  exact obligations_prims.readComplete s12.receiveMaterial.toList [kexOutput] [] receiveWire
    receive_materials receivePayloads receiveWire [] (by simp) framed

#print axioms packet_stamps
#print axioms writer_bytes
#print axioms session_trace
#print axioms session_delivery
#print axioms session_reader

end SshSpec.Satisfiable.Session
