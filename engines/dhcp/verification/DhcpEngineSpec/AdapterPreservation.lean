import DhcpEngineSpec.TranslatedCodec

/-! A sent datagram must come from the FIFO item actually drained by the
engine, with its real successor state. The model uses the translated receive
decoder and the specification encoder; these are not Rust engine proofs. -/

namespace DhcpEngineSpec.AdapterPreservation

theorem client_send_preserves (c : ClientConfig) (r : Entropy) (s : ClientState)
    (x : Send) (datagram : Dhcp.Interface.Outgoing)
    (drained : ((TranslatedCodec.client c).step r s .drain).1 = .output (some (.send x)))
    (encoded : (TranslatedCodec.client c).send x = some datagram) :
    ClientTransition c r s .drain (.output (some (.send x)))
      ((TranslatedCodec.client c).step r s .drain).2 ∧
    (∃ rest, s.outputs = .send x :: rest ∧
      ClientPump c r { s with outputs := rest } ((TranslatedCodec.client c).step r s .drain).2) ∧
    Interface.ClientDatagram x.message x.dest datagram := by
  have transition : ClientTransition c r s .drain (.output (some (.send x)))
      ((TranslatedCodec.client c).step r s .drain).2 := by
    change (Satisfiable.clientStep c r s .drain).1 = _ at drained
    change ClientTransition c r s .drain _ (Satisfiable.clientStep c r s .drain).2
    by_cases enabled : ∃ o t, ClientTransition c r s .drain o t
    · have chosen := Satisfiable.clientStep_spec enabled
      rw [drained] at chosen
      exact chosen
    · simp [Satisfiable.clientStep, enabled] at drained
  refine ⟨transition, ?_, (TranslatedCodec.client_obligations c).sendSound x datagram encoded⟩
  generalize ((TranslatedCodec.client c).step r s .drain).2 = after at transition ⊢
  cases transition with
  | step operation pump =>
    cases operation with
    | drain _ rest head => exact ⟨rest, head, pump⟩

theorem server_send_preserves (c : ServerConfig) (r : Entropy) (s : ServerState)
    (request : Dhcp.Message) (x : Send) (datagram : Dhcp.Interface.Outgoing)
    (drained : ((TranslatedCodec.server c).step r s .drain).1 = .output (some (.send x)))
    (encoded : (TranslatedCodec.server c).send request x = some datagram) :
    ServerTransition c r s .drain (.output (some (.send x)))
      ((TranslatedCodec.server c).step r s .drain).2 ∧
    (∃ rest, s.outputs = .send x :: rest ∧
      ((TranslatedCodec.server c).step r s .drain).2 = { s with outputs := rest }) ∧
    Interface.ServerDatagram request x.message x.dest datagram := by
  have transition : ServerTransition c r s .drain (.output (some (.send x)))
      ((TranslatedCodec.server c).step r s .drain).2 := by
    change (Satisfiable.serverStep c r s .drain).1 = _ at drained
    change ServerTransition c r s .drain _ (Satisfiable.serverStep c r s .drain).2
    by_cases enabled : ∃ o t, ServerTransition c r s .drain o t
    · have chosen := Satisfiable.serverStep_spec enabled
      rw [drained] at chosen
      exact chosen
    · simp [Satisfiable.serverStep, enabled] at drained
  refine ⟨transition, ?_, (TranslatedCodec.server_obligations c).sendSound request x datagram encoded⟩
  generalize ((TranslatedCodec.server c).step r s .drain).2 = after at transition ⊢
  cases transition with
  | drain _ rest head _ => exact ⟨rest, head, rfl⟩

#print axioms client_send_preserves
#print axioms server_send_preserves

end DhcpEngineSpec.AdapterPreservation
