import DhcpEngineSpec.Satisfiable
import DhcpDecode

/-! The receive boundary uses the translated Rust decoder and option
readers. These are receive interface proofs, not engine state refinement
or a proof of an encoder implementation. -/

namespace DhcpEngineSpec.TranslatedCodec

theorem rejects_op_mismatch : Interface.RejectsOpMismatch DhcpDecode.checkedDecoder := by
  intro b w accepted
  exact DhcpDecode.checkedDecoder_deliverable accepted

def receive (b : Dhcp.Bytes) : Option Message :=
  Interface.receiveWith DhcpDecode.checkedDecoder b

/-- Every accepted payload has the protocol reading the engine projects;
every conforming payload with an engine representation is accepted. -/
theorem receive_obligations :
    (∀ b m, receive b = some m →
      ∃ w, Interface.Deliverable b w ∧ Interface.ofWire w = some m) ∧
    (∀ b w m, Dhcp.Conforms b w → Interface.ofWire w = some m → receive b = some m) :=
  Interface.receiveWith_obligations DhcpDecode.checkedDecoder_correct rejects_op_mismatch

/-- Retain the existing specification model's transitions and encoder;
replace its receive parser with the translated decoder. -/
noncomputable def client (c : ClientConfig) : Interface.Client ClientState :=
  { Satisfiable.client c with receive := receive }

noncomputable def server (c : ServerConfig) : Interface.Server ServerState :=
  { Satisfiable.server c with receive := Satisfiable.serverReceive DhcpDecode.checkedDecoder }

theorem client_obligations (c : ClientConfig) : Interface.ClientObligations c (client c) where
  start := rfl
  step := fun _ _ _ _ _ _ _ enabled => Satisfiable.clientReport_spec enabled
  refuse := fun _ _ r st a _ _ disabled => by
    show (Satisfiable.clientReport c r st a).1 = none ∧ (Satisfiable.clientReport c r st a).2 = st
    rw [Satisfiable.clientReport_refused (s := st) disabled]
    exact ⟨rfl, rfl⟩
  supportsRealistic := fun _ _ => trivial
  admitsRealistic := fun _ _ _ _ _ _ _ _ => trivial
  receiveSound := receive_obligations.1
  receiveConforming := receive_obligations.2
  sendSound := (Satisfiable.client_obligations c).sendSound
  sendComplete := (Satisfiable.client_obligations c).sendComplete

theorem server_obligations (c : ServerConfig) : Interface.ServerObligations c (server c) where
  start := fun _ _ _ _ => rfl
  step := fun _ _ _ _ _ _ _ _ _ _ _ _ enabled => Satisfiable.serverReport_spec enabled
  refuse := fun _ _ r _ _ _ st a _ _ _ _ disabled => by
    show (Satisfiable.serverReport c r st a).1 = none ∧ (Satisfiable.serverReport c r st a).2 = st
    rw [Satisfiable.serverReport_refused (s := st) disabled]
    exact ⟨rfl, rfl⟩
  supportsRealistic := fun _ _ => trivial
  restoresRealistic := fun _ _ _ _ _ => trivial
  admitsRealistic := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  receiveSound := by
    intro i x accepted
    obtain ⟨m, projected, rfl⟩ := Option.map_eq_some_iff.1 accepted
    exact ⟨receive_obligations.1 _ _ projected, rfl, rfl⟩
  receiveConforming := by
    intro i w m conforms projected
    show Satisfiable.serverReceive DhcpDecode.checkedDecoder i = _
    unfold Satisfiable.serverReceive
    have accepted : Interface.receiveWith DhcpDecode.checkedDecoder i.payload = some m :=
      receive_obligations.2 _ _ _ conforms projected
    rw [accepted]
    rfl
  sendSound := (Satisfiable.server_obligations c).sendSound
  sendComplete := (Satisfiable.server_obligations c).sendComplete

#print axioms rejects_op_mismatch
#print axioms receive_obligations
#print axioms client_obligations
#print axioms server_obligations

end DhcpEngineSpec.TranslatedCodec
