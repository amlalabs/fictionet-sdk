import DhcpEngineSpec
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

#print axioms rejects_op_mismatch
#print axioms receive_obligations

end DhcpEngineSpec.TranslatedCodec
