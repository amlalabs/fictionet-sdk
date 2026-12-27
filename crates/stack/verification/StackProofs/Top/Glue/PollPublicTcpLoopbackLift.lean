import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import TcpLayer.Lemmas.Data.General.Predicted.LiftAt

/-! # Sequence numbers read back from the wire

The loopback's ACKs name the receiver's position, or the one after it when a FIN is acknowledged. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The wire form of a position lifts back to the position. -/
theorem loopback_lift_same (base : U64) (wire : U32)
    (lo : 2 ^ 32 ≤ base.val) (hi : base.val < 2 ^ 62) (encode : seq.wire base = ok wire) :
    seq.lift_seq base wire = ok base := by
  obtain ⟨v, run, val⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec base wire hi)
  have same : v = base :=
    UScalar.eq_of_val_eq (val.trans (TcpLayerTopDataGeneralPredicted.lifted_self base wire lo encode))
  rwa [same] at run

/-- The wire form of the next position lifts to it, also where the 32 bits wrap. -/
theorem loopback_lift_next (base next : U64) (wire : U32)
    (bound : base.val < 2 ^ 62) (step : next.val = base.val + 1) (encoded : seq.wire next = ok wire) :
    seq.lift_seq base wire = ok next := by
  obtain ⟨value, run, read⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec base wire bound)
  rw [run]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [read]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  rw [TcpEffect.wire_val encoded, step]
  have distance : ((base.val + 1) % 4294967296 + 4294967296 - base.val % 4294967296) %
      4294967296 = 1 := by omega
  rw [distance]
  simp

#print axioms loopback_lift_same
#print axioms loopback_lift_next

end StackGlue.Poll
