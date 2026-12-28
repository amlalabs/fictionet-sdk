import TcpLayer.Lemmas.Emit.Sent.SentClocks

/-! # `Conn::sent` starts no deferred first handoff -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopEmitSentClocks

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A send starts no deferred first handoff. -/
theorem sent_handoff_deferred (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (put : sent.incarnation.retrans.first_handoff = .Deferred) :
    old.incarnation.retrans.first_handoff = .Deferred := by
  obtain ⟨end1, mid, clocks⟩ := sent_clocks run
  refine clocks.handoff ?_
  rcases clocks.tail with same | ⟨_, _, _, probed⟩
  · exact (congrArg (·.first_handoff) same).symm.trans put
  · have again := SentClocks.probed_again put probed
    exact ((congrArg (·.first_handoff) probed).trans (ite_eq_right again)).symm.trans put

end TcpLayerTopRowEmitRecords
