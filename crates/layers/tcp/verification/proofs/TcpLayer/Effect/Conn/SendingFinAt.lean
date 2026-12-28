import FictionetLayerTcp.Groups.conn_Sending_fin_at
import FictionetLayerTcp.Groups.seq_FAR

/-! # `Sending::fin_at`, the one place proofs read it

The sequence number of the FIN once sent, and `seq.FAR` before. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Where the FIN is: its sequence number once it was sent, or `seq.FAR`. -/
def sendingFinAt : conn.Fin → U64
  | .None => seq.FAR
  | .Queued => seq.FAR
  | .Sent «at» => «at»

/-- The effect lemma of `Sending::fin_at`. -/
theorem sending_fin_at_eq (send : conn.Sending) :
    conn.Sending.fin_at send = ok (sendingFinAt send.fin) := by
  unfold conn.Sending.fin_at
  cases send.fin <;> rfl

end TcpEffect
