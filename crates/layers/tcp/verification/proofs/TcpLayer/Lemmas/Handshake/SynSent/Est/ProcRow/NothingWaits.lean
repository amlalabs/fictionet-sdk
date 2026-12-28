import TcpLayer.Inv.TopInv.RowDefs.DeferredFirst
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil

/-! # No user timeout runs once the SYN is acknowledged

A `<SYN,ACK>` that acknowledges our SYN acknowledges all that was sent, and a SYN that was sent is
no longer put off: nothing waits for delivery, so the user timeout (RFC 9293 section 3.8.3) is off. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstProcRow

theorem userTimeoutDeadline_syn_acked {B E : Type} {before after : conn.Conn B E}
    (acked : after.send.una.val = after.send.max.val)
    (handoff : after.retrans.first_handoff = before.retrans.first_handoff)
    (first : DeferredFirst before.retrans.first_handoff before.send.una before.send.max)
    (sent : before.send.una.val < before.send.max.val) (probes : after.probes_unanswered = 0#u8)
    (unprobed : after.retrans.probe_ms = 0#u64) :
    userTimeoutDeadline after = seq.FAR.val := by
  have none : TcpEffect.undelivered after = false := Bool.eq_false_iff.mpr fun waits =>
    (TcpEffect.undelivered_iff.mp waits).elim (fun more => more.ne acked)
      (·.elim (fun put => sent.ne (congrArg UScalar.val (first (handoff.symm.trans put)))) (absurd unprobed))
  simp [userTimeoutDeadline, none, probes]

end TcpLayerTopHandshakeSynSentEstProcRow
