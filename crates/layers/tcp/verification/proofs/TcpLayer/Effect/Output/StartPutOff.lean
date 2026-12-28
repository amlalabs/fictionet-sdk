import FictionetLayerTcp.Groups.output_Conn_start_put_off
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Output.CountPutOff
import TcpLayer.Effect.Seq.Reached

/-! # `Conn::start_put_off`, the one place proofs read it

The retransmission timer starts at `now` for what the layer below put off, unless a hold has it, and the probes wait as
before the first. A persist timer that has not run out stops. Then the count starts (`putOffCounted`).
`start_put_off_eq` is the only proof that unfolds `output.Conn.start_put_off`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with its retransmission timer started, before the count starts. -/
def putOffStarted (self : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
    timers := { self.incarnation.timers with
      persist := if self.incarnation.timers.persist.val ≤ now.val ∧ self.incarnation.timers.persist.val < seq.FAR.val then
        self.incarnation.timers.persist else seq.FAR
      retransmit := if self.incarnation.ecn.timer_hold then self.incarnation.timers.retransmit
        else core.num.U64.saturating_add now (rtoMs self) }
    retrans := { self.incarnation.retrans with
      retry_since := now
      first_handoff := .Deferred
      probe_ms := 0#u64 } } }

/-- The effect lemma of `Conn::start_put_off`. -/
theorem start_put_off_eq (self : conn.Conn B E) (now : U64) :
    output.Conn.start_put_off iR iM eR eM self now = ok (putOffCounted (putOffStarted self now) now) := by
  unfold output.Conn.start_put_off putOffStarted
  rw [TcpLayerTier1.seq_reached_eq, bind_ok]
  simp only [decide_eq_true_eq, rto_ms_eq, bind_ok]
  split <;> split <;> simp only [bind_ok, count_put_off_eq] <;> rfl

end TcpEffect
