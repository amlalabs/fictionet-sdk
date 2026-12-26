import FictionetLayerTcp.Groups.alive_Conn_end_half_open
import Library
import TcpLayer.Effect.Alive.HalfOpenPassive
import TcpLayer.Effect.Seq.Sub0

/-! # `Conn::end_half_open`, the one place proofs read it

It ends a listener's half-open connection whose user timeout is over (`halfOpenOver`), and says whether it did. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The user timeout of a listener's half-open connection is over at `now`: its SYN,ACK is not acknowledged and was
due again. -/
def halfOpenOver (row : conn.Conn B E) (now : U64) : Bool :=
  (((halfOpenPassive row && (row.settings.user_timeout_ms != seq.FAR)) &&
    (row.incarnation.retrans.retransmissions != 0#u8)) &&
    (row.incarnation.send.max > row.incarnation.send.una)) &&
    (core.num.U64.saturating_sub now row.incarnation.outstanding_since >= row.settings.user_timeout_ms)

theorem halfOpenOver_iff (row : conn.Conn B E) (now : U64) :
    halfOpenOver row now = true ↔ halfOpenPassive row = true ∧ row.settings.user_timeout_ms ≠ seq.FAR ∧
      row.incarnation.retrans.retransmissions ≠ 0#u8 ∧ row.incarnation.send.una.val < row.incarnation.send.max.val ∧
      row.settings.user_timeout_ms.val ≤ now.val - row.incarnation.outstanding_since.val := by
  simp only [halfOpenOver, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc, gt_iff_lt, ge_iff_le,
    UScalar.lt_equiv, UScalar.le_equiv, Library.u64_saturating_sub_val, ne_eq]

theorem end_half_open_eq (row : conn.Conn B E) (now : U64) :
    alive.Conn.end_half_open iR iM eR eM row now =
      if halfOpenOver row now then do
        let ended ← alive.Conn.delete_timed_out iR iM eR eM row .UserTimeout
        ok (true, ended)
      else ok (false, row) := by
  unfold alive.Conn.end_half_open
  simp only [bind_ok, half_open_passive_eq, sub0_eq]
  change (if halfOpenOver row now = true then (do
      let ended ← alive.Conn.delete_timed_out iR iM eR eM row .UserTimeout
      ok (halfOpenOver row now, ended)) else ok (halfOpenOver row now, row)) = _
  cases halfOpenOver row now <;> rfl

end TcpEffect
