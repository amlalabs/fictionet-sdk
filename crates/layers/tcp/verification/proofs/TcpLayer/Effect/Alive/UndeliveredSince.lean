import FictionetLayerTcp.Groups.alive_Conn_undelivered_since
import Library

/-! # `Conn::undelivered_since`, the one place proofs read it

The start of the wait that the user timeout counts: the first probe that the peer has not answered while
its window is closed, else the first send of the segment (`undeliveredSince`). Nothing changes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The answer of `undelivered_since`. -/
def undeliveredSince (row : conn.Conn B E) : U64 :=
  if row.incarnation.send.window = 0#u64 ∧ row.incarnation.send.iss.val < row.incarnation.send.una.val then
    row.incarnation.retrans.probe_since
  else row.incarnation.retrans.retry_since

/-- The effect lemma of `Conn::undelivered_since`. -/
theorem undelivered_since_eq (row : conn.Conn B E) :
    alive.Conn.undelivered_since iR iM eR eM row = ok (undeliveredSince row) := by
  unfold alive.Conn.undelivered_since undeliveredSince
  simp only [gt_iff_lt, UScalar.lt_equiv, Bool.and_eq_true, decide_eq_true_eq]
  split <;> rfl

/-- Rows with one sender and one retransmission state wait since the same time. -/
theorem undeliveredSince_congr {row row' : conn.Conn B E} (send : row'.incarnation.send = row.incarnation.send)
    (retrans : row'.incarnation.retrans = row.incarnation.retrans) : undeliveredSince row' = undeliveredSince row := by
  unfold undeliveredSince
  rw [send, retrans]

/-- A SYN is no probe: it waits since it first went. -/
theorem undeliveredSince_of_syn {row : conn.Conn B E}
    (syn : row.incarnation.send.una = row.incarnation.send.iss) :
    undeliveredSince row = row.incarnation.retrans.retry_since := by
  simp [undeliveredSince, syn]

/-- The wait starts at one of the row's two clocks. -/
theorem le_undeliveredSince (row : conn.Conn B E) :
    min row.incarnation.retrans.retry_since.val row.incarnation.retrans.probe_since.val ≤ (undeliveredSince row).val := by
  unfold undeliveredSince
  split
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_left _ _

end TcpEffect
