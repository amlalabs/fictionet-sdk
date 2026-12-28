import FictionetLayerTcp.Groups.output_Conn_probing
import TcpLayer.Effect.Output.Waits

/-! # `Conn::probing`, the one place proofs read it

Text or the FIN waits for a closed window with nothing outstanding, once our SYN is acknowledged:
the row probes the window (RFC 9293 section 3.8.6.1). `probing` is the answer as a function of the
row. This is the only file that unfolds `output.Conn.probing`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row probes a closed window. -/
def probing (row : conn.Conn B E) : Bool :=
  (((row.incarnation.send.window = 0#u64) && (row.incarnation.send.max = row.incarnation.send.una)) &&
    (row.incarnation.send.una > row.incarnation.send.iss)) && waitsWith row (unsentOf row)

/-- The effect lemma of `probing`, the only proof that unfolds it. -/
theorem probing_eq (row : conn.Conn B E) :
    output.Conn.probing iR iM eR eM row = ok (probing row) := by
  unfold output.Conn.probing probing
  rw [waits_eq]
  split <;> simp_all only [Bool.true_and, Bool.false_and, Bool.not_eq_true]

theorem probing_iff {row : conn.Conn B E} : probing row = true ↔
    row.incarnation.send.window = 0#u64 ∧ row.incarnation.send.max = row.incarnation.send.una ∧
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∧ waitsWith row (unsentOf row) = true := by
  simp only [probing, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv, and_assoc]

/-- `probing` reads the send window, the send variables, the FIN and the octets held. -/
theorem probing_congr {row row' : conn.Conn B E}
    (window : row'.incarnation.send.window = row.incarnation.send.window)
    (max : row'.incarnation.send.max = row.incarnation.send.max)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (iss : row'.incarnation.send.iss = row.incarnation.send.iss)
    (next : row'.incarnation.send.next = row.incarnation.send.next)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (buffer : row'.send_buffer = row.send_buffer) : probing row' = probing row := by
  simp only [probing, waitsWith, finUnsent, unsentOf, window, max, una, iss, next, fin, buffer]

/-- `probing` reads the send variables and the count of octets held. -/
theorem probing_frame {row row' : conn.Conn B E} (send : row'.incarnation.send = row.incarnation.send)
    (len : row'.send_buffer.len = row.send_buffer.len) : probing row' = probing row := by
  simp only [probing, waitsWith, finUnsent, unsentOf, send, len]

/-- No probe with the peer's window open. -/
theorem probing_of_window {row : conn.Conn B E} (opened : row.incarnation.send.window ≠ 0#u64) :
    probing row = false :=
  Bool.eq_false_iff.mpr fun on => opened (probing_iff.mp on).1

/-- No probe with anything outstanding. -/
theorem probing_of_max_ne {row : conn.Conn B E}
    (flight : row.incarnation.send.max ≠ row.incarnation.send.una) : probing row = false :=
  Bool.eq_false_iff.mpr fun on => flight (probing_iff.mp on).2.1

/-- No probe before the SYN is acknowledged. -/
theorem probing_of_una_le_iss {row : conn.Conn B E}
    (unacked : row.incarnation.send.una.val ≤ row.incarnation.send.iss.val) : probing row = false :=
  Bool.eq_false_iff.mpr fun on => absurd (probing_iff.mp on).2.2.1 (by omega)

end TcpEffect
