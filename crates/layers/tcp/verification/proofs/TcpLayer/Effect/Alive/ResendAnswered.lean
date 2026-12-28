import FictionetLayerTcp.Groups.alive_Conn_resend_answered

/-! # `Conn::resend_answered`, the one place proofs read it

Whether the peer answered what last went again into its closed window. With nothing in flight
`probe_since` alone tells whether it answers the probes, and this says no. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The peer answered what last went again into its closed window, and that is not acknowledged yet. -/
def resendAnswered (row : conn.Conn B E) : Bool :=
  (match row.incarnation.probe_answered with | .No => false | .Yes => true) &&
    (row.incarnation.send.max != row.incarnation.send.una)

theorem resendAnswered_iff {row : conn.Conn B E} : resendAnswered row = true ↔
    row.incarnation.probe_answered = .Yes ∧ row.incarnation.send.max ≠ row.incarnation.send.una := by
  unfold resendAnswered
  cases row.incarnation.probe_answered <;> simp

/-- `resendAnswered` reads the mark and what is in flight. -/
theorem resendAnswered_congr {row row' : conn.Conn B E}
    (mark : row'.incarnation.probe_answered = row.incarnation.probe_answered)
    (max : row'.incarnation.send.max = row.incarnation.send.max)
    (una : row'.incarnation.send.una = row.incarnation.send.una) :
    resendAnswered row' = resendAnswered row := by
  unfold resendAnswered
  rw [mark, max, una]

theorem resendAnswered_frame {row row' : conn.Conn B E}
    (mark : row'.incarnation.probe_answered = row.incarnation.probe_answered)
    (send : row'.incarnation.send = row.incarnation.send) : resendAnswered row' = resendAnswered row :=
  resendAnswered_congr mark (congrArg (·.max) send) (congrArg (·.una) send)

/-- The effect lemma of `Conn::resend_answered`. -/
theorem resend_answered_eq (row : conn.Conn B E) :
    alive.Conn.resend_answered iR iM eR eM row = ok (resendAnswered row) := by
  unfold alive.Conn.resend_answered resendAnswered
  cases row.incarnation.probe_answered <;> simp only [bind_ok]

end TcpEffect
