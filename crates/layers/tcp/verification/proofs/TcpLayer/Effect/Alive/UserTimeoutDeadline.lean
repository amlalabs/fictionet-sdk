import FictionetLayerTcp
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Seq.FullLimit
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Alive.HalfOpenPassive
import TcpLayer.Effect.Alive.HalfOpenUserTimeoutDeadline
import TcpLayer.Effect.Alive.ResendAnswered
import TcpLayer.Effect.Alive.Undelivered
import TcpLayer.Effect.Alive.UndeliveredSince
import TcpLayer.Effect.Output.Probing

/-! # `Conn::user_timeout_deadline`, the one place proofs read it

When the user timeout expires, from the row's fields (`userTimeoutAt`):
never (`FAR`) with the user timeout off, in CLOSED, LISTEN or TIME-WAIT
(`inactive`), or while the peer answers what goes again into its closed window (MUST-37); with a
segment undelivered or a closed window probed, the timeout after `undeliveredSince`;
with keep-alives on, nothing undelivered, two keep-alives or more unanswered and no
probe of a closed window (`probing`: its probes take over from the keep-alives), the
later of the timeout after the later of the last arrival and timeout enablement, and a
full RTO after the last keep-alive;
else never. `user_timeout_deadline_eq` is the only proof that unfolds
`alive.Conn.user_timeout_deadline`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The states where no connection can time out: CLOSED, LISTEN and TIME-WAIT. -/
def inactive (st : conn.State) : Bool :=
  match st with
  | .Closed | .Listen | .TimeWait => true
  | _ => false

/-- When the row's user timeout expires. -/
def userTimeoutAt (row : conn.Conn B E) : U64 :=
  if row.settings.user_timeout_ms = seq.FAR then seq.FAR
  else if inactive row.incarnation.state then seq.FAR
  else if ((row.incarnation.send.window = 0#u64) && resendAnswered row) &&
      (row.incarnation.send.una > row.incarnation.send.iss) then seq.FAR
  else if undelivered row then
    if halfOpenPassive row then halfOpenUserTimeoutAt row
    else core.num.U64.saturating_add (undeliveredSince row) row.settings.user_timeout_ms
  else if ((row.settings.keep_alive_ms != seq.FAR) && (row.incarnation.probes_unanswered >= 2#u8)) &&
      !probing row then
    greater (core.num.U64.saturating_add row.incarnation.idle_timeout_from row.settings.user_timeout_ms)
      (core.num.U64.saturating_add row.incarnation.keep_alive_from (fullLimit (rtoMs row)))
  else seq.FAR

/-- The effect lemma of `Conn::user_timeout_deadline`. -/
theorem user_timeout_deadline_eq (row : conn.Conn B E) :
    alive.Conn.user_timeout_deadline iR iM eR eM row = ok (userTimeoutAt row) := by
  unfold alive.Conn.user_timeout_deadline userTimeoutAt
  by_cases off : row.settings.user_timeout_ms = seq.FAR
  · simp only [off, ↓reduceIte]
  · simp only [off, ↓reduceIte]
    cases row.incarnation.state <;>
      simp only [inactive, resend_answered_eq, bind_ok, ↓reduceIte, Bool.false_eq_true, lift,
        rto_ms_eq, full_limit_eq, max64_eq, undelivered_eq, undelivered_since_eq,
        half_open_passive_eq, half_open_user_timeout_deadline_eq, probing_eq, decide_not, Bool.decide_eq_true] <;>
      split_ifs <;> rfl

end TcpEffect
