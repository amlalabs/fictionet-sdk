import FictionetLayerTcp
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.FullLimit
import TcpLayer.Effect.Seq.Max64

/-! # `Conn::arm_idle`, the one place proofs read it

`arm_idle` works the row's idle timer out from its fields. The keep-alive
deadline (`keepAliveDue`) is `FAR` with keep-alives off, outside
ESTABLISHED, CLOSE-WAIT and FIN-WAIT-2 (`eligibleFlag`, the test of
`KeepAliveEligible`), with anything outstanding or with a closed window to
probe (`readyFlag`); else the interval after
`keep_alive_from`, never sooner than an RTO after it while keep-alives are
unanswered, nor sooner than an RTO after the last keep-alive sent. A
keep-alive already owed leaves no deadline (`keepAliveAt`). Each wait is a
`fullLimit`. The user timeout deadline is `userTimeoutAt`; the idle timer is
the earlier of the two (`idleAt`) and the wake time is settled again. Nothing
else changes (`armed`).

`arm_idle_eq` is the only proof that unfolds `alive.Conn.arm_idle`. Proofs
rewrite with it and read the fields of `armed`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The keep-alive deadline before the owed check. -/
def keepAliveDue (row : conn.Conn B E) : U64 :=
  if (row.settings.keep_alive_ms = seq.FAR) || (¬ readyFlag row) then seq.FAR
  else
    let byIdle := core.num.U64.saturating_add row.incarnation.keep_alive_from (fullLimit row.settings.keep_alive_ms)
    let byProbe :=
      if row.incarnation.probes_unanswered > 0#u8 then
        let byHeard := core.num.U64.saturating_add row.incarnation.last_heard (fullLimit row.settings.keep_alive_ms)
        let interval := fullLimit (greater row.settings.keep_alive_intvl_ms (rtoMs row))
        greater byHeard (core.num.U64.saturating_add row.incarnation.keep_alive_from interval)
      else byIdle
    if row.incarnation.last_keep_alive = seq.FAR then byProbe
    else greater byProbe (core.num.U64.saturating_add row.incarnation.last_keep_alive (fullLimit (rtoMs row)))

/-- The keep-alive deadline: none while a keep-alive is owed. -/
def keepAliveAt (row : conn.Conn B E) : U64 :=
  match row.incarnation.keep_alive_owed with
  | .No => keepAliveDue row
  | .Owed => seq.FAR

/-- A state that sends no keep-alive has no keep-alive deadline. -/
theorem keepAliveAt_ineligible {row : conn.Conn B E} (ineligible : eligibleFlag row.incarnation.state = false) :
    keepAliveAt row = seq.FAR := by
  unfold keepAliveAt keepAliveDue readyFlag
  cases row.incarnation.keep_alive_owed <;> simp [ineligible]

/-- The idle timer: the earlier of the keep-alive and user timeout deadlines. -/
def idleAt (row : conn.Conn B E) : U64 := lesser (keepAliveAt row) (userTimeoutAt row)

/-- The row with its idle timer armed. -/
abbrev armed (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation :=
      { row.incarnation with
        timers := { row.incarnation.timers with
          idle := idleAt row, wake := wakeOf { row.incarnation.timers with idle := idleAt row } },
        keep_alive_at := keepAliveAt row,
        user_timeout_at := userTimeoutAt row } }

/-- The effect lemma of `Conn::arm_idle`. -/
theorem arm_idle_eq (row : conn.Conn B E) : alive.Conn.arm_idle iR iM eR eM row = ok (armed row) := by
  unfold alive.Conn.arm_idle armed idleAt keepAliveAt keepAliveDue
  rw [keep_alive_eligible_eq, bind_ok]
  simp only [lift, bind_ok, rto_ms_eq, full_limit_eq, max64_eq]
  split_ifs <;>
    simp only [bind_ok, uncurry_apply_pair, user_timeout_deadline_eq, min64_eq, settle_eq] <;>
    cases row.incarnation.keep_alive_owed <;>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

end TcpEffect
