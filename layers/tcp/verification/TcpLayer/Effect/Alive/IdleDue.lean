import Library
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Ring.Clear
import FictionetLayerTcp

/-! # `Conn::idle_due`, the one place proofs read it

`idle_due` runs when the row's wake time came at `now`. It looks at three
deadlines: the user timeout (`user_timeout_at`, or, at the end of time
where no deadline can be reached, whether data has been outstanding for
the whole user timeout), the idle timer, and the keep-alive timer.

- Neither the idle timer nor the user timeout is due: nothing changes.
- The user timeout ran out while a zero-window probe was answered on a
  synchronized row: the peer is alive, so the time data has been
  outstanding starts again from `now`, then the timers are rearmed as below.
- The user timeout ran out otherwise: the row reports `UserTimeout` (data
  was outstanding) or `Aborted`, records that it timed out, drops its queues
  but the octets received in order, and closes (`close_row`);
  `idle_due` answers `true`.
- Only the idle timer is due: if the keep-alive timer is reached,
  `keep_alive_due` runs; then `arm_idle` sets the idle deadlines again.

`idle_due_effect` states a run as `IdleDueRun`, one constructor per outcome;
the rearming tail the outcomes share is `IdleDueRearm`. It is the only proof
that unfolds `alive.Conn.idle_due`. `UserTimeoutAtFar` and `ProbeAnswered`
name the two conditions the body tests inline.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row passed to closing after its queues have been flushed: the octets
received in order stay. -/
def discardedRow (row : conn.Conn B E)
    (send : ring.Ring B) (early sacked : assemble.Runs E) : conn.Conn B E :=
  { row with send_buffer := send, early := early, sacked := sacked }

/-- The row passed to closing after a timeout has cleared its queues. -/
def timedOutRow (row : conn.Conn B E) (report : conn.CloseReport)
    (send : ring.Ring B) (early sacked : assemble.Runs E) : conn.Conn B E :=
  discardedRow
    { row with
      incarnation := { row.incarnation with ended := some .ConnectionTimedOut },
      reports := { row.reports with close := report, pending := true } }
    send early sacked

theorem flush_and_close_effect (row closed : conn.Conn B E) :
    alive.Conn.flush_and_close iR iM eR eM row = ok closed ↔
      ∃ send early sacked,
        ring.Ring.clear iR iM row.send_buffer = ok send ∧
        assemble.Runs.clear eR eM row.early = ok early ∧
        assemble.Runs.clear eR eM row.sacked = ok sacked ∧
        arrive.Conn.close_row iR iM eR eM (discardedRow row send early sacked) = ok closed := by
  unfold alive.Conn.flush_and_close
  constructor
  · intro run
    obtain ⟨send, hs, run⟩ := bind_ok_inv run
    obtain ⟨early, he, run⟩ := bind_ok_inv run
    obtain ⟨sacked, hk, run⟩ := bind_ok_inv run
    exact ⟨send, early, sacked, hs, he, hk, run⟩
  · rintro ⟨send, early, sacked, hs, he, hk, run⟩
    rw [hs, bind_ok, he, bind_ok, hk, bind_ok]
    exact run

/-- Flushing the three queues before close preserves their storage. -/
theorem flush_and_close_eq (row : conn.Conn B E) :
    alive.Conn.flush_and_close iR iM eR eM row =
      arrive.Conn.close_row iR iM eR eM (discardedRow row
        { row.send_buffer with start := 0#usize, len := 0#usize }
        { row.early with len := 0#usize, dropped := 0#u64 }
        { row.sacked with len := 0#usize, dropped := 0#u64 }) := by
  unfold alive.Conn.flush_and_close
  simp only [ring_clear_eq, runs_clear_eq, bind_ok]
  rfl

theorem delete_timed_out_effect (row : conn.Conn B E) (report : conn.CloseReport)
    (closed : conn.Conn B E) :
    alive.Conn.delete_timed_out iR iM eR eM row report = ok closed ↔
      ∃ send early sacked,
        ring.Ring.clear iR iM row.send_buffer = ok send ∧
        assemble.Runs.clear eR eM row.early = ok early ∧
        assemble.Runs.clear eR eM row.sacked = ok sacked ∧
        arrive.Conn.close_row iR iM eR eM (timedOutRow row report send early sacked) = ok closed := by
  unfold alive.Conn.delete_timed_out
  exact flush_and_close_effect iR iM eR eM _ closed

/-- A zero-window probe was answered on a synchronized row: the peer is alive. -/
def ProbeAnswered (row : conn.Conn B E) : Prop :=
  row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = .Yes ∧
    row.incarnation.send.iss.val < row.incarnation.send.una.val

/-- At the end of time (`now = FAR`) no deadline is reached, so the user timeout
runs out when data has been outstanding (`gap` since `outstanding_since`) for the
whole user timeout. -/
structure UserTimeoutAtFar (row : conn.Conn B E) (now gap : U64) : Prop where
  /-- `now` is the end of time. -/
  at_far : now = seq.FAR
  /-- The user timeout is on. -/
  timeout_on : row.settings.user_timeout_ms.val < seq.FAR.val
  /-- The row is a connection: not CLOSED, LISTEN or TIME-WAIT. -/
  active : inactive row.incarnation.state = false
  /-- No zero-window probe was answered. -/
  not_answered : ¬ ProbeAnswered row
  /-- Not a listener's half-open connection before its first resend. -/
  not_half_open_first : ¬ (halfOpenPassive row = true ∧ row.incarnation.retrans.retransmissions = 0#u8)
  /-- Data is outstanding. -/
  outstanding : row.incarnation.send.una.val < row.incarnation.send.max.val
  /-- It has been outstanding for the whole user timeout. -/
  waited : row.settings.user_timeout_ms.val ≤ gap.val

/-- What a run of `idle_due` reports when it closes the row. -/
def closeReport (row : conn.Conn B E) : conn.CloseReport :=
  if row.incarnation.send.max > row.incarnation.send.una then .UserTimeout else .Aborted

/-- The timers rearmed: `keep_alive_due` when the keep-alive timer is reached at
`now` (either closing the row if probe limit was reached, or running `arm_idle`). -/
inductive IdleDueRearm (row : conn.Conn B E) (now : U64) : Bool × conn.Conn B E → Prop
  /-- The keep-alive timer is reached and the connection stays open. -/
  | keepAlive {kept armed : conn.Conn B E}
      (keepAliveReached : seq.reached row.incarnation.keep_alive_at now = ok true)
      (keepAlive : alive.Conn.keep_alive_due iR iM eR eM row now = ok (false, kept))
      (arm : alive.Conn.arm_idle iR iM eR eM kept = ok armed) :
      IdleDueRearm row now (false, armed)
  /-- The keep-alive timer is reached and closes the connection. -/
  | keepAliveClosed {closed : conn.Conn B E}
      (keepAliveReached : seq.reached row.incarnation.keep_alive_at now = ok true)
      (keepAlive : alive.Conn.keep_alive_due iR iM eR eM row now = ok (true, closed)) :
      IdleDueRearm row now (true, closed)
  /-- The keep-alive timer is not reached. -/
  | noKeepAlive {armed : conn.Conn B E}
      (keepAliveReached : seq.reached row.incarnation.keep_alive_at now = ok false)
      (arm : alive.Conn.arm_idle iR iM eR eM row = ok armed) :
      IdleDueRearm row now (false, armed)

/-- What a run of `idle_due` on `row` at `now` answered: whether it closed the
row, and the row after. -/
inductive IdleDueRun (row : conn.Conn B E) (now : U64) : Bool × conn.Conn B E → Prop
  /-- Neither the idle timer nor the user timeout is due: nothing changes. -/
  | quiet {gap : U64}
      (gapCall : seq.sub0 now row.incarnation.outstanding_since = ok gap)
      (userTimeoutReached : seq.reached row.incarnation.user_timeout_at now = ok false)
      (idleReached : seq.reached row.incarnation.timers.idle now = ok false)
      (not_at_far : ¬ UserTimeoutAtFar row now gap) :
      IdleDueRun row now (false, row)
  /-- Only the idle timer is due: `keep_alive_due` runs and (unless closed) timers rearm. -/
  | rearm {gap : U64} {out : Bool × conn.Conn B E}
      (gapCall : seq.sub0 now row.incarnation.outstanding_since = ok gap)
      (userTimeoutReached : seq.reached row.incarnation.user_timeout_at now = ok false)
      (idleReached : seq.reached row.incarnation.timers.idle now = ok true)
      (not_at_far : ¬ UserTimeoutAtFar row now gap)
      (rearm : IdleDueRearm iR iM eR eM row now out) :
      IdleDueRun row now out
  /-- The user timeout is reached but a zero-window probe was answered: data counts
  as outstanding from `now`, and the timers are rearmed (or keep-alives close). -/
  | answered {gap : U64} {idle : Bool} {out : Bool × conn.Conn B E}
      (gapCall : seq.sub0 now row.incarnation.outstanding_since = ok gap)
      (userTimeoutReached : seq.reached row.incarnation.user_timeout_at now = ok true)
      (idleReached : seq.reached row.incarnation.timers.idle now = ok idle)
      (answered : ProbeAnswered row)
      (rearm : IdleDueRearm iR iM eR eM { row with incarnation.outstanding_since := now } now out) :
      IdleDueRun row now out
  /-- The user timeout ran out: the row reports why, drops its queues and closes. -/
  | close {gap : U64} {timedOut idle : Bool} {sendCleared : ring.Ring B}
      {earlyCleared sackedCleared : assemble.Runs E} {closed : conn.Conn B E}
      (gapCall : seq.sub0 now row.incarnation.outstanding_since = ok gap)
      (userTimeoutReached : seq.reached row.incarnation.user_timeout_at now = ok timedOut)
      (idleReached : seq.reached row.incarnation.timers.idle now = ok idle)
      (timed_out : timedOut = true ∨ UserTimeoutAtFar row now gap)
      (not_answered : ¬ ProbeAnswered row)
      (clearSend : ring.Ring.clear iR iM row.send_buffer = ok sendCleared)
      (clearEarly : assemble.Runs.clear eR eM row.early = ok earlyCleared)
      (clearSacked : assemble.Runs.clear eR eM row.sacked = ok sackedCleared)
      (close : arrive.Conn.close_row iR iM eR eM
        { row with
          incarnation := { row.incarnation with ended := some .ConnectionTimedOut },
          reports := { row.reports with close := closeReport row, pending := true },
          sacked := sackedCleared,
          send_buffer := sendCleared,
          early := earlyCleared } = ok closed) :
      IdleDueRun row now (true, closed)

/-! ## The flags the translation computes, and what they mean -/

/-- The zero-window probe test as the translation writes it. -/
private def probeAnsweredFlag (row : conn.Conn B E) : Bool :=
  ((row.incarnation.send.window = 0#u64) && answeredFlag row.incarnation.probe_answered) &&
    (row.incarnation.send.una > row.incarnation.send.iss)

/-- The end-of-time user-timeout test as the translation writes it. -/
private def atFarFlag (row : conn.Conn B E) (now gap : U64) : Bool :=
  ((((((now = seq.FAR) && (row.settings.user_timeout_ms < seq.FAR)) &&
    (¬ inactive row.incarnation.state)) && (¬ probeAnsweredFlag row)) &&
    (¬ (halfOpenPassive row && (row.incarnation.retrans.retransmissions = 0#u8)))) &&
    (row.incarnation.send.max > row.incarnation.send.una)) && (gap >= row.settings.user_timeout_ms)

private theorem probeAnsweredFlag_iff (row : conn.Conn B E) :
    probeAnsweredFlag row = true ↔ ProbeAnswered row := by
  unfold probeAnsweredFlag ProbeAnswered answeredFlag
  cases row.incarnation.probe_answered <;>
    simp [gt_iff_lt, UScalar.lt_equiv]

private theorem atFarFlag_iff (row : conn.Conn B E) (now gap : U64) :
    atFarFlag row now gap = true ↔ UserTimeoutAtFar row now gap := by
  have answered := probeAnsweredFlag_iff row
  unfold atFarFlag
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨at_far, timeout_on⟩, active⟩, not_answered⟩, not_first⟩, outstanding⟩, waited⟩ := h
    exact { at_far, timeout_on,
            active := by simpa using active,
            not_answered := fun a => not_answered (answered.mpr a),
            not_half_open_first := fun ⟨ho, z⟩ => not_first ⟨ho, z⟩,
            outstanding, waited }
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨h.at_far, h.timeout_on⟩, by simp [h.active]⟩,
      fun a => h.not_answered (answered.mp a)⟩,
      fun ⟨ho, z⟩ => h.not_half_open_first ⟨ho, z⟩⟩, h.outstanding⟩, h.waited⟩

/-- The rearming tail as the translation writes it. -/
private def rearmTail (row : conn.Conn B E) (now : U64) : Result (Bool × conn.Conn B E) := do
  let b4 ← seq.reached row.incarnation.keep_alive_at now
  if b4 then
    let res ← alive.Conn.keep_alive_due iR iM eR eM row now
    if res.1 then ok (true, res.2)
    else
      let self2 ← alive.Conn.arm_idle iR iM eR eM res.2
      ok (false, self2)
  else
    let self1 ← alive.Conn.arm_idle iR iM eR eM row
    ok (false, self1)

/-- The closing tail as the translation writes it. -/
private def closeTail (row : conn.Conn B E) : Result (Bool × conn.Conn B E) := do
  let cr ←
    if row.incarnation.send.max > row.incarnation.send.una then ok conn.CloseReport.UserTimeout
    else ok conn.CloseReport.Aborted
  let self1 ← alive.Conn.delete_timed_out iR iM eR eM row cr
  ok (true, self1)

/-- The row as the translation passes it on: its own state set again. -/
private def keptRow (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation := { row.incarnation with state := row.incarnation.state } }

/-- The row with data outstanding from `now`, as the translation passes it on. -/
private def restartedRow (row : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { row with
    incarnation := { row.incarnation with state := row.incarnation.state, outstanding_since := now } }

/-- The body with its two enum matches read as flags, branch for branch. -/
private def body (row : conn.Conn B E) (now : U64) : Result (Bool × conn.Conn B E) := do
  let i ← seq.sub0 now row.incarnation.outstanding_since
  let b2 ← seq.reached row.incarnation.user_timeout_at now
  let b3 ← seq.reached row.incarnation.timers.idle now
  if b3 then
    if b2 || atFarFlag row now i then
      if probeAnsweredFlag row then rearmTail iR iM eR eM (restartedRow row now) now
      else closeTail iR iM eR eM (keptRow row)
    else rearmTail iR iM eR eM (keptRow row) now
  else
    if b2 || atFarFlag row now i then
      if b2 || atFarFlag row now i then
        if probeAnsweredFlag row then rearmTail iR iM eR eM (restartedRow row now) now
        else closeTail iR iM eR eM (keptRow row)
      else rearmTail iR iM eR eM (keptRow row) now
    else ok (false, keptRow row)

private theorem idle_due_body (row : conn.Conn B E) (now : U64) :
    alive.Conn.idle_due iR iM eR eM row now = body iR iM eR eM row now := by
  unfold alive.Conn.idle_due body rearmTail closeTail atFarFlag probeAnsweredFlag keptRow restartedRow
  cases row.incarnation.probe_answered <;> cases hs : row.incarnation.state <;>
    simp only [bind_ok, half_open_passive_eq, halfOpenPassive, inSynReceived,
      TcpLayerReturnsToListen.returnsToListen, TcpLayerReturnsToListen.openedPassive,
      TcpLayerReturnsToListen.noFin, hs] <;> rfl

private theorem rearmTail_to_run {row : conn.Conn B E} {now : U64} {r : Bool × conn.Conn B E}
    (h : rearmTail iR iM eR eM row now = ok r) :
    IdleDueRearm iR iM eR eM row now r := by
  unfold rearmTail at h
  obtain ⟨b4, reached, h⟩ := bind_ok_inv h
  cases b4 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨self1, arm, h⟩ := bind_ok_inv h
    cases Result.ok_injective h
    exact .noKeepAlive reached arm
  · obtain ⟨⟨b5, self1⟩, keep, h⟩ := bind_ok_inv h
    cases b5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · obtain ⟨self2, arm, h⟩ := bind_ok_inv h
      cases Result.ok_injective h
      exact .keepAlive reached keep arm
    · cases Result.ok_injective h
      exact .keepAliveClosed reached keep

private theorem rearmTail_of_run {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (rearm : IdleDueRearm iR iM eR eM row now out) :
    rearmTail iR iM eR eM row now = ok out := by
  unfold rearmTail
  cases rearm with
  | keepAlive keepAliveReached keepAlive arm =>
    simp only [keepAliveReached, keepAlive, arm, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | keepAliveClosed keepAliveReached keepAlive =>
    simp only [keepAliveReached, keepAlive, bind_ok, ↓reduceIte]
  | noKeepAlive keepAliveReached arm =>
    simp only [keepAliveReached, arm, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem closeTail_to_run {row : conn.Conn B E} {r : Bool × conn.Conn B E}
    (h : closeTail iR iM eR eM row = ok r) :
    ∃ sendCleared earlyCleared sackedCleared closed,
      r = (true, closed) ∧
      ring.Ring.clear iR iM row.send_buffer = ok sendCleared ∧
      assemble.Runs.clear eR eM row.early = ok earlyCleared ∧
      assemble.Runs.clear eR eM row.sacked = ok sackedCleared ∧
      arrive.Conn.close_row iR iM eR eM
        { row with
          incarnation := { row.incarnation with ended := some .ConnectionTimedOut },
          reports := { row.reports with close := closeReport row, pending := true },
          sacked := sackedCleared,
          send_buffer := sendCleared,
          early := earlyCleared } = ok closed := by
  unfold closeTail at h
  obtain ⟨report, hr, h⟩ := bind_ok_inv h
  obtain ⟨closed, hd, out⟩ := bind_ok_inv h
  obtain ⟨send, early, sacked, hs, he, hk, close⟩ :=
    (delete_timed_out_effect iR iM eR eM row report closed).mp hd
  have result : (if row.incarnation.send.max > row.incarnation.send.una then ok conn.CloseReport.UserTimeout
      else ok conn.CloseReport.Aborted) = ok (closeReport row) := by
    unfold closeReport
    split <;> rfl
  have why := Result.ok_injective (hr.symm.trans result)
  subst why
  exact ⟨send, early, sacked, closed, (Result.ok_injective out).symm, hs, he, hk, close⟩

theorem idle_due_to_run {row : conn.Conn B E} {now : U64} {r : Bool × conn.Conn B E}
    (h : alive.Conn.idle_due iR iM eR eM row now = ok r) : IdleDueRun iR iM eR eM row now r := by
  rw [idle_due_body] at h
  unfold body at h
  obtain ⟨gap, gapCall, h⟩ := bind_ok_inv h
  obtain ⟨ut, userTimeoutReached, h⟩ := bind_ok_inv h
  obtain ⟨idle, idleReached, h⟩ := bind_ok_inv h
  have farIff := atFarFlag_iff row now gap
  have answeredIff := probeAnsweredFlag_iff row
  -- The three tails, whichever branch reached them.
  have answeredCase : ut = true ∨ UserTimeoutAtFar row now gap → probeAnsweredFlag row = true →
      rearmTail iR iM eR eM { row with incarnation.outstanding_since := now } now = ok r →
      IdleDueRun iR iM eR eM row now r := by
    intro due answered tail
    have answered := answeredIff.mp answered
    have reached : ut = true := due.resolve_right (fun far => far.not_answered answered)
    subst reached
    exact .answered gapCall userTimeoutReached idleReached answered (rearmTail_to_run iR iM eR eM tail)
  have closeCase : ut = true ∨ UserTimeoutAtFar row now gap → probeAnsweredFlag row = false →
      closeTail iR iM eR eM row = ok r → IdleDueRun iR iM eR eM row now r := by
    intro due notAnswered tail
    obtain ⟨s, e, k, closed, rfl, cs, ce, ck, close⟩ := closeTail_to_run iR iM eR eM tail
    exact .close gapCall userTimeoutReached idleReached due
      (fun a => by simp [answeredIff.mpr a] at notAnswered) cs ce ck close
  cases idle <;> cases ut <;>
    simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
  · -- neither due: quiet, or the user timeout ran out at the end of time
    cases hf : atFarFlag row now gap <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    · obtain rfl := (Result.ok_injective h).symm
      exact .quiet gapCall userTimeoutReached idleReached (fun far => by simp [farIff.mpr far] at hf)
    · cases hans : probeAnsweredFlag row <;> simp only [hans, Bool.false_eq_true, ↓reduceIte] at h
      · exact closeCase (.inr (farIff.mp hf)) hans h
      · exact answeredCase (.inr (farIff.mp hf)) hans h
  · cases hans : probeAnsweredFlag row <;> simp only [hans, Bool.false_eq_true, ↓reduceIte] at h
    · exact closeCase (.inl rfl) hans h
    · exact answeredCase (.inl rfl) hans h
  · -- only the idle timer: rearm, or the user timeout ran out at the end of time
    cases hf : atFarFlag row now gap <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    · exact .rearm gapCall userTimeoutReached idleReached
        (fun far => by simp [farIff.mpr far] at hf) (rearmTail_to_run iR iM eR eM h)
    · cases hans : probeAnsweredFlag row <;> simp only [hans, Bool.false_eq_true, ↓reduceIte] at h
      · exact closeCase (.inr (farIff.mp hf)) hans h
      · exact answeredCase (.inr (farIff.mp hf)) hans h
  · cases hans : probeAnsweredFlag row <;> simp only [hans, Bool.false_eq_true, ↓reduceIte] at h
    · exact closeCase (.inl rfl) hans h
    · exact answeredCase (.inl rfl) hans h

theorem idle_due_of_run {row : conn.Conn B E} {now : U64} {r : Bool × conn.Conn B E}
    (run : IdleDueRun iR iM eR eM row now r) : alive.Conn.idle_due iR iM eR eM row now = ok r := by
  rw [idle_due_body]
  unfold body
  cases run with
  | @quiet gap gapCall userTimeoutReached idleReached not_at_far =>
    have far : atFarFlag row now gap = false := by
      cases hf : atFarFlag row now gap
      · rfl
      · exact absurd ((atFarFlag_iff row now gap).mp hf) not_at_far
    simp only [gapCall, userTimeoutReached, idleReached, far, bind_ok, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  | @rearm gap armed gapCall userTimeoutReached idleReached not_at_far rearm =>
    have far : atFarFlag row now gap = false := by
      cases hf : atFarFlag row now gap
      · rfl
      · exact absurd ((atFarFlag_iff row now gap).mp hf) not_at_far
    simp only [gapCall, userTimeoutReached, idleReached, far, bind_ok, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    exact rearmTail_of_run iR iM eR eM rearm
  | answered gapCall userTimeoutReached idleReached answered rearm =>
    have flag : probeAnsweredFlag row = true := (probeAnsweredFlag_iff row).mpr answered
    simp only [gapCall, userTimeoutReached, idleReached, flag, bind_ok, Bool.true_or, ↓reduceIte]
    split <;> exact rearmTail_of_run iR iM eR eM rearm
  | @close gap timedOut idle sendCleared earlyCleared sackedCleared closed gapCall
      userTimeoutReached idleReached timed_out not_answered clearSend clearEarly clearSacked close =>
    have flag : probeAnsweredFlag row = false := by
      cases hf : probeAnsweredFlag row
      · rfl
      · exact absurd ((probeAnsweredFlag_iff row).mp hf) not_answered
    have due : ∀ ut : Bool, ut = true ∨ UserTimeoutAtFar row now gap →
        (ut || atFarFlag row now gap) = true := by
      intro ut d
      rw [Bool.or_eq_true, atFarFlag_iff]
      exact d
    have tail : closeTail iR iM eR eM row = ok (true, closed) := by
      have deletion := (delete_timed_out_effect iR iM eR eM row (closeReport row) closed).mpr
        ⟨_, _, _, clearSend, clearEarly, clearSacked, close⟩
      unfold closeTail
      by_cases above : row.incarnation.send.max > row.incarnation.send.una <;>
        simp only [closeReport, above, ↓reduceIte] at deletion <;>
        simp [above, deletion]
    simp only [gapCall, userTimeoutReached, idleReached, bind_ok, due _ timed_out, flag,
      Bool.false_eq_true, ↓reduceIte]
    split <;> exact tail

/-- The effect lemma of `Conn::idle_due`. -/
theorem idle_due_effect (row : conn.Conn B E) (now : U64) (r : Bool × conn.Conn B E) :
    alive.Conn.idle_due iR iM eR eM row now = ok r ↔ IdleDueRun iR iM eR eM row now r :=
  ⟨idle_due_to_run iR iM eR eM, idle_due_of_run iR iM eR eM⟩

/-- `idle_due` with neither the idle timer nor the user timeout due leaves the row as it was. -/
theorem idle_due_quiet_eq (row : conn.Conn B E) (now gap : U64)
    (gapCall : seq.sub0 now row.incarnation.outstanding_since = ok gap)
    (userTimeoutReached : seq.reached row.incarnation.user_timeout_at now = ok false)
    (idleReached : seq.reached row.incarnation.timers.idle now = ok false)
    (not_at_far : ¬ UserTimeoutAtFar row now gap) :
    alive.Conn.idle_due iR iM eR eM row now = ok (false, row) :=
  idle_due_of_run iR iM eR eM (.quiet gapCall userTimeoutReached idleReached not_at_far)

end TcpEffect
