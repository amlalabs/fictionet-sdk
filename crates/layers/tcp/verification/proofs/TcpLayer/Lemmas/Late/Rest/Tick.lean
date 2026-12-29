import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Output.WaitFrom
import TcpLayer.Lemmas.Late.ClosedRow
import TcpLayer.Lemmas.Late.Rest.Kept

/-! # A tick keeps the time text waits from

A tick that reaches a timer leaves the row owing a segment. It moves no persist timer of text that waits. The hold of
an ECN-Echo ends when the retransmission timer runs out, and the persist timer has then run out too. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {a b c row out : conn.Conn B E} {now : U64}

/-- A step of a row that owes a segment: the clock and the persist timer stay, and a hold ends no earlier than the
persist timer. -/
structure OwedStep (old row : conn.Conn B E) : Prop extends RestFrame old row where
  owes : old.owes = true → row.owes = true := by exact id
  now : row.now = old.now := by rfl
  persist : row.incarnation.timers.persist = old.incarnation.timers.persist := by rfl
  held : PersistHeld old → PersistHeld row ∨ row.incarnation.timers.persist.val ≤ row.now.val := by exact .inl

theorem OwedStep.trans (first : OwedStep a b) (second : OwedStep b c) : OwedStep a c where
  toRestFrame := first.toRestFrame.trans second.toRestFrame
  owes := second.owes ∘ first.owes
  now := second.now.trans first.now
  persist := second.persist.trans first.persist
  held still := (first.held still).elim second.held fun over => .inr (by rw [second.persist, second.now]; exact over)

theorem OwedStep.waits (step : OwedStep a b) (owes : a.owes = true) {since : Nat} (from_ : TextWaitsFrom a since) :
    TextWaitsFrom b since := by
  rcases from_ with due | still | ⟨first, retry, -⟩
  · exact .inl (by rw [step.persist, step.now]; exact due)
  · exact (step.held still).elim (.inr ∘ .inl) fun over => .inl (over.trans (le_max_left _ _))
  · exact .inr (.inr ⟨step.first.trans first, step.retry ▸ retry, .inl (.inl (step.owes owes))⟩)

/-- The row is closed, or it is back in LISTEN from SYN-RECEIVED. -/
def Ended (old row : conn.Conn B E) : Prop :=
  row.incarnation.state = .Closed ∨ (old.incarnation.state = .SynReceived ∧ row.incarnation.state = .Listen)

theorem Ended.not_opened (ended : Ended a b) : ¬ Opened b.incarnation.state := by
  unfold Opened
  rcases ended with is | ⟨-, is⟩ <;> simp [is]

/-- With nothing in flight before or after it, `row` is such a step from `old`, or it has ended. -/
def OwedOn (old row : conn.Conn B E) : Prop :=
  old.incarnation.send.una = old.incarnation.send.max ∨ row.incarnation.send.una = row.incarnation.send.max →
    Ended old row ∨ OwedStep old row

theorem OwedStep.on (step : OwedStep a b) : OwedOn a b := fun _ => .inr step

theorem OwedStep.then_on (first : OwedStep a b) (second : OwedOn b c) : OwedOn a c := fun still =>
  (second (first.send.symm ▸ still)).imp (.imp_right fun back => ⟨first.state ▸ back.1, back.2⟩) first.trans

private theorem arm_idle_step (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : OwedStep row out := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  exact {}

private theorem refresh_step (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : OwedStep row out := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact {}

private theorem keep_alive_due_step (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok (false, out)) :
    OwedStep row out := by
  cases (keep_alive_due_effect iR iM eR eM row now _).mp run <;> exact {}

private theorem owe_keep_alive_step (run : alive.Conn.owe_keep_alive iR iM eR eM row now = ok out) : OwedStep row out := by
  cases (owe_keep_alive_effect iR iM eR eM row now out).mp run <;> exact {}

private theorem rearm_step (run : IdleDueRearm iR iM eR eM row now (false, out)) : OwedStep row out := by
  cases run with
  | keepAlive _ keep arm => exact (keep_alive_due_step keep).trans (arm_idle_step arm)
  | noKeepAlive _ arm => exact arm_idle_step arm

private theorem idle_due_step (run : alive.Conn.idle_due iR iM eR eM row now = ok (false, out)) : OwedStep row out := by
  cases (idle_due_effect iR iM eR eM row now _).mp run with
  | quiet => exact {}
  | rearm _ _ _ _ arm => exact rearm_step arm
  | answered _ _ _ _ arm =>
    have since : OwedStep row row := {}
    exact since.trans (rearm_step arm)

private theorem backoff_step {syn : Bool} (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok out)
    (free : row.incarnation.ecn.timer_hold = false) : OwedStep row out := by
  have armed (t rto) : OwedStep row (backoffArmed row now syn t rto) :=
    { held := fun still => absurd (free.symm.trans still.1) (by decide) }
  cases (backoff_waiting_first_effect iR iM eR eM row now syn out).mp run with
  | idle_off => exact armed _ _
  | idle_quiet _ _ _ arm _ => exact (armed _ _).trans (arm_idle_step arm)
  | idle_keep_alive _ _ _ first _ owe second =>
    exact (((armed _ _).trans (arm_idle_step first)).trans (owe_keep_alive_step owe)).trans (arm_idle_step second)

private theorem timeout_on (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out)
    (free : row.incarnation.send.max = row.incarnation.send.una → row.incarnation.ecn.timer_hold = false) :
    OwedOn row out := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen clear _ _ opening _ listen =>
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM _ out).mp listen with
    | mk again =>
      rw [listen_again_eq] at again
      obtain rfl := Library.ok_inj again
      refine fun _ => .inl (.inr ⟨opening, ?_⟩)
      unfold TcpLayerPassiveBackToListen.abandon
      split <;> rfl
  | close _ _ _ _ _ _ _ _ close => exact fun _ => .inl (.inl (closed_row close))
  | waitingFirst clear _ _ waiting backoff =>
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    have counted : OwedStep row (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit
        (TcpLayerRetransmitTimeout.retransmitCancelled row))) := { retry_end := Nat.zero_le _ }
    exact (counted.trans (backoff_step backoff (free waiting))).on
  | retransmit clear _ _ outstanding _ _ _ refresh _ _ _ rearm =>
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    refine fun still => absurd ?_ outstanding
    cases rearm with
    | keep _ => exact still.elim Eq.symm Eq.symm
    | arm _ arm => exact still.elim Eq.symm fun idle => ((arm_idle_step arm).send ▸ idle).symm

private theorem retrans_on (run : TickRetransRun iR iM eR eM row now out) (time : now.val ≤ row.now.val) :
    OwedOn row out := by
  have over (due : seq.reached row.incarnation.timers.retransmit now = ok true) (still : PersistHeld row) :
      row.incarnation.timers.persist.val ≤ row.now.val := by
    rw [TcpLayerTier1.seq_reached_eq] at due
    exact still.2.trans ((of_decide_eq_true (p := _ ∧ _) (Library.ok_inj due)).1.trans time)
  have released (due) (retransmit until_ : U64) : OwedStep row (tickEcnReleased row retransmit until_) :=
    { held := fun still => .inr (over due still) }
  cases run with
  | not_due => exact OwedStep.on {}
  | timeout _ free timeout => exact timeout_on timeout fun idle => by simpa [idle] using free
  | ecn_hold_none due _ _ _ refresh | ecn_hold_deferred_wait due _ _ _ _ refresh =>
    exact ((released due _ _).trans (refresh_step refresh)).on
  | ecn_hold_deferred_due due _ _ _ _ _ refresh timeout =>
    have free := refresh
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (free.symm.trans shaped)
    exact ((released due _ _).trans (refresh_step refresh)).then_on (timeout_on timeout fun _ => rfl)

/-- The persist timer of text that waits with nothing in flight stays. The probes of a closed window may end the row. -/
private theorem tail_step (run : TickTailRun iR iM eR eM row now out) :
    (row.incarnation.send.una = row.incarnation.send.max ∧ Ended row out) ∨
      (RestFrame row out ∧ (TextRests row → OwedStep row out)) := by
  cases run with
  | not_due _ _ settle =>
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    exact .inr ⟨{}, fun _ => {}⟩
  | probing _ _ probes tail =>
    cases tail with
    | early => exact .inr ⟨{}, fun rests => absurd (probing_iff_waits.mp probes).1 rests.window⟩
    | ended _ timeout =>
      obtain ⟨-, -, count⟩ | ⟨goesOn, -⟩ := probe_timeout_cases probes timeout
      · refine .inl ⟨(probing_iff_waits.mp probes).2.1.symm, ?_⟩
        cases count with
        | listen _ _ opening _ listen => exact .inr ⟨opening, listening_row listen⟩
        | close _ _ _ _ _ _ _ close => exact .inl (closed_row close)
      · cases goesOn
    | owed _ timeout =>
      obtain ⟨ended, -⟩ | ⟨-, -, rfl⟩ := probe_timeout_cases probes timeout
      · cases ended
      have shut := (probing_iff_waits.mp probes).1
      exact .inr ⟨{ probe_owed := absurd shut }, fun rests => absurd shut rests.window⟩
  | @persist_due ackDue unsent settled _ _ _ read settle =>
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    refine .inr ⟨{}, fun rests => ?_⟩
    rw [conn.Conn.unsent_eq] at read
    have waits : waitsWith row unsent = true := (TcpLayerTopTimersWaits.waitsWith_iff
      ((congrArg UScalar.val (Library.ok_inj read)).symm.trans (unsent_val row))).mpr rests.waits
    have synchronized : tickSynState row.incarnation.state = false := by
      rcases rests.opened with is | is | is | is | is | is <;> rw [is] <;> rfl
    have stays : tickPersistTimer row true unsent = row.incarnation.timers.persist := by
      rw [tickPersistTimer, waits, synchronized, rests.una]; simp
    exact { persist := stays, held := fun still => .inl ⟨still.1, (congrArg UScalar.val stays).trans_le still.2⟩ }

/-- **With nothing in flight before or after it, a tick ends the row or keeps the time text waits from.** -/
theorem tick_rests (run : output.Conn.tick iR iM eR eM row now = ok out)
    (still : row.incarnation.send.una = row.incarnation.send.max ∨ out.incarnation.send.una = out.incarnation.send.max) :
    Ended row out ∨ (RestFrame row out ∧
      (TextRests out → ∀ since, TextWaitsFrom row since → TextWaitsFrom out since)) := by
  have clock : row.now.val ≤ (tickClock row now).val ∧ now.val ≤ (tickClock row now).val := by
    unfold tickClock
    split <;> scalar_tac
  cases tick_to_run iR iM eR eM run with
  | quiet => exact .inr ⟨{}, fun _ _ waits => waits.of_frame id clock.1⟩
  | time_wait_close _ _ close => exact .inl (.inl (closed_row close))
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    exact .inl (.inl (closed_row delete))
  | idle_closed _ _ _ idle => exact .inl (.inl ((closed_idle idle).elim fun _ => closed_row))
  | timers _ _ _ idle retrans tail =>
    have clocked : RestFrame row (tickOwedRow row now) := {}
    have first := idle_due_step idle
    have second := first.then_on (retrans_on retrans (clock.2.trans_eq (congrArg UScalar.val first.now).symm))
    obtain ⟨flat, ended⟩ | ⟨last, stays⟩ := tail_step tail
    · refine .inl (ended.imp_right fun back => ⟨?_, back.2⟩)
      rcases second (.inr flat) with (closed | ⟨-, listens⟩) | step
      · cases closed.symm.trans back.1
      · cases listens.symm.trans back.1
      · exact step.state.symm.trans back.1
    refine (second (last.send ▸ still)).imp (fun ended => ?_) fun step => ⟨clocked.trans (step.toRestFrame.trans last), ?_⟩
    · exact ended.imp last.state.trans fun back => ⟨back.1, last.state.trans back.2⟩
    · exact fun rests since waits => (step.trans (stays (last.rests rests))).waits rfl
        (waits.of_frame (fun _ => .inl rfl) clock.1)

theorem RestKept.of_tick {law : PoolProofs.Lawful eR eM} (run : output.Conn.tick iR iM eR eM row now = ok out) :
    RestKept law row out := fun rests =>
  (tick_rests run (.inr rests.una)).elim (fun ended => (ended.not_opened rests.opened).elim) fun ⟨frame, waits⟩ =>
    RestKept.of_frame frame waits rests

end TcpLayerLate
