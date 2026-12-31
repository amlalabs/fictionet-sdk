import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape

/-! # When a tick leaves a reset owed

Only a keep-alive that gives up does. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto

set_option autoImplicit false

namespace TcpLayerTopTimersTickReset

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row row1 : conn.Conn B E} {now : U64}

private theorem armed_reset (row : conn.Conn B E) : (halfOpenArmed row).reset = row.reset := by
  unfold halfOpenArmed TcpEffect.armed
  repeat' split
  all_goals rfl

private theorem ite_reset {P : Prop} {inst : Decidable P} {a b : conn.Conn B E} {r : conn.Reset} (left : a.reset = r)
    (right : b.reset = r) : (@ite _ P inst a b).reset = r := by
  split <;> assumption

/-- What the retransmission timeout asks of a row. -/
private structure Sound (row : conn.Conn B E) : Prop where
  una : row.send.una.val ≤ row.send.max.val
  flight : row.send.max.val - row.send.una.val ≤ 1073741826
  mss : row.congestion.mss.val ≤ 65535
  cfg : row.rtt_config =
    { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }
  valid : (RttProofs.config row.rtt_config).Valid
  bounded : (RttProofs.tcp row.rtt).Bounded
  floor : 1000 ≤ row.rtt.rto.val
  cap : row.rtt.rto.val ≤ 60000

/-- A retransmission timeout leaves the reset as it was. -/
private theorem timeout_reset (sound : Sound row) (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok row1) :
    row1.reset = row.reset := by
  obtain ⟨_, run', hit, back⟩ := retransmit_timeout_spec bR bM eR eM row now sound.una sound.flight sound.mss sound.cfg
    sound.valid sound.bounded sound.floor sound.cap
  obtain rfl := Library.ok_inj (run.symm.trans run')
  by_cases r2 : TcpLayerTopTimersTickRtoShape.RtoR2Hit row now
  · by_cases listens : row.incarnation.state = .SynReceived ∧ TcpLayerReturnsToListen.returnsToListen row = true
    · obtain ⟨_, _, _, shape, is, _⟩ := passive_back_to_listen_spec bR bM eR eM _
      rw [Library.ok_inj (((hit r2).1 listens).symm.trans shape), is]
      exact ite_reset rfl rfl
    · obtain ⟨_, _, is⟩ := (hit r2).2 listens
      rw [is]
      exact ite_reset rfl rfl
  · rcases back r2 with ⟨_, waits⟩ | ⟨_, sent⟩
    · obtain ⟨_, _, _, _, _, _, _, _, ⟨_, is⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, is⟩⟩ := waits <;>
      · rw [is]
        exact ite_reset rfl rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _⟩ := sent
      rw [is, armed_reset]
      exact ite_reset rfl rfl

/-- The retransmission timer of a tick leaves the reset as it was. -/
private theorem retransmission_reset (sound : Sound row)
    (step : if row.incarnation.timers.retransmit.val ≤ now.val ∧ row.incarnation.timers.retransmit.val < seq.FAR.val then
        if (decide (row.send.max = row.send.una) && row.incarnation.ecn.timer_hold) = true then
          tickEcnRelease bR bM eR eM row now = ok row1
        else output.Conn.retransmit_timeout bR bM eR eM row now = ok row1
      else row1 = row) : row1.reset = row.reset := by
  split at step
  · split at step
    · cases marker : row.retrans.first_handoff with
      | None =>
        rw [tickEcnRelease_no_handoff _ _ _ _ _ _ marker] at step
        obtain ⟨_, fresh, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
        rw [← Library.ok_inj (fresh.symm.trans step)]
      | Deferred =>
        obtain ⟨_, _, _, release⟩ := tickEcnRelease_deferred bR bM eR eM row now marker
        rw [release] at step
        split at step
        · refine (timeout_reset ?_ step).trans rfl
          exact ⟨sound.una, sound.flight, sound.mss, sound.cfg, sound.valid, sound.bounded, sound.floor, sound.cap⟩
        · rw [← Library.ok_inj step]
    · exact timeout_reset sound step
  · rw [step]

/-- The probe of a closed window leaves the reset as it was, and so does the timeout that reaches R2. -/
private theorem probe_reset (tail : TcpEffect.ProbingTail bR bM eR eM row now row1)
    (probing : TcpEffect.probing row = true) : row1.reset = row.reset := by
  cases tail with
  | early => rfl
  | owed _ timeout =>
    obtain ⟨ended, _⟩ | ⟨_, _, rfl⟩ := TcpEffect.probe_timeout_cases probing timeout
    · cases ended
    · rfl
  | ended _ timeout =>
    obtain ⟨_, _, counted⟩ | ⟨goesOn, _⟩ := TcpEffect.probe_timeout_cases probing timeout
    swap
    · cases goesOn
    cases counted with
    | listen _ _ _ _ listen =>
      obtain ⟨again⟩ := (TcpLayerPassiveBackToListen.passive_back_to_listen_effect _ _ _ _ _ _).mp listen
      rw [TcpEffect.listen_again_eq] at again
      rw [← Library.ok_inj again]
      unfold TcpLayerPassiveBackToListen.abandon
      repeat' split
      all_goals rfl
    | close _ _ _ _ _ _ _ close =>
      rw [TcpEffect.close_row_eq] at close
      rw [← Library.ok_inj close]
      rfl

/-- The deadlines of the idle timers are those of the row. -/
private def Exact (row : conn.Conn B E) : Prop :=
  row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧ row.user_timeout_at.val = userTimeoutDeadline row)

/-- The idle timers leave the reset as it was, unless the keep-alive gives up: then the closed row owes one. -/
private theorem idle_reset {closed : Bool} (una : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (exact_ : Exact row) (run : alive.Conn.idle_due bR bM eR eM row now = ok (closed, row1)) :
    KeepAliveAbortDue row now ∧ closed = true ∧ (TcpEffect.KeepAliveEligible row.state ∧
        TcpEffect.resetEnds row1.reset = some row.ends) ∧ row1.owes = true ∨
      ¬ KeepAliveAbortDue row now ∧ row1.reset = row.reset ∧
        (closed = false → TcpLayerTopTimersTickCalmIdle.IdleKept row row1 now) := by
  obtain ⟨_, _, run', closes, kept⟩ := TcpLayerTopTimersTickRow.idle_due_spec bR bM eR eM row now una exact_
  cases Library.ok_inj (run.symm.trans run')
  cases closed with
  | true =>
    obtain ⟨⟨user, same, _⟩ | ⟨silent, _, _, eligible, _, _, _, _, _, _, _, _, _, _, _, _, reset⟩, _, _, shape⟩ := closes rfl
    · refine .inr ⟨fun silent => ?_, same, nofun⟩
      have never : row.settings.user_timeout_ms = seq.FAR := silent.2.2.1
      rcases user with ⟨_, _, _, _, set, _⟩ | ⟨_, set, _⟩
      · exact set never
      · rw [never] at set
        exact Nat.lt_irrefl _ set
    · refine .inl ⟨silent, rfl, ⟨eligible, by rw [reset]; rfl⟩, ?_⟩
      rw [shape]
      change (match row1.reset with | .None => false | .Owed .. => true) = true
      rw [reset]
  | false =>
    obtain ⟨⟨_, _, quiet⟩, rearmed⟩ := kept rfl
    have same := rearmed.imp_left And.right
    exact .inr ⟨quiet, (TcpLayerTopTimersTickCalmIdle.idleKept_fields same).reset, fun _ => same⟩

/-- The keep-alive of the row gives up at a tick. -/
structure GivesUp (row : conn.Conn B E) (now : U64) : Prop where
  wake : TcpEffect.tickWakeDue row now = true
  time_wait : ¬ TcpLayerTopTimersTickReturnRun.TwDue row now
  orphan : TcpEffect.isFinWait2Due row now ≠ true
  silent : KeepAliveAbortDue row now

/-- **A tick leaves the reset of the row as it was**, unless the keep-alive gives up: then the row owes one for its pair. -/
theorem tick_reset (prem : TcpLayerTopCloseArriveClosingTick.TickPremises row)
    (run : output.Conn.tick bR bM eR eM row now = ok row1) :
    GivesUp row now ∧ (TcpEffect.KeepAliveEligible row.state ∧ TcpEffect.resetEnds row1.reset = some row.ends) ∧
        row1.owes = true ∨ ¬ GivesUp row now ∧ row1.reset = row.reset := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  obtain ⟨_, run', quiet, waits, lets_go, timers⟩ := output_tick_spec bR bM eR eM row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  obtain rfl := Library.ok_inj (run.symm.trans run')
  by_cases tw : TcpLayerTopTimersTickReturnRun.TwDue row now
  · obtain ⟨_, shape, is, _⟩ := TcpLayerTopDataArriveText.arrive_close_row_spec bR bM eR eM _
    refine .inr ⟨fun up => up.time_wait tw, ?_⟩
    rw [Library.ok_inj ((waits tw).symm.trans shape), is]
  by_cases wake : TcpEffect.tickWakeDue row now = true
  swap
  · exact .inr ⟨fun up => wake up.wake, by rw [quiet ⟨wake, tw⟩]⟩
  by_cases orphan : TcpEffect.isFinWait2Due row now = true
  · refine .inr ⟨fun up => up.orphan orphan, ?_⟩
    obtain ⟨_, _, _, _, _, _, close⟩ := (TcpEffect.flush_and_close_effect ..).mp (lets_go ⟨wake, tw, orphan⟩)
    obtain ⟨_, shape, is, _⟩ := TcpLayerTopDataArriveText.arrive_close_row_spec bR bM eR eM _
    rw [Library.ok_inj (close.symm.trans shape), is]; rfl
  obtain ⟨closed, rowI, idle, closes, goes⟩ := timers ⟨wake, tw, orphan⟩
  rcases idle_reset (row := { row with now := _, owes := true }) p1 p10 idle with
    ⟨silent, rfl, reset⟩ | ⟨quiet, reset, kept⟩
  · exact .inl ⟨⟨wake, tw, orphan, silent⟩, closes rfl ▸ reset⟩
  refine .inr ⟨fun up => quiet up.silent, ?_⟩
  cases closed with
  | true => rw [closes rfl, reset]
  | false =>
    obtain ⟨row2, step, _, _, _, _, _, _, _, plain, probes⟩ := goes rfl
    have same := TcpLayerTopTimersTickCalmIdle.idleKept_fields (kept rfl)
    refine Eq.trans (b := row2.reset) ?_ ((retransmission_reset ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ step).trans reset)
    · refine (Classical.em _).elim (fun quiet => congrArg (·.reset) (plain quiet)) fun asks => ?_
      obtain ⟨due, probing⟩ := Classical.not_imp.mp asks
      have probing := Bool.eq_true_of_not_eq_false probing
      exact (probe_reset (probes due probing) probing).trans rfl
    exacts [same.send ▸ p2, same.send ▸ p3, same.congestion ▸ p4, same.rtt_config ▸ p5, same.rtt_config ▸ p6,
      same.rtt ▸ p7, same.rtt ▸ p8, same.rtt ▸ p9]

end TcpLayerTopTimersTickReset
