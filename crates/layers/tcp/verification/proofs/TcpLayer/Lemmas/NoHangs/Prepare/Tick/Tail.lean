import TcpLayer.Lemmas.NoHangs.AskBit
import TcpLayer.Lemmas.NoHangs.Prepare.Core
import TcpLayer.Lemmas.NoHangs.Prepare.SeatReady
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Conn.TimersSettle

/-! # The tail of `tick` does not raise a row's weight

`tick_tail_weight`: the delayed-ACK, persist and settle tail of `tick` at `now` does not raise the weight of the row
at `now`. The ACK counts alike while it waits and once it is owed, and the due probe as much as the owed one. A probe
timeout that reached R2 closes the row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {B E : Type}

/-- A step that keeps the sending core and the idle timer, and raises neither the ACK timer, the ACK, nor what asks
the peer, does not raise the weight. -/
theorem weight_le_asks {e : Nat} {row row' : conn.Conn B E} (core : CoreSame row row')
    (answers : probeAnsBit row' = probeAnsBit row) (reset : resetBit row' = resetBit row)
    (idle : row'.incarnation.timers.idle = row.incarnation.timers.idle)
    (timer : reachedAt row'.incarnation.timers.ack e ≤ reachedAt row.incarnation.timers.ack e)
    (ack : ackBit row' ≤ ackBit row) (ask : askBit e row' ≤ askBit e row) :
    rowWeight e row' ≤ rowWeight e row :=
  weight_le_core core answers.le reset.le (by rw [idle]; omega) fun _ => ⟨by rw [idle], by omega⟩

/-- The delayed ACK that becomes due is owed. -/
theorem tickAcked_weight {row : conn.Conn B E} {now : U64} {ackDue : Bool}
    (due : seq.reached row.incarnation.timers.ack now = ok ackDue) :
    rowWeight now.val (TcpEffect.tickAcked row ackDue) ≤ rowWeight now.val row := by
  cases ackDue with
  | false => exact le_rfl
  | true =>
    have waits : row.incarnation.timers.ack ≠ seq.FAR := fun far => by
      have reached := (TcpLayerTier1.reached_iff _ _ true due).1 rfl
      rw [far] at reached
      exact lt_irrefl _ reached.2
    refine weight_le_asks ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
      ((reachedAt_far _).trans_le (Nat.zero_le _)) ?_ le_rfl
    exact (ackBit_le _).trans (by rw [ackBit, ite_eq_left (Or.inr waits)])

/-- The probes' timeout does not raise the weight. -/
theorem probing_tail_weight {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {now : U64} {row out : conn.Conn B E} (ready : SeatReady row) (probes : TcpEffect.probing row = true)
    (tail : TcpEffect.ProbingTail iR iM eR eM row now out) :
    rowWeight now.val out ≤ rowWeight now.val row ∧ SeatReady out := by
  cases tail with
  | early unprobed _ =>
    exact ⟨weight_le_asks ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl le_rfl le_rfl
      (askBit_persist_le fun _ probed => absurd unprobed probed), ready.of_same rfl rfl rfl (.inr rfl)⟩
  | ended _ timeout =>
    rcases TcpEffect.probe_timeout_cases probes timeout with ⟨-, -, counted⟩ | ⟨goesOn, -⟩
    · cases counted with
      | listen _ _ syn =>
        have past := (TcpEffect.probing_iff.mp probes).2.2.1
        exact absurd (ready.received syn) fun same => by rw [same] at past; exact lt_irrefl _ past
      | close _ _ _ _ _ _ _ closeRow =>
        obtain ⟨answers, -, reset, -, closed, stopped⟩ := close_row_ticking_zero iR iM eR eM now _ out closeRow
        have before : probeAnsBit out ≤ probeAnsBit row := answers
        have same : resetBit out = resetBit row := reset
        have floor := rowWeight_ge now.val row
        exact ⟨by rw [rowWeight_closed now.val closed stopped]; omega,
          .of_state ⟨by rw [closed]; exact conn.State.noConfusion, by rw [closed]; exact conn.State.noConfusion⟩⟩
    · cases goesOn
  | owed due timeout =>
    rcases TcpEffect.probe_timeout_cases probes timeout with ⟨ended, -⟩ | ⟨-, -, rfl⟩
    · cases ended
    · refine ⟨weight_le_asks ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
        ((reachedAt_far _).trans_le (Nat.zero_le _)) ?_ ((askBit_le _ _).trans (askBit_of_due due).ge),
        ready.of_same rfl rfl rfl (.inr rfl)⟩
      simp only [ackBit, TcpEffect.settledRow, TcpEffect.probeOwed, TcpEffect.timedOut, Bool.or_eq_true, bne_iff_ne,
        ne_eq, not_true_eq_false, false_or, or_comm, le_refl]

/-- A persist timer that runs out no sooner while a probe waits for it does not raise the weight. -/
private theorem persist_weight {e : Nat} {row : conn.Conn B E} {persist wake : U64}
    (sooner : TcpEffect.probing row = true → row.incarnation.retrans.probe_ms ≠ 0#u64 →
      reachedAt persist e ≤ reachedAt row.incarnation.timers.persist e) :
    rowWeight e { row with incarnation.timers := { row.incarnation.timers with persist, wake } } ≤ rowWeight e row :=
  weight_le_asks ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl le_rfl le_rfl (askBit_persist_le sooner)

/-- **The tail of `tick` does not raise the weight**, and leaves its row `SeatReady`. -/
theorem tick_tail_weight {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {now : U64} {row out : conn.Conn B E} (ready : SeatReady row)
    (h : TcpEffect.TickTailRun iR iM eR eM row now out) :
    rowWeight now.val out ≤ rowWeight now.val row ∧ SeatReady out := by
  have acked (due) : SeatReady (TcpEffect.tickAcked row due) := ready.of_same rfl rfl rfl (.inr rfl)
  cases h with
  | not_due ackRun _ settleRun =>
    rw [TcpEffect.settle_eq] at settleRun
    obtain rfl := ok_inj settleRun
    exact ⟨(persist_weight (row := TcpEffect.tickAcked row _) fun _ _ => le_rfl).trans (tickAcked_weight ackRun),
      ready.of_same rfl rfl rfl (.inr rfl)⟩
  | persist_due ackRun _ quiet _ settleRun =>
    rw [TcpEffect.settle_eq] at settleRun
    obtain rfl := ok_inj settleRun
    exact ⟨(persist_weight (row := TcpEffect.tickAcked row _) fun probes _ => (Bool.false_ne_true (quiet.symm.trans probes)).elim).trans
      (tickAcked_weight ackRun), ready.of_same rfl rfl rfl (.inr rfl)⟩
  | probing ackRun _ probes tail =>
    exact (probing_tail_weight (acked _) probes tail).imp_left
      (·.trans (tickAcked_weight ackRun))

end TcpLayerNoHangs
