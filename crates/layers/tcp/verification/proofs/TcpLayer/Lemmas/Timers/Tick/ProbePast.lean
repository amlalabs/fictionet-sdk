import TcpLayer.Effect.Output.Tick
import TcpLayer.Inv.TopInv.RowDefs.ProbePast
import TcpLayer.Lemmas.Late.ClosedRow

/-! # A tick leaves the persist timer of a row that probes after its clock

The timer has not run out, or the tick sets it to the time of the first probe, or one RTO from now with a probe owed
(`TcpEffect.ProbingTail`). A row that does not probe, or that the tick ends, has no such timer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {now : U64}

private theorem past_of_ended (ended : out.incarnation.state = .Closed ∨ out.incarnation.state = .Listen) :
    ProbePast now out := fun four => by
  change HasFourTuple out.incarnation.state at four
  rcases ended with state | state <;> rw [state] at four <;> exact four.elim

private theorem TickTailRun.probePast (run : TickTailRun iR iM eR eM row now out) (before : now.val < seq.FAR.val)
    (rto : HasFourTuple out.state → 0 < out.rtt.rto.val) : ProbePast now out := by
  cases run with
  | not_due _ still settle =>
    rw [TcpLayerTier1.seq_reached_eq] at still
    have := of_decide_eq_false (Library.ok_inj still)
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    exact .of_later (by change now.val < row.incarnation.timers.persist.val; omega)
  | persist_due _ _ quiet => exact fun _ _ on => Bool.noConfusion (quiet.symm.trans on)
  | probing _ _ probes tail =>
    cases tail with
    | early _ early =>
      have := probeTimed_later probes early
      exact .of_later (by change now.val < (probeAt _).val; omega)
    | ended _ timeout =>
      obtain ⟨-, -, ended⟩ | ⟨goesOn, -⟩ := probe_timeout_cases probes timeout
      · exact past_of_ended (state_of_ended ended)
      · cases goesOn
    | owed _ timeout =>
      obtain ⟨ended, -⟩ | ⟨-, -, rfl⟩ := probe_timeout_cases probes timeout
      · cases ended
      · exact fun four _ _ => .inl (Nat.lt_of_not_le fun over =>
          probeAgainAt_later (timedOut _) now (rto four) ⟨over, over.trans_lt before⟩)

theorem tick_probePast (run : output.Conn.tick iR iM eR eM row now = ok out) (before : now.val < seq.FAR.val)
    (wake : row.timers.wake.val ≤ row.timers.persist.val) (rto : HasFourTuple out.state → 0 < out.rtt.rto.val) :
    ProbePast now out := by
  cases tick_to_run iR iM eR eM run with
  | quiet _ asleep =>
    have still := mt tickWakeDue_iff.mpr (Bool.eq_false_iff.mp asleep)
    exact .of_later (lt_of_lt_of_le (by change now.val < row.incarnation.timers.wake.val; omega) wake)
  | time_wait_close _ _ close => exact past_of_ended (.inl (TcpLayerLate.closed_row close))
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    exact past_of_ended (.inl (TcpLayerLate.closed_row delete))
  | idle_closed _ _ _ idle => exact past_of_ended (.inl ((TcpLayerLate.closed_idle idle).elim fun _ => TcpLayerLate.closed_row))
  | timers _ _ _ _ _ tail => exact tail.probePast before rto

end TcpEffect
