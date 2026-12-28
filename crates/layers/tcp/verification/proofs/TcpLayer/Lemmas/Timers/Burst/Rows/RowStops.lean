import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking

/-! # What a step of a tick takes from the burst measure

`tickingCount_lt`: a step that keeps the state counts less when one of what it counts falls and none rises.
`Stopped`: a row a timeout ended has no timer left, so it counts less than a row whose timer had come. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstRows

variable {B E : Type} {now : U64} {row after : conn.Conn B E}

/-- A row neither marked deferred before nor after counts less when it keeps its state, no part of the count rises
and one falls. -/
theorem tickingCount_lt
    (clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0)
    (clear' : after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0)
    (state : after.incarnation.state = row.incarnation.state)
    (far : after.incarnation.tw_at_far = row.incarnation.tw_at_far)
    (time_wait : after.incarnation.timers.time_wait = row.incarnation.timers.time_wait)
    (idle : timerReached after.incarnation.timers.idle now ≤ timerReached row.incarnation.timers.idle now)
    (ack : timerReached after.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now)
    (probes : probeWork now after ≤ probeWork now row)
    (retransmit : (timerReached after.incarnation.timers.retransmit now = 0 ∧
        timerReached row.incarnation.timers.retransmit now = 1) ∨
      after.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
        after.incarnation.send = row.incarnation.send ∧
        (timerReached after.incarnation.timers.idle now < timerReached row.incarnation.timers.idle now ∨
          timerReached after.incarnation.timers.ack now < timerReached row.incarnation.timers.ack now ∨
          probeWork now after < probeWork now row)) :
    tickingCount now after < tickingCount now row := by
  obtain ⟨rest, before, counted⟩ := tickingCount_parts now clear clear' state far time_wait
  rw [before, counted]
  rcases retransmit with ⟨gone, due⟩ | ⟨same, sent, less⟩
  · have live : 0 + liveCount 0 1 after + 1 ≤ 0 + 1 + liveCount 1 1 row :=
      liveCount_timeout state (le_refl _) (Nat.zero_le _)
    rw [gone, due]
    omega
  · rw [same, liveCount_congr _ _ state (by rw [sent]) (by rw [sent])]
    omega

/-- A step that ticks less, and answers no new probe, is no step up in the burst order. -/
theorem rowBurstLe_of_ticking_lt (answers : probeAnsBit after ≤ probeAnsBit row)
    (less : tickingCount now after < tickingCount now row) : rowBurstLe now row after :=
  (Nat.lt_or_eq_of_le answers).imp id fun same => ⟨same, .inl less⟩

/-- What a timeout that ends `row` leaves: a row closed or listening again, with no timer. -/
structure Stopped (row after : conn.Conn B E) : Prop where
  answers : probeAnsBit after ≤ probeAnsBit row
  timers : after.incarnation.timers = conn.Timers.NONE
  clear : after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0
  state : after.incarnation.state = .Closed ∨
    after.incarnation.state = .Listen ∧ row.incarnation.state = .SynReceived

theorem Stopped.of_close {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (close : arrive.Conn.close_row iR iM eR eM row = ok after) : Stopped row after := by
  obtain ⟨answers, -, -, clear, state, timers⟩ := close_row_ticking_zero iR iM eR eM 0#u64 row after close
  exact ⟨answers, timers, clear, .inl state⟩

theorem Stopped.of_listen {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (syn : row.incarnation.state = .SynReceived)
    (listen : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok after) : Stopped row after := by
  obtain ⟨_, _, _, run, shape, clear, _, fresh, _⟩ :=
    TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM row
  obtain rfl := ok_inj (run.symm.trans listen)
  refine ⟨?_, by rw [shape], clear, .inr ⟨by rw [shape], syn⟩⟩
  rw [shape]
  unfold probeAnsBit
  simp only [fresh, Bool.false_eq_true, ↓reduceIte]
  cases row.reopen.from_tw <;> simp

/-- A row that a timer ended ticks less. -/
theorem Stopped.burst (stopped : Stopped row after)
    (clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0)
    (more : timerReached row.incarnation.timers.retransmit now = 1 ∨
      row.incarnation.state ≠ .Closed ∧ row.incarnation.send.next.val ≤ row.incarnation.send.una.val) :
    rowBurstLe now row after := by
  refine rowBurstLe_of_ticking_lt stopped.answers ?_
  have live := liveCount_pos (timerReached row.incarnation.timers.retransmit now) 1 (row := row)
  have before : 1 ≤ tickingCount now row ∧ (row.incarnation.state = .SynReceived → 2 ≤ tickingCount now row) := by
    unfold tickingCount
    rw [ite_eq_right (not_not_intro clear)]
    rcases more with due | ⟨opened, sent⟩
    · exact ⟨by omega, fun syn => by have := live (by rw [syn]; exact conn.State.noConfusion); omega⟩
    · refine ⟨by have := live opened; omega, fun syn => ?_⟩
      rw [liveCount_syn _ _ syn, ite_eq_right (Nat.not_lt.mpr sent)]
      omega
  have timers := stopped.timers
  rw [conn.Timers.NONE_eq] at timers
  have after_ : tickingCount now after = liveCount 0 1 after := by
    have quiet : ¬ HasFourTuple after.incarnation.state := by
      rcases stopped.state with state | ⟨state, -⟩ <;> rw [state] <;> exact id
    unfold tickingCount
    rw [probeWork_of_no_tuple quiet, ite_eq_right (not_not_intro stopped.clear), timers]
    rcases stopped.state with state | ⟨state, -⟩ <;> simp [timerReached_far, state]
  rw [after_]
  rcases stopped.state with state | ⟨state, syn⟩
  · rw [liveCount_closed _ _ state]
    exact before.1
  · rw [liveCount_else _ _ (by rw [state]; exact conn.State.noConfusion) (by rw [state]; exact conn.State.noConfusion)]
    exact before.2 syn

end TcpLayerTopTimersBurstRows
