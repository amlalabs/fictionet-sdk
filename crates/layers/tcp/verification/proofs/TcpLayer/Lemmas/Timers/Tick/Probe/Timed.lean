import TcpLayer.Lemmas.Timers.Tick.Probe.Step

/-! # A main step that leaves the persist timer at the time of the first probe

A tick whose persist timer has run out on a row that waits for its first probe sets that timer to the time of the probe,
or finds the probe due and sets it past the clock. Either way the main step may as well have set the timer to the time
of the probe (`ProbeStep.timed`), and then no main step leaves a timer that has run out before the probe is due
(`ProbeStep.with_persist`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersTickCalmTail (WaitsFirstProbe)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {Bf Rn : Type} {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {main after : conn.Conn Bf Rn} {now : U64} {due : Prop}

/-- The probe step that is due on a row that waits for its first probe, from the row with its persist timer at the time
of that probe. -/
theorem ProbeStep.timed (step : ProbeStep iR iM eR eM due main now after) (reached : due)
    (probing : TcpEffect.probing main = true) (unprobed : main.retrans.probe_ms = 0#u64) :
    ProbeStep iR iM eR eM (TcpEffect.probeDue main now = true) (TcpEffect.settledRow (TcpEffect.probeTimed main)) now
      after := by
  have on : TcpEffect.probing (TcpEffect.settledRow (TcpEffect.probeTimed main)) = true :=
    (TcpEffect.probing_frame rfl rfl).trans probing
  have same : TcpEffect.probeAt (TcpEffect.settledRow (TcpEffect.probeTimed main)) = TcpEffect.probeAt main :=
    (TcpEffect.probeAt_of_unprobed (row := TcpEffect.settledRow (TcpEffect.probeTimed main)) unprobed).trans
      (TcpEffect.probeAt_of_unprobed unprobed).symm
  have goes_ (goes : TcpEffect.probeDue main now = true) :
      TcpEffect.probeDue (TcpEffect.settledRow (TcpEffect.probeTimed main)) now = true := by
    rw [TcpEffect.probeDue_of_probing on, same, ← TcpEffect.probeDue_of_probing probing]; exact goes
  cases step with
  | none quiet => rw [quiet reached] at probing; cases probing
  | early _ _ _ _ early => exact .none fun goes => by rw [early] at goes; cases goes
  | closed _ _ first counts elapsed ends => exact .closed (first unprobed) on (fun _ => goes_ (first unprobed)) counts elapsed ends
  | owed _ _ _ first below =>
    have goes := first unprobed
    have step := ProbeStep.owed (iR := iR) (iM := iM) (eR := eR) (eM := eM) goes on
      (TcpEffect.probeDue_iff.mp goes).2.1
      (fun _ => goes_ goes) below
    rcases handoff : main.retrans.first_handoff
    · rw [TcpEffect.timedOut_counted (row := TcpEffect.settledRow (TcpEffect.probeTimed main)) handoff] at step
      rw [TcpEffect.timedOut_counted handoff]
      exact step
    · rw [TcpEffect.timedOut_put_off (row := TcpEffect.settledRow (TcpEffect.probeTimed main)) handoff] at step
      rw [TcpEffect.timedOut_put_off handoff]
      exact step

/-- The row of the main step, its persist timer chosen so that it has not run out before the first probe is due.
`acked` is the row the tail reads. -/
theorem ProbeStep.with_persist {acked : conn.Conn Bf Rn} {ack : Bool} {ackAt persist wake : U64}
    (persists : persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped acked ∨ persist = acked.timers.persist)
    (wakes : wake.val = min acked.timers.retransmit.val
      (min ackAt.val (min acked.timers.time_wait.val (min persist.val acked.timers.idle.val))))
    (step : ProbeStep iR iM eR eM (acked.timers.persist.val ≤ now.val ∧ acked.timers.persist.val < seq.FAR.val)
      { acked with
        incarnation.ack_owed := ack
        incarnation.timers := { acked.timers with ack := ackAt, persist := persist, wake := wake } } now after) :
    ∃ persist wake due,
      ((persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped acked) ∨ persist = acked.timers.persist ∨
        (persist = TcpEffect.probeAt acked ∧ WaitsFirstProbe acked)) ∧
      wake.val = min acked.timers.retransmit.val
        (min ackAt.val (min acked.timers.time_wait.val (min persist.val acked.timers.idle.val))) ∧
      let main : conn.Conn Bf Rn := { acked with
        incarnation.ack_owed := ack
        incarnation.timers := { acked.timers with ack := ackAt, persist := persist, wake := wake } }
      (main.retrans.probe_ms = 0#u64 → ProbePast now main) ∧ ProbeStep iR iM eR eM due main now after := by
  by_cases first : WaitsFirstProbe acked ∧
      acked.timers.persist.val ≤ now.val ∧ acked.timers.persist.val < seq.FAR.val
  · have timed := step.timed first.2 ((TcpEffect.probing_frame rfl rfl).trans first.1.probing) first.1.unprobed
    have same (persist wake : U64) : TcpEffect.probeAt { acked with
        incarnation.ack_owed := ack
        incarnation.timers := { acked.timers with ack := ackAt, persist := persist, wake := wake } } =
          TcpEffect.probeAt acked := by
      rw [TcpEffect.probeAt_of_unprobed first.1.unprobed]
      exact TcpEffect.probeAt_of_unprobed first.1.unprobed
    rw [TcpEffect.settledRow, TcpEffect.probeTimed, same persist wake] at timed
    exact ⟨_, _, _, .inr (.inr ⟨rfl, first.1⟩), TcpEffect.wakeOf_val _,
      fun unprobed _ _ _ => .inr ⟨(congrArg UScalar.val (same _ _)).le, .inl unprobed⟩, timed⟩
  · refine ⟨persist, wake, _, persists.imp_right .inl, wakes, ?_, step⟩
    rcases persists with ⟨far, -⟩ | rfl
    · exact fun _ => .of_far far
    by_cases runs : acked.timers.persist = seq.FAR
    · exact fun _ => .of_far runs
    · intro unprobed _ open_ on
      have late := fun reached => first ⟨⟨open_, (TcpEffect.probing_frame rfl rfl).symm.trans on, unprobed, runs⟩, reached⟩
      have set_ := lt_of_le_of_ne (le_far acked.timers.persist) fun off => runs (UScalar.eq_of_val_eq off)
      exact .inl (Nat.lt_of_not_le fun reached => late ⟨reached, set_⟩)

end TcpLayerTopTimersTickProbe
