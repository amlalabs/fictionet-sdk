import TcpLayer.Lemmas.NoHangs.Prepare.Core

/-! # Steps of `plan_row` that `rowSilent` barely sees

`PlanStep row row'`: `row'` keeps every field `rowSilent` reads of `row`,
except that it may no longer owe (`owes := false`), nor ask its peer at `e`. Planning, holding and
building make such steps (`plan_row`'s write-back: the clock, the persist
timer, cwnd); `PlanStep.silent_le`: they do not raise `rowSilent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- `row'` keeps what `rowSilent` reads of `row` at `e`, its owed flag perhaps
cleared, and has to ask its peer only where `row` had to. -/
structure PlanStep {Bf Rn : Type} (e : Nat) (row row' : conn.Conn Bf Rn) : Prop where
  owes : row'.owes = row.owes ∨ row'.owes = false
  resend : row'.incarnation.resend = row.incarnation.resend
  state : row'.incarnation.state = row.incarnation.state
  send : row'.incarnation.send = row.incarnation.send
  rxt : row'.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt
  flight : row'.flight = row.flight
  isn : row'.incarnation.isn = row.incarnation.isn
  time_wait : row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait
  tw_at_far : row'.incarnation.tw_at_far = row.incarnation.tw_at_far
  retransmit : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit
  idle : row'.incarnation.timers.idle = row.incarnation.timers.idle
  ack : row'.incarnation.timers.ack = row.incarnation.timers.ack
  ack_owed : row'.incarnation.ack_owed = row.incarnation.ack_owed
  ask : askBit e row' ≤ askBit e row
  cold_mask : row'.incarnation.cold_mask = row.incarnation.cold_mask
  from_tw : row'.reopen.from_tw = row.reopen.from_tw
  probe_answered : row'.incarnation.probe_answered = row.incarnation.probe_answered
  reset : row'.reset = row.reset
  send_buffer : row'.send_buffer = row.send_buffer
  rtt : row'.incarnation.rtt = row.incarnation.rtt

theorem PlanStep.refl {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) : PlanStep e row row where
  owes := .inl rfl
  resend := rfl
  state := rfl
  send := rfl
  rxt := rfl
  flight := rfl
  isn := rfl
  time_wait := rfl
  tw_at_far := rfl
  retransmit := rfl
  idle := rfl
  ack := rfl
  ack_owed := rfl
  ask := le_rfl
  cold_mask := rfl
  from_tw := rfl
  probe_answered := rfl
  reset := rfl
  send_buffer := rfl
  rtt := rfl

theorem PlanStep.trans {Bf Rn : Type} {e : Nat} {a b c : conn.Conn Bf Rn} (h1 : PlanStep e a b)
    (h2 : PlanStep e b c) : PlanStep e a c where
  owes := by
    rcases h2.owes with h | h
    · rw [h]; exact h1.owes
    · exact Or.inr h
  resend := h2.resend.trans h1.resend
  state := h2.state.trans h1.state
  send := h2.send.trans h1.send
  rxt := h2.rxt.trans h1.rxt
  flight := h2.flight.trans h1.flight
  isn := h2.isn.trans h1.isn
  time_wait := h2.time_wait.trans h1.time_wait
  tw_at_far := h2.tw_at_far.trans h1.tw_at_far
  retransmit := h2.retransmit.trans h1.retransmit
  idle := h2.idle.trans h1.idle
  ack := h2.ack.trans h1.ack
  ack_owed := h2.ack_owed.trans h1.ack_owed
  ask := h2.ask.trans h1.ask
  cold_mask := h2.cold_mask.trans h1.cold_mask
  from_tw := h2.from_tw.trans h1.from_tw
  probe_answered := h2.probe_answered.trans h1.probe_answered
  reset := h2.reset.trans h1.reset
  send_buffer := h2.send_buffer.trans h1.send_buffer
  rtt := h2.rtt.trans h1.rtt

/-- **A `PlanStep` does not raise `rowSilent`.** -/
theorem PlanStep.silent_le {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (p : PlanStep e row row') (m : Bool) : rowSilent e m row' ≤ rowSilent e m row := by
  have hc : coldAt m row' = coldAt m row := by unfold coldAt; rw [p.cold_mask]
  have ht (c : Bool) : tickingAt e c row' = tickingAt e c row := by
    unfold tickingAt
    rw [p.time_wait, p.idle, p.retransmit, p.ack, p.state, p.tw_at_far,
      liveCount_congr _ _ p.state (by rw [p.send]) (by rw [p.send])]
  have hp : probeAnsBit row' = probeAnsBit row := by
    unfold probeAnsBit; rw [p.from_tw, p.probe_answered]
  have hr : resetBit row' = resetBit row := by unfold resetBit; rw [p.reset]
  have hf (c : Bool) : flightPart e c row' ≤ flightPart e c row := by
    have hs : sends row' = sends row := by unfold sends; rw [p.state]
    rw [flightPart_eq, flightPart_eq, hs]
    split
    · have hF : rowFlight row' = rowFlight row := by unfold rowFlight; rw [p.send_buffer]
      have hcur : cursorRto e c row' = cursorRto e c row := by
        unfold cursorRto; rw [p.send, p.retransmit, hF]
      have hres : resendPart row' = resendPart row := by
        unfold resendPart; rw [p.resend, p.send, p.rxt, hF]
      have hrep : repairPart row' = repairPart row := by
        unfold repairPart; rw [p.flight, p.send, hF]
      have ha : ackBit row' = ackBit row := by unfold ackBit; rw [p.ack_owed, p.ack]
      have hk := p.ask
      have hsyn : synUnsentBit row' = synUnsentBit row := by
        unfold synUnsentBit; rw [p.isn, p.state, p.send]
      have hfin : finUnsentBit row' = finUnsentBit row := by unfold finUnsentBit; rw [p.send]
      unfold fpBody
      omega
    · exact le_refl _
  have hd : (if row'.owes = true ∨ coldAt m row = false then 1 else 0) ≤
      (if row.owes = true ∨ coldAt m row = false then 1 else 0) := by
    rcases p.owes with h | h
    · rw [h]
    · rw [h]; split <;> split <;> simp_all
  unfold rowSilent
  rw [hc, ht, hp, hr]
  have := hf (coldAt m row)
  omega

end TcpLayerNoHangs
