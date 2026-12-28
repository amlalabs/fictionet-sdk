import TcpLayer.Lemmas.NoHangs.Prepare.Weight

/-! # Weights of rows that keep their sending core

`CoreSame row row'`: `row'` keeps the state, the send variables, the resend
cursor, the path repair, the ISN state and the TIME-WAIT and retransmission
timers of `row`. Across such a step a row's weight changes only by its idle
and ACK timers, its ACK and what asks the peer, and its probe and reset bits
(`weight_le_core`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- `fpBody` without the ACK and what asks the peer. -/
def fpRest {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) : Nat :=
  cursorRto e cold row + resendPart row + repairPart row + 2 * synUnsentBit row +
    2 * finUnsentBit row

theorem fpBody_split {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) :
    fpBody e cold row = fpRest e cold row + 2 * ackBit row + 2 * askBit e row := by
  unfold fpBody fpRest; omega

/-- `row'` keeps the sending core of `row`. -/
structure CoreSame {Bf Rn : Type} (row row' : conn.Conn Bf Rn) : Prop where
  state : row'.incarnation.state = row.incarnation.state
  send : row'.incarnation.send = row.incarnation.send
  resend : row'.incarnation.resend = row.incarnation.resend
  rxt : row'.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt
  flight : row'.flight = row.flight
  isn : row'.incarnation.isn = row.incarnation.isn
  time_wait : row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait
  tw_at_far : row'.incarnation.tw_at_far = row.incarnation.tw_at_far
  retransmit : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit
  send_buffer : row'.send_buffer = row.send_buffer

theorem CoreSame.refl {Bf Rn : Type} (row : conn.Conn Bf Rn) : CoreSame row row :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreSame.trans {Bf Rn : Type} {a b c : conn.Conn Bf Rn} (h1 : CoreSame a b)
    (h2 : CoreSame b c) : CoreSame a c :=
  ⟨h2.state.trans h1.state, h2.send.trans h1.send, h2.resend.trans h1.resend, h2.rxt.trans h1.rxt,
    h2.flight.trans h1.flight, h2.isn.trans h1.isn, h2.time_wait.trans h1.time_wait,
    h2.tw_at_far.trans h1.tw_at_far, h2.retransmit.trans h1.retransmit,
    h2.send_buffer.trans h1.send_buffer⟩

theorem CoreSame.sends {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (c : CoreSame row row') :
    sends row' = sends row := by
  unfold TcpLayerNoHangs.sends; rw [c.state]

theorem CoreSame.fpRest {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (c : CoreSame row row')
    (e : Nat) (cold : Bool) : fpRest e cold row' = fpRest e cold row := by
  have hsyn : synUnsentBit row' = synUnsentBit row := by
    unfold synUnsentBit; rw [c.isn, c.state, c.send]
  have hfin : finUnsentBit row' = finUnsentBit row := by
    unfold finUnsentBit; rw [c.send]
  have hF : rowFlight row' = rowFlight row := by unfold rowFlight; rw [c.send_buffer]
  have hrep : repairPart row' = repairPart row := by
    unfold repairPart; rw [c.flight, c.send, hF]
  have hres : resendPart row' = resendPart row := by
    unfold resendPart; rw [c.resend, c.send, c.rxt, hF]
  have hcur : cursorRto e cold row' = cursorRto e cold row := by
    unfold cursorRto; rw [c.send, c.retransmit, hF]
  unfold TcpLayerNoHangs.fpRest
  rw [hsyn, hfin, hrep, hres, hcur]

theorem CoreSame.twFarBit {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (c : CoreSame row row')
    (e : Nat) : TcpLayerNoHangs.twFarBit e row' = TcpLayerNoHangs.twFarBit e row := by
  unfold TcpLayerNoHangs.twFarBit; rw [c.state, c.time_wait, c.tw_at_far]

/-- **Weights across a step that keeps the sending core.** The idle and ACK
timers and the ACK and what asks the peer count 8 and 2 each. In SYN-RECEIVED the
idle timer pays for nothing else (`liveCount`). -/
theorem weight_le_core {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (c : CoreSame row row') (hp : probeAnsBit row' ≤ probeAnsBit row)
    (hr : resetBit row' ≤ resetBit row)
    (hT : 8 * (reachedAt row'.incarnation.timers.idle e + reachedAt row'.incarnation.timers.ack e) +
        2 * (ackBit row' + askBit e row') ≤
      8 * (reachedAt row.incarnation.timers.idle e + reachedAt row.incarnation.timers.ack e) +
        2 * (ackBit row + askBit e row))
    (syn : row.incarnation.state = .SynReceived →
      reachedAt row'.incarnation.timers.idle e ≤ reachedAt row.incarnation.timers.idle e ∧
      8 * reachedAt row'.incarnation.timers.ack e + 2 * (ackBit row' + askBit e row') ≤
        8 * reachedAt row.incarnation.timers.ack e + 2 * (ackBit row + askBit e row)) :
    rowWeight e row' ≤ rowWeight e row := by
  have live : liveBit e row' = liveBit e row ∨
      (row.incarnation.state = .SynReceived ∧
        reachedAt row'.incarnation.timers.idle e + liveBit e row' ≤
          reachedAt row.incarnation.timers.idle e + liveBit e row) := by
    by_cases st : row.incarnation.state = .SynReceived
    · exact .inr ⟨st, liveCount_idle_mono c.state (by rw [c.send]; exact id) (by rw [c.retransmit]) (syn st).1⟩
    · left
      unfold liveBit
      by_cases closed : row.incarnation.state = .Closed
      · rw [liveCount_closed _ _ closed, liveCount_closed _ _ (c.state.trans closed)]
      · rw [liveCount_else _ _ closed st, liveCount_else _ _ (c.state ▸ closed) (c.state ▸ st)]
  unfold rowWeight
  rw [tickingAt_false, tickingAt_false, flightPart_eq, flightPart_eq, c.sends, c.twFarBit e,
    c.time_wait, c.retransmit]
  have h1 := ackBit_le row
  have h2 := askBit_le e row
  rcases live with live | ⟨st, live⟩
  · rw [live]
    split
    · rw [fpBody_split, fpBody_split, c.fpRest]
      omega
    · omega
  · have := (syn st).2
    split
    · rw [fpBody_split, fpBody_split, c.fpRest]
      omega
    · omega

/-- **Weights by their parts.** A step that keeps the state and the
TIME-WAIT timer, sends nothing back, and raises no other timer, no probe or
reset bit and not `fpBody`, does not raise the weight. -/
theorem weight_le_parts {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hstate : row'.incarnation.state = row.incarnation.state)
    (htw : row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait)
    (hfar : row'.incarnation.tw_at_far = row.incarnation.tw_at_far)
    (hsend : row.incarnation.send.una.val < row.incarnation.send.next.val →
      row'.incarnation.send.una.val < row'.incarnation.send.next.val)
    (hp : probeAnsBit row' ≤ probeAnsBit row) (hr : resetBit row' ≤ resetBit row)
    (hi : reachedAt row'.incarnation.timers.idle e ≤ reachedAt row.incarnation.timers.idle e)
    (ha : reachedAt row'.incarnation.timers.ack e ≤ reachedAt row.incarnation.timers.ack e)
    (hrt : reachedAt row'.incarnation.timers.retransmit e ≤ reachedAt row.incarnation.timers.retransmit e)
    (hfp : fpBody e false row' ≤ fpBody e false row) :
    rowWeight e row' ≤ rowWeight e row := by
  have hs : sends row' = sends row := by unfold TcpLayerNoHangs.sends; rw [hstate]
  have htf : twFarBit e row' = twFarBit e row := by
    unfold TcpLayerNoHangs.twFarBit; rw [hstate, htw, hfar]
  have live : reachedAt row'.incarnation.timers.idle e + liveBit e row' ≤
      reachedAt row.incarnation.timers.idle e + liveBit e row := liveCount_idle_mono hstate hsend hrt hi
  unfold rowWeight
  rw [tickingAt_false, tickingAt_false, flightPart_eq, flightPart_eq, hs, htf, htw]
  split <;> omega

/-- A step whose retransmission timer was reached and is no longer, keeping
the state and TIME-WAIT timer, raising no other timer, probe or reset bit and
`fpBody` by less than 8, does not raise the weight. -/
theorem weight_le_retx_drop {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hstate : row'.incarnation.state = row.incarnation.state)
    (htw : row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait)
    (hfar : row'.incarnation.tw_at_far = row.incarnation.tw_at_far)
    (hp : probeAnsBit row' ≤ probeAnsBit row) (hr : resetBit row' ≤ resetBit row)
    (hi : reachedAt row'.incarnation.timers.idle e ≤ reachedAt row.incarnation.timers.idle e)
    (ha : reachedAt row'.incarnation.timers.ack e ≤ reachedAt row.incarnation.timers.ack e)
    (hrt : reachedAt row'.incarnation.timers.retransmit e = 0)
    (hr1 : reachedAt row.incarnation.timers.retransmit e = 1)
    (hfp : fpBody e false row' ≤ fpBody e false row + 7) :
    rowWeight e row' ≤ rowWeight e row := by
  have hs : sends row' = sends row := by unfold TcpLayerNoHangs.sends; rw [hstate]
  have htf : twFarBit e row' = twFarBit e row := by
    unfold TcpLayerNoHangs.twFarBit; rw [hstate, htw, hfar]
  have live : reachedAt row'.incarnation.timers.idle e + liveBit e row' + 1 ≤
      reachedAt row.incarnation.timers.idle e + 1 + liveBit e row := by
    unfold liveBit
    rw [hrt, hr1]
    exact liveCount_timeout hstate hi (reachedAt_le _ _)
  unfold rowWeight
  rw [tickingAt_false, tickingAt_false, flightPart_eq, flightPart_eq, hs, htf, htw]
  split <;> omega

end TcpLayerNoHangs
