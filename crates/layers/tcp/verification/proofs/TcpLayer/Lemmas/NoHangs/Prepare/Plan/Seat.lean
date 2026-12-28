import TcpLayer.Lemmas.NoHangs.Prepare.Plan.Step
import TcpLayer.Lemmas.NoHangs.AskBit
import TcpLayer.Lemmas.NoHangs.Prepare.SeatReady
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.User.SeatIss

/-! # Seating the ISS does not raise `rowSilent`

`plan_row` seats the ISS of a row whose first SYN is still to go
(`seat_syn_iss`): SND.UNA, SND.NXT and SND.MAX all move from the old ISS to
the new one. `seat_syn_iss_silent_le`: the cursor stays at one flight, the
SYN bit falls (2), and the rest stays, given `SeatReady`: nothing sent
(SND.UNA = SND.NXT = ISS), no path repair and no FIN sent. A lost resend
counts from SND.UNA or past it, and SND.MAX is at SND.UNA after. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- What seating keeps and moves. -/
structure SeatStep {Bf Rn : Type} (row row1 : conn.Conn Bf Rn) : Prop where
  owes : row1.owes = row.owes
  cold_mask : row1.incarnation.cold_mask = row.incarnation.cold_mask
  time_wait : row1.incarnation.timers.time_wait = row.incarnation.timers.time_wait
  idle : row1.incarnation.timers.idle = row.incarnation.timers.idle
  retransmit : row1.incarnation.timers.retransmit = row.incarnation.timers.retransmit
  ack : row1.incarnation.timers.ack = row.incarnation.timers.ack
  state : row1.incarnation.state = row.incarnation.state
  tw_at_far : row1.incarnation.tw_at_far = row.incarnation.tw_at_far
  from_tw : row1.reopen.from_tw = row.reopen.from_tw
  probe_answered : row1.incarnation.probe_answered = row.incarnation.probe_answered
  reset : row1.reset = row.reset
  resend : row1.incarnation.resend = row.incarnation.resend
  rxt : row1.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt
  flight : row1.flight = row.flight
  fin : row1.incarnation.send.fin = row.incarnation.send.fin
  ack_owed : row1.incarnation.ack_owed = row.incarnation.ack_owed
  keep_alive_owed : row1.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed
  una : row1.incarnation.send.una = row1.incarnation.send.iss
  next : row1.incarnation.send.next = row1.incarnation.send.una
  max : row1.incarnation.send.max = row1.incarnation.send.una
  seated : row1.incarnation.isn = .Seated
  send_buffer : row1.send_buffer = row.send_buffer
  rtt : row1.incarnation.rtt = row.incarnation.rtt

theorem SeatStep.silent_le {Bf Rn : Type} {row row1 : conn.Conn Bf Rn} (s : SeatStep row row1)
    (hready : SeatReady row) (hisn : row.incarnation.isn = .Due)
    (hst : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
    (hm : row.incarnation.send.max = row.incarnation.send.iss) (e : Nat) (m : Bool) :
    rowSilent e m row1 ≤ rowSilent e m row := by
  obtain ⟨hu, hn, hrep, hfin⟩ := hready.unsent hisn hst hm
  have hc : coldAt m row1 = coldAt m row := by unfold coldAt; rw [s.cold_mask]
  have ht (c : Bool) : tickingAt e c row1 = tickingAt e c row := by
    have live (r b : Nat) : liveCount r b row1 = liveCount r b row := by
      unfold liveCount; rw [s.state, s.next, hu, hn, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)]
    unfold tickingAt; rw [s.time_wait, s.idle, s.retransmit, s.ack, s.state, s.tw_at_far, live]
  have hp : probeAnsBit row1 = probeAnsBit row := by
    unfold probeAnsBit; rw [s.from_tw, s.probe_answered]
  have hr : resetBit row1 = resetBit row := by unfold resetBit; rw [s.reset]
  have hF : rowFlight row1 = rowFlight row := by unfold rowFlight; rw [s.send_buffer]
  have hf (c : Bool) : flightPart e c row1 ≤ flightPart e c row := by
    have hs : sends row1 = sends row := by unfold sends; rw [s.state]
    rw [flightPart_eq, flightPart_eq, hs]
    split
    · have hcur1 : cursorRto e c row1 = rowFlight row1 := by
        unfold cursorRto; rw [s.next]
        split <;> simp
      have hcur : cursorRto e c row = rowFlight row := by
        unfold cursorRto; rw [hu, hn]
        split <;> simp
      have hres : resendPart row1 ≤ resendPart row := by
        unfold resendPart
        rw [s.resend, s.rxt]
        cases hrs : row.incarnation.resend with
        | No => exact le_refl _
        | First => exact le_refl _
        | Lost =>
          simp only []
          rw [s.max]
          omega
      have hrep1 : repairPart row1 = 0 := by unfold repairPart; rw [s.flight, hrep]; rfl
      have hrep0 : repairPart row = 0 := by unfold repairPart; rw [hrep]; rfl
      have ha : ackBit row1 = ackBit row := by unfold ackBit; rw [s.ack_owed, s.ack]
      have hk : askBit e row1 = askBit e row := by
        rw [askBit_of_not_probing (TcpEffect.probing_of_una_le_iss (congrArg UScalar.val s.una).le),
          askBit_of_not_probing (TcpEffect.probing_of_una_le_iss (congrArg UScalar.val hu).le), s.keep_alive_owed,
          s.max, hm, hu, ite_eq_left rfl, ite_eq_left rfl]
      have hsyn1 : synUnsentBit row1 = 0 := by unfold synUnsentBit; rw [s.seated]
      have hfin' : finUnsentBit row1 = finUnsentBit row := by
        unfold finUnsentBit; rw [s.fin]
        cases hf : row.incarnation.send.fin with
        | None => rfl
        | Queued => rfl
        | Sent at' => exact absurd hf (hfin at')
      unfold fpBody
      omega
    · exact le_refl _
  unfold rowSilent
  rw [hc, ht, hp, hr, s.owes]
  have := hf (coldAt m row)
  omega

/-- **Seating the ISS does not raise `rowSilent`.** -/
theorem seat_syn_iss_silent_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row1 : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64} (now : U64)
    (hready : SeatReady row) (hisn : row.incarnation.isn = .Due)
    (hst : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
    (hm : row.incarnation.send.max = row.incarnation.send.iss)
    (h : seat_syn_iss iR iM eR eM row key micros now = ok row1) :
    (∀ e m, rowSilent e m row1 ≤ rowSilent e m row) ∧ SeatStep row row1 := by
  rw [TcpEffect.seat_syn_iss_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨row2, hseat, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  have step : SeatStep row
      { row2 with incarnation := { row2.incarnation with isn_chosen_at := TcpEffect.isnTime now micros } } := by
    cases (TcpEffect.seat_iss_effect iR iM eR eM row _ row2).mp hseat with
    | quiet _ _ =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    | urgent _ _ _ =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨step.silent_le hready hisn hst hm, step⟩

end TcpLayerNoHangs
