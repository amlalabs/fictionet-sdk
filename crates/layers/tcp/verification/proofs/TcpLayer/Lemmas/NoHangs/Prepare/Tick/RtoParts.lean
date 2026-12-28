import TcpLayer.Lemmas.NoHangs.AskBit
import TcpLayer.Lemmas.NoHangs.Prepare.Core
import TcpLayer.Lemmas.NoHangs.Prepare.SeatReady
import TcpLayer.Lemmas.Timers.Burst.Rows.RetransmitTimeoutBurst

/-! # Parts of a retransmission timeout's weight

The RTO a timeout backs off to is at least 1000 ms and no shorter than
before (`rto_expiry_floor`, `rto_expiry_grows`), so the timer it arms is not
reached at `now`. `fpBody_backoff_le`: a backoff keeps the send variables and
raises `fpBody` by at most an owed ACK and an ask; `fpBody_rearmed_le`: a
retransmission from SND.UNA keeps the cursor at one flight and raises it by
at most the resend and the FIN going again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopTimersBurstSent (timerReached_sat_add_pos)

set_option autoImplicit false

namespace TcpLayerNoHangs


/-- A backed-off RTO is at least the floor of 1000 ms. -/
theorem rto_expiry_floor {config : fictionet_core.rtt.TcpConfig} {est afterExpiry : fictionet_core.rtt.Tcp}
    {syn : Bool} (valid : (RttProofs.config config).Valid)
    (bounded : (RttProofs.tcp est).Bounded) (floor : 1000 ≤ config.minimum.val)
    (expired : fictionet_core.rtt.Tcp.expire config est syn = ok afterExpiry) :
    1000 ≤ afterExpiry.rto.val := by
  have estimate := RttProofs.tcp_expire_spec config est syn valid bounded
  rw [expired] at estimate
  have readback : RttProofs.tcp afterExpiry =
      RttSpec.FiniteTcp.expire ⟨RttProofs.config config, valid⟩ (RttProofs.tcp est) syn := by
    simpa using estimate
  rw [RttFacts.expire_eq] at readback
  change 1000 ≤ (RttProofs.tcp afterExpiry).rto
  rw [readback]
  dsimp only
  have floorStable : 1000 ≤ (RttProofs.config config).minimum := floor
  have clockLimit : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
  cases cap : (RttProofs.config config).maximum with
  | none => simp only []; omega
  | some value =>
    simp only []
    have lower : (RttProofs.config config).minimum ≤ value := by
      have limits := valid.2.2
      simp [cap] at limits
      exact limits.1.trans limits.2.2
    omega

/-- A backed-off RTO is no shorter than before. -/
theorem rto_expiry_grows {config : fictionet_core.rtt.TcpConfig} {est after : fictionet_core.rtt.Tcp}
    {syn : Bool} (hcfg : (RttProofs.config config).Valid) (hbnd : (RttProofs.tcp est).Bounded)
    (hcap : ∀ cap, (RttProofs.config config).maximum = some cap → est.rto.val ≤ cap)
    (expired : fictionet_core.rtt.Tcp.expire config est syn = ok after) :
    est.rto.val ≤ after.rto.val := by
  have run := RttProofs.tcp_expire_spec config est syn hcfg hbnd
  rw [expired] at run
  have exactRtt : RttProofs.tcp after =
      RttSpec.FiniteTcp.expire ⟨RttProofs.config config, hcfg⟩ (RttProofs.tcp est) syn := by
    simpa using run
  have clock : est.rto.val ≤ RttSpec.clockLimit := hbnd.1
  change (RttProofs.tcp est).rto ≤ (RttProofs.tcp after).rto
  rw [exactRtt, RttFacts.expire_eq]
  dsimp only
  have backoff : (RttProofs.tcp est).rto ≤
      max (RttProofs.config config).minimum (2 * (RttProofs.tcp est).rto) := by
    apply le_trans _ (le_max_right _ _)
    rw [Nat.two_mul]
    exact Nat.le_add_right _ _
  cases maximum : (RttProofs.config config).maximum with
  | none => exact le_min clock backoff
  | some cap => exact le_min clock (le_min (hcap cap maximum) backoff)

/-- The row a retransmission timeout reads: its path repair and Limited
Transmit cleared. -/
abbrev rtoC {B E : Type} (row : conn.Conn B E) : conn.Conn B E :=
  TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row)

/-- A timer armed a positive time past `now` is not reached at `now`. -/
theorem reachedAt_sat_add_pos (now d : U64) (hd : 0 < d.val) :
    reachedAt (core.num.U64.saturating_add now d) now.val = 0 :=
  timerReached_sat_add_pos now d hd

/-- `cursorRto` of a row whose mark is read as clear. -/
theorem cursorRto_false {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) :
    cursorRto e false row =
      min (row.incarnation.send.una.val + rowFlight row - row.incarnation.send.next.val)
          (rowFlight row) +
        reachedAt row.incarnation.timers.retransmit e *
          min (row.incarnation.send.next.val - row.incarnation.send.una.val) (rowFlight row) := rfl

theorem cursorRto_le_of_unreached {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hbuf : row'.send_buffer = row.send_buffer)
    (hr : reachedAt row'.incarnation.timers.retransmit e = 0) :
    cursorRto e false row' ≤ cursorRto e false row := by
  have hu : row'.incarnation.send.una = row.incarnation.send.una := congrArg (·.una) hsend
  have hn : row'.incarnation.send.next = row.incarnation.send.next := congrArg (·.next) hsend
  have hf : rowFlight row' = rowFlight row := by unfold rowFlight; rw [hbuf]
  rw [cursorRto_false, cursorRto_false, hu, hn, hr, hf, Nat.zero_mul, Nat.add_zero]
  exact Nat.le_add_right _ _

theorem cursorRto_reached {Bf Rn : Type} {e : Nat} {row : conn.Conn Bf Rn}
    (hr : reachedAt row.incarnation.timers.retransmit e = 1) :
    cursorRto e false row = rowFlight row := by
  unfold cursorRto
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact cursor_rto_reached _ _ _

theorem repairPart_cancelled {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.flight.retry_end = 0#u64) : repairPart row = 0 := by
  unfold repairPart; rw [h]; rfl

theorem resendPart_le_one {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.resend = .First ∨ row.incarnation.resend = .No) : resendPart row ≤ 1 := by
  unfold resendPart; rcases h with h | h <;> simp only [h] <;> omega

/-- A row that keeps its send variables, resend cursor and ISN state, has its
path repair cancelled and its retransmission timer not reached: its
`fpBody` rises by at most an owed ACK and an ask. -/
theorem fpBody_backoff_le {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hstate : row'.incarnation.state = row.incarnation.state)
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hbuf : row'.send_buffer = row.send_buffer)
    (hres : row'.incarnation.resend = row.incarnation.resend)
    (hrxt : row'.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt)
    (hisn : row'.incarnation.isn = row.incarnation.isn)
    (hrep : row'.flight.retry_end = 0#u64)
    (hretx : reachedAt row'.incarnation.timers.retransmit e = 0) :
    fpBody e false row' ≤ fpBody e false row + 4 := by
  have hc := cursorRto_le_of_unreached hsend hbuf hretx
  have hf : rowFlight row' = rowFlight row := by unfold rowFlight; rw [hbuf]
  have hr : resendPart row' = resendPart row := by unfold resendPart; rw [hres, hsend, hrxt, hf]
  have hp := repairPart_cancelled hrep
  have hs : synUnsentBit row' = synUnsentBit row := by unfold synUnsentBit; rw [hisn, hstate, hsend]
  have hf : finUnsentBit row' = finUnsentBit row := by unfold finUnsentBit; rw [hsend]
  have h1 := ackBit_le row'
  have h2 := askBit_le e row'
  unfold fpBody
  omega

/-- A retransmission from SND.UNA: SND.NXT at SND.UNA and the timer armed
on, where it was reached; the resend cursor at most 1, the path repair
cancelled: `fpBody` rises by at most the FIN going again and the resend. -/
theorem fpBody_rearmed_le {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hstate : row'.incarnation.state = row.incarnation.state)
    (huna : row'.incarnation.send.una = row.incarnation.send.una)
    (hnext : row'.incarnation.send.next = row.incarnation.send.una)
    (hmax : row'.incarnation.send.max = row.incarnation.send.max)
    (hiss : row'.incarnation.send.iss = row.incarnation.send.iss)
    (hisn : row'.incarnation.isn = row.incarnation.isn)
    (hbuf : row'.send_buffer = row.send_buffer)
    (hres : row'.incarnation.resend = .First ∨ row'.incarnation.resend = .No)
    (hrep : row'.flight.retry_end = 0#u64)
    (outstanding : row.incarnation.send.max ≠ row.incarnation.send.una)
    (hack : row'.incarnation.ack_owed = row.incarnation.ack_owed)
    (hackAt : row'.incarnation.timers.ack = row.incarnation.timers.ack)
    (hrt : reachedAt row'.incarnation.timers.retransmit e = 0)
    (hr1 : reachedAt row.incarnation.timers.retransmit e = 1) :
    fpBody e false row' ≤ fpBody e false row + 7 := by
  have hf : rowFlight row' = rowFlight row := by unfold rowFlight; rw [hbuf]
  have hc' : cursorRto e false row' = rowFlight row := by
    rw [cursorRto_false, huna, hnext, hrt, hf, Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel_left,
      Nat.min_self]
  have hc := cursorRto_reached hr1
  have hr := resendPart_le_one hres
  have hp := repairPart_cancelled hrep
  have hs : synUnsentBit row' = synUnsentBit row := by
    unfold synUnsentBit; rw [hisn, hstate, hmax, hiss]
  have hf := finUnsentBit_le row'
  have ha : ackBit row' = ackBit row := by unfold ackBit; rw [hack, hackAt]
  have hk : askBit e row' = 0 := askBit_of_flight (by rw [hmax, huna]; exact outstanding)
  unfold fpBody
  omega

end TcpLayerNoHangs
