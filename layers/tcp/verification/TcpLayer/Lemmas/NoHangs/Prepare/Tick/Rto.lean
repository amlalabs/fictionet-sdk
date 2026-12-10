import TcpLayer.Lemmas.NoHangs.Prepare.Core
import TcpLayer.Lemmas.NoHangs.Prepare.SeatReady
import TcpLayer.Lemmas.Timers.Burst.Rows.RetransmitTimeoutBurst

/-! # A retransmission timeout does not raise a row's weight

`retransmit_timeout_weight`: `retransmit_timeout` at `now` on a row whose
retransmission timer is reached at `now` leaves its weight at `now` no
higher.

* R2 reached: the row closes (its probe and reset bits are left, at most 4
  more, against the 8 of its reached timer), or a SYN-RECEIVED row goes back
  to LISTEN (its live bit left, against the 16 of its live bit and its timer).
* Nothing outstanding (`backoff_waiting_first`): the timer is armed one RTO
  on (8 less); a keep-alive and an ACK may be owed (2 more each).
* Data outstanding: the timer is armed one RTO on (8 less) and SND.NXT goes
  back to SND.UNA, so the cursor takes the due timeout's part (one flight
  before and after); the resend cursor is at most 1, the FIN may go again
  (2), the path repair is cancelled. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopTimersBurstSent (timerReached_sat_add_pos)

set_option autoImplicit false
set_option warningAsError false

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
  | none => simp only [cap]; omega
  | some value =>
    simp only [cap]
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

/-- A timer armed a positive time past `now` is not reached at `now`. -/
theorem reachedAt_sat_add_pos (now d : U64) (hd : 0 < d.val) :
    reachedAt (core.num.U64.saturating_add now d) now.val = 0 :=
  timerReached_sat_add_pos now d hd

theorem cursorRto_le_of_unreached {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hr : reachedAt row'.incarnation.timers.retransmit e = 0) :
    cursorRto e false row' ≤ cursorRto e false row := by
  unfold cursorRto
  rw [hsend, hr]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
  omega

theorem cursorRto_reached {Bf Rn : Type} {e : Nat} {row : conn.Conn Bf Rn}
    (hr : reachedAt row.incarnation.timers.retransmit e = 1) :
    cursorRto e false row = FLIGHT := by
  unfold cursorRto
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact cursor_rto_reached _ _

theorem repairPart_cancelled {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.flight.retry_end = 0#u64) : repairPart row = 0 := by
  unfold repairPart; rw [h]; rfl

theorem resendPart_le_one {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.resend = .First ∨ row.incarnation.resend = .No) : resendPart row ≤ 1 := by
  unfold resendPart; rcases h with h | h <;> rw [h] <;> omega

/-- A row that keeps its send variables, resend cursor and ISN state, has its
path repair cancelled and its retransmission timer not reached: its
`fpBody` rises by at most an owed ACK and keep-alive. -/
theorem fpBody_backoff_le {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hstate : row'.incarnation.state = row.incarnation.state)
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hres : row'.incarnation.resend = row.incarnation.resend)
    (hrxt : row'.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt)
    (hisn : row'.incarnation.isn = row.incarnation.isn)
    (hrep : row'.flight.retry_end = 0#u64)
    (hretx : reachedAt row'.incarnation.timers.retransmit e = 0) :
    fpBody e false row' ≤ fpBody e false row + 4 := by
  have hc := cursorRto_le_of_unreached hsend hretx
  have hr : resendPart row' = resendPart row := by unfold resendPart; rw [hres, hsend, hrxt]
  have hp := repairPart_cancelled hrep
  have hs : synUnsentBit row' = synUnsentBit row := by unfold synUnsentBit; rw [hisn, hstate, hsend]
  have hf : finUnsentBit row' = finUnsentBit row := by unfold finUnsentBit; rw [hsend]
  have h1 := ackBit_le row'
  have h2 := kaBit_le row'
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
    (hres : row'.incarnation.resend = .First ∨ row'.incarnation.resend = .No)
    (hrep : row'.flight.retry_end = 0#u64)
    (hack : row'.incarnation.ack_owed = row.incarnation.ack_owed)
    (hka : row'.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed)
    (hrt : reachedAt row'.incarnation.timers.retransmit e = 0)
    (hr1 : reachedAt row.incarnation.timers.retransmit e = 1) :
    fpBody e false row' ≤ fpBody e false row + 7 := by
  have hc' : cursorRto e false row' = FLIGHT := by
    unfold cursorRto; rw [huna, hnext, hrt]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    omega
  have hc := cursorRto_reached hr1
  have hr := resendPart_le_one hres
  have hp := repairPart_cancelled hrep
  have hs : synUnsentBit row' = synUnsentBit row := by
    unfold synUnsentBit; rw [hisn, hstate, hmax, hiss]
  have hf := finUnsentBit_le row'
  have ha : ackBit row' = ackBit row := by unfold ackBit; rw [hack]
  have hk : kaBit row' = kaBit row := by unfold kaBit; rw [hka]
  unfold fpBody
  omega

/-- The row a retransmission timeout goes on with: its path repair and
Limited Transmit cleared, this timeout counted. -/
abbrev rtoBase {B E : Type} (row : conn.Conn B E) : conn.Conn B E :=
  TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit
    (TcpLayerRetransmitTimeout.retransmitCancelled row))

/-- The idle tail of `backoff_waiting_first` (nothing outstanding) does not
raise the weight of the row the timeout ran on. -/
theorem backoff_idle_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row out : conn.Conn B E) {syn : Bool} {t : fictionet_core.rtt.Tcp} {rto : U64}
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (hreach : reachedAt row.incarnation.timers.retransmit now.val = 1)
    (expired : fictionet_core.rtt.Tcp.expire (rtoBase row).incarnation.rtt_config
      (rtoBase row).incarnation.rtt syn = ok t)
    (rtoRun : conn.Conn.rto_ms iR iM eR eM (TcpEffect.backoffPreRto (rtoBase row) syn t) = ok rto)
    (finish : (do
        let s1 ← alive.Conn.arm_idle iR iM eR eM (TcpEffect.backoffArmed (rtoBase row) now syn t rto)
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.owe_keep_alive iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1) = ok out) :
    rowWeight now.val out ≤ rowWeight now.val row ∧ (SeatReady row → SeatReady out) := by
  have floor := rto_expiry_floor hcfg hbnd hmin expired
      have pos := rto_ms_pos iR iM eR eM _ _ floor rtoRun
  have retry := reachedAt_sat_add_pos now _ pos
  obtain ⟨ko, ackOwed, ackAt, hko, hda, armed⟩ := TcpLayerTopTimersBackoffIdle.backoff_idle_tail
    iR iM eR eM (TcpEffect.backoffArmed (rtoBase row) now syn t rto) out now rfl finish
  let marked : conn.Conn B E := { rtoBase row with
    incarnation.ecn.reduced_until := TcpEffect.backoffReducedUntil (rtoBase row) syn
    incarnation.congestion.recover := (rtoBase row).incarnation.send.una }
  let marked' : conn.Conn B E :=
    { marked with
      incarnation.ack_owed := ackOwed,
      incarnation.timers := { marked.incarnation.timers with ack := ackAt } }
  have grows : marked.rtt.rto.val ≤ t.rto.val := rto_expiry_grows hcfg hbnd hcap expired
  have idle := (waiting_idle_rearm_owed iR iM eR eM marked' out t
    (core.num.U64.saturating_add now rto) now ko cached grows hko armed).2
  have ackCases := hda.timer_cases
  rw [TcpEffect.arm_idle_eq] at armed
  obtain rfl := ok_inj armed
  refine ⟨?_, fun hs => hs.of_same rfl rfl rfl (Or.inl rfl) rfl rfl⟩
  refine weight_le_retx_drop rfl rfl rfl (le_refl _) (le_refl _) idle ?_ retry hreach ?_
  · show reachedAt ackAt now.val ≤ _
    rcases ackCases with hfar | hsame
    · have : ackAt = seq.FAR := hfar
      rw [this, reachedAt_far]; exact Nat.zero_le _
    · have : ackAt = row.incarnation.timers.ack := hsame
      rw [this]
  · refine le_trans (fpBody_backoff_le rfl rfl rfl rfl rfl rfl retry) ?_
    omega

/-- **A retransmission timeout does not raise a row's weight.** -/
theorem retransmit_timeout_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (hreach : reachedAt row.incarnation.timers.retransmit now.val = 1)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    rowWeight now.val row' ≤ rowWeight now.val row ∧ (SeatReady row → SeatReady row') := by
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM
      (TcpLayerRetransmitTimeout.retransmitCancelled row) =
        ok (TcpLayerTopTimersTickRto.clearLimitedTransmit
          (TcpLayerRetransmitTimeout.retransmitCancelled row)) :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_run iR iM eR eM _
  have base : 8 + 8 * probeAnsBit row + 4 * resetBit row ≤ rowWeight now.val row := by
    unfold rowWeight; rw [tickingAt_false]; omega
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now row').mp h with
  | listen clear _ _ synRcvd _ listen =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    obtain ⟨rs, row1, _, hspec, hrow1, _, _, hftw, _⟩ :=
      TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM
        (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit
          (TcpLayerRetransmitTimeout.retransmitCancelled row)))
    rw [hspec] at listen; obtain rfl := ok_inj listen
    have hw := rowWeight_listen now.val (row := row1) (by rw [hrow1]) (by rw [hrow1])
    have hp : probeAnsBit row1 ≤ probeAnsBit row := by
      rw [hrow1]; unfold probeAnsBit; simp only [hftw, Bool.false_eq_true, ↓reduceIte]
      have sameProbe : (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit
          (TcpLayerRetransmitTimeout.retransmitCancelled row))).incarnation.probe_answered =
          row.incarnation.probe_answered := rfl
      rw [sameProbe]
      cases row.reopen.from_tw <;> simp
    have hr := resetBit_le row1
    have syn : row.incarnation.state = .SynReceived := synRcvd
    have big : 16 + 8 * probeAnsBit row + 4 * resetBit row ≤ rowWeight now.val row := by
      unfold rowWeight; rw [tickingAt_false, liveBit_of_ne (by rw [syn]; decide)]; omega
    have hlisten : row1.incarnation.state = .Listen := by rw [hrow1]
    refine ⟨by omega, fun _ => SeatReady.of_state ⟨(by rw [hlisten]; intro h; cases h), (by rw [hlisten]; intro h; cases h)⟩⟩
  | close clear _ _ _ _ _ _ _ _ closeRow =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    obtain ⟨c1, _, _, _, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' closeRow
    have c1' : probeAnsBit row' ≤ probeAnsBit row := c1
    refine ⟨?_, fun _ => SeatReady.of_state ⟨(by rw [c5]; intro h; cases h), (by rw [c5]; intro h; cases h)⟩⟩
    rw [rowWeight_closed now.val c5 c6]
    have := resetBit_le row'
    omega
  | waitingFirst clear _ _ _ backoff =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    have run := TcpEffect.backoff_waiting_first_to_run iR iM eR eM backoff
    cases run with
    | idle_off expired rtoRun _ =>
      have floor := rto_expiry_floor hcfg hbnd hmin expired
      have pos := rto_ms_pos iR iM eR eM _ _ floor rtoRun
      have hretx := reachedAt_sat_add_pos now _ pos
      refine ⟨?_, fun hs => hs.of_same rfl rfl rfl (Or.inl rfl) rfl rfl⟩
      refine weight_le_retx_drop rfl rfl rfl (le_refl _) (le_refl _) (le_refl _) (le_refl _) hretx
        hreach ?_
      refine le_trans (fpBody_backoff_le rfl rfl rfl rfl rfl rfl hretx) ?_
      omega
    | idle_quiet expired rtoRun _ arm1 kaNot =>
      refine backoff_idle_weight iR iM eR eM now row _ hcfg hbnd hmin hcap cached hreach expired
        rtoRun ?_
      rw [arm1, bind_ok, kaNot, bind_ok]
      rfl
    | idle_keep_alive expired rtoRun _ arm1 kaDue kaOk arm2 =>
      refine backoff_idle_weight iR iM eR eM now row _ hcfg hbnd hmin hcap cached hreach expired
        rtoRun ?_
      rw [arm1, bind_ok, kaDue, bind_ok]
      simp only [↓reduceIte, kaOk, bind_ok, arm2]
  | @retransmit _ x _ _ _ _ _ _ _ _ _ _ _ clear _ _ outstanding _ _ _ _ refresh expire _ rtoMs =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    obtain ⟨hm_eq, _⟩ := refresh_cold_mask_spec iR iM eR eM _ _ refresh
    have keep {α : Type} (f : conn.Conn B E → α) := congrArg f hm_eq
    have floor := rto_expiry_floor (config := x.incarnation.rtt_config) (est := x.incarnation.rtt)
      (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd)
      (by rw [hm_eq]; exact hmin) expire
    have pos := rto_ms_pos iR iM eR eM _ _ floor rtoMs
    have retry := reachedAt_sat_add_pos now _ pos
    refine ⟨?_, fun hs hi hst hm => ?_⟩
    swap
    · exfalso
      have e1 : row.incarnation.isn = .Due := (keep fun y => y.incarnation.isn).symm.trans hi
      have e2 : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived := by
        have := (keep fun y => y.incarnation.state).symm
        rcases hst with h | h
        · exact Or.inl (this.trans h)
        · exact Or.inr (this.trans h)
      have e3 : row.incarnation.send.max = row.incarnation.send.iss :=
        ((keep fun y => y.incarnation.send.max).symm.trans hm).trans
          (keep fun y => y.incarnation.send.iss)
      obtain ⟨hu, _⟩ := hs e1 e2 e3
      exact outstanding (e3.trans hu.symm)
    refine weight_le_retx_drop (keep fun y => y.incarnation.state)
      (keep fun y => y.incarnation.timers.time_wait) (keep fun y => y.incarnation.tw_at_far)
      (le_of_eq (keep probeAnsBit)) (le_of_eq (keep resetBit))
      (le_of_eq (keep fun y => reachedAt y.incarnation.timers.idle now.val))
      (le_of_eq (keep fun y => reachedAt y.incarnation.timers.ack now.val)) retry hreach ?_
    refine fpBody_rearmed_le (keep fun y => y.incarnation.state)
      (keep fun y => y.incarnation.send.una) ?_ (keep fun y => y.incarnation.send.max)
      (keep fun y => y.incarnation.send.iss) (keep fun y => y.incarnation.isn) ?_
      (keep fun y => y.flight.retry_end) (keep fun y => y.incarnation.ack_owed)
      (keep fun y => y.incarnation.keep_alive_owed) retry hreach
    · show TcpLayerRetransmitTimeout.nextFrom _ x = _
      unfold TcpLayerRetransmitTimeout.nextFrom
      split
      · rename_i hsyn
        exact (keep fun y => y.incarnation.send.iss).trans hsyn.symm
      · exact keep fun y => y.incarnation.send.una
    · show TcpLayerRetransmitTimeout.resendOf _ _ = _ ∨ TcpLayerRetransmitTimeout.resendOf _ _ = _
      unfold TcpLayerRetransmitTimeout.resendOf
      split
      · exact Or.inl rfl
      · exact Or.inr rfl

end TcpLayerNoHangs
