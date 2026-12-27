import TcpLayer.Lemmas.NoHangs.Prepare.Tick.RtoParts

/-! # The idle tail of a backoff with nothing outstanding

`backoff_idle_weight`: `backoff_waiting_first` arms the retransmission timer
one RTO on (8 less) and may owe a keep-alive and an ACK (2 more each); the
idle timer it rearms is reached only if it was. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopTimersBurstSent (timerReached_sat_add_pos)

set_option autoImplicit false

namespace TcpLayerNoHangs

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
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (covered : UserTimeoutCovered row now)
    (hreach : reachedAt row.incarnation.timers.retransmit now.val = 1)
    (waiting : (rtoC row).incarnation.send.max = (rtoC row).incarnation.send.una)
    (expired : fictionet_core.rtt.Tcp.expire (rtoBase row).incarnation.rtt_config
      (rtoBase row).incarnation.rtt syn = ok t)
    (rtoRun : conn.Conn.rto_ms iR iM eR eM (TcpEffect.backoffPreRto (rtoBase row) syn t) = ok rto)
    (idleOn : alive.Conn.idle_on iR iM eR eM (TcpEffect.backoffArmed (rtoBase row) now syn t rto) = ok true)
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
    incarnation.congestion.recover := (rtoBase row).incarnation.send.una
    incarnation.cold_mask := TcpEffect.backoffColdMask (rtoBase row)
    incarnation.send_cold.sack_dups := 0#u8 }
  have grows : row.rtt.rto.val ≤ t.rto.val := rto_expiry_grows hcfg hbnd hcap expired
  have due : row.incarnation.timers.retransmit.val < seq.FAR.val ∧ row.incarnation.timers.retransmit.val ≤ now.val := by
    by_contra early
    rw [reachedAt, ite_eq_right early] at hreach
    exact Nat.zero_ne_one hreach
  have idle := waiting_idle_rearm_owed iR iM eR eM (before := row)
    (row := { marked with
      incarnation.rtt := t, incarnation.ack_owed := ackOwed
      incarnation.timers := { marked.incarnation.timers with
        ack := ackAt, retransmit := core.num.U64.saturating_add now rto } })
    covered ⟨rfl, rfl, fun half on => .inr ⟨due.symm, (ite_eq_or_eq ..).symm, TcpEffect.resendLeft_false
      (ordered.trans_eq (congrArg UScalar.val waiting))
      (TcpEffect.backoffColdMask_clear (self := rtoBase row) half on)⟩⟩
    (TcpLayerIdleOn.on_of_idle_on iR iM eR eM (row := TcpEffect.backoffArmed (rtoBase row) now syn t rto) idleOn)
    rfl grows (timerReached_sat_add_pos now _ pos) hko armed
  have ackCases := hda.timer_cases
  rw [TcpEffect.arm_idle_eq] at armed
  obtain rfl := ok_inj armed
  refine ⟨?_, fun hs => hs.of_same rfl rfl rfl (Or.inl rfl)⟩
  refine weight_le_retx_drop rfl rfl rfl (le_refl _) (le_refl _) idle ?_ retry hreach ?_
  · show reachedAt ackAt now.val ≤ _
    rcases ackCases with hfar | hsame
    · have : ackAt = seq.FAR := hfar
      rw [this, reachedAt_far]; exact Nat.zero_le _
    · have : ackAt = row.incarnation.timers.ack := hsame
      rw [this]
  · refine le_trans (fpBody_backoff_le (row := row) rfl rfl rfl rfl rfl rfl rfl retry) ?_
    omega

/-- **A timeout with nothing outstanding does not raise a row's weight.** -/
theorem rto_waiting_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (covered : UserTimeoutCovered row now)
    (hreach : reachedAt row.incarnation.timers.retransmit now.val = 1)
    (waiting : (rtoC row).incarnation.send.max = (rtoC row).incarnation.send.una)
    (backoff : output.Conn.backoff_waiting_first iR iM eR eM (rtoBase row) now
      (TcpLayerRetransmitTimeout.synUnacked (rtoC row)) = ok row') :
    rowWeight now.val row' ≤ rowWeight now.val row ∧ (SeatReady row → SeatReady row') := by
  have run := TcpEffect.backoff_waiting_first_to_run iR iM eR eM backoff
  cases run with
  | idle_off expired rtoRun _ =>
    have floor := rto_expiry_floor hcfg hbnd hmin expired
    have pos := rto_ms_pos iR iM eR eM _ _ floor rtoRun
    have hretx := reachedAt_sat_add_pos now _ pos
    refine ⟨?_, fun hs => hs.of_same rfl rfl rfl (Or.inl rfl)⟩
    refine weight_le_retx_drop rfl rfl rfl (le_refl _) (le_refl _) (le_refl _) (le_refl _) hretx
      hreach ?_
    refine le_trans (fpBody_backoff_le (row := row) rfl rfl rfl rfl rfl rfl rfl hretx) ?_
    omega
  | idle_quiet expired rtoRun idleOn arm1 kaNot =>
    refine backoff_idle_weight iR iM eR eM now row _ hcfg hbnd hmin hcap ordered covered hreach waiting expired
      rtoRun idleOn ?_
    rw [arm1, bind_ok, kaNot, bind_ok]
    rfl
  | idle_keep_alive expired rtoRun idleOn arm1 kaDue kaOk arm2 =>
    refine backoff_idle_weight iR iM eR eM now row _ hcfg hbnd hmin hcap ordered covered hreach waiting expired
      rtoRun idleOn ?_
    rw [arm1, bind_ok, kaDue, bind_ok]
    simp only [↓reduceIte, kaOk, bind_ok, arm2]

end TcpLayerNoHangs
