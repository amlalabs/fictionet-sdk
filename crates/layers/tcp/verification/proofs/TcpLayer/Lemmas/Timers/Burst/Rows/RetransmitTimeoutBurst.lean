import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Rows.ArmIdleWithFar
import TcpLayer.Lemmas.Timers.Burst.Rows.WaitingRearm
import TcpLayer.Lemmas.Timers.Burst.Rows.RowStops
import TcpLayer.Effect.Conn.ReopenNone
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Alive.UserTimeoutAfterExpiry
import TcpLayer.Effect.Output.BackoffWaitingFirst

/-! # `retransmit_timeout` does not raise a row's burst measure

`retransmit_timeout_burst`: one retransmission timeout leaves the row's burst
measure no higher. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

theorem retransmit_timeout_burst {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (covered : UserTimeoutCovered row now)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hdue : row.incarnation.timers.retransmit.val ≤ now.val ∧
      row.incarnation.timers.retransmit.val < seq.FAR.val)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    Stopped row row' ∨
    (probeAnsBit row' = probeAnsBit row ∧
     row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val ∧
     row'.incarnation.state = row.incarnation.state ∧
     (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
     row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
     timerReached row'.incarnation.timers.idle now ≤ timerReached row.incarnation.timers.idle now ∧
     timerReached row'.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now ∧
     timerReached row'.incarnation.timers.retransmit now = 0 ∧
     1000 ≤ row'.incarnation.rtt.rto.val ∧
     probeWork now row' ≤ probeWork now row ∧
     (row'.incarnation.send.max = row'.incarnation.send.una →
       row'.incarnation.send.next.val ≤ row'.incarnation.send.una.val)) := by
  let before := TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row)
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM
      (TcpLayerRetransmitTimeout.retransmitCancelled row) = ok before :=
    conn.Conn.clear_limited_transmit_eq iR iM eR eM (TcpLayerRetransmitTimeout.retransmitCancelled row)
  have deferred : (before.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred (TcpLayerRetransmitTimeout.retransmitCancelled row)
  have expiry_floor {config : fictionet_core.rtt.TcpConfig} {est afterExpiry : fictionet_core.rtt.Tcp}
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
  have expiry_grows {after : fictionet_core.rtt.Tcp} {syn : Bool}
      (expired : fictionet_core.rtt.Tcp.expire row.rtt_config row.rtt syn = ok after) :
      row.rtt.rto.val ≤ after.rto.val := by
    have run := RttProofs.tcp_expire_spec row.rtt_config row.rtt syn hcfg hbnd
    rw [expired] at run
    have exactRtt : RttProofs.tcp after =
        RttSpec.FiniteTcp.expire ⟨RttProofs.config row.rtt_config, hcfg⟩ (RttProofs.tcp row.rtt) syn := by
      simpa using run
    have clock : row.rtt.rto.val ≤ RttSpec.clockLimit := hbnd.1
    change (RttProofs.tcp row.rtt).rto ≤ (RttProofs.tcp after).rto
    rw [exactRtt, RttFacts.expire_eq]
    dsimp only
    have backoff : (RttProofs.tcp row.rtt).rto ≤
        max (RttProofs.config row.rtt_config).minimum (2 * (RttProofs.tcp row.rtt).rto) := by
      apply le_trans _ (le_max_right _ _)
      rw [Nat.two_mul]
      exact Nat.le_add_right _ _
    cases maximum : (RttProofs.config row.rtt_config).maximum with
    | none => exact le_min clock backoff
    | some cap => exact le_min clock (le_min (hcap cap maximum) backoff)
  have hb1 : ((TcpLayerRetransmitTimeout.advised before).incarnation.cold_mask.val &&&
      conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    show ((TcpLayerRetransmitTimeout.coldMask before).val &&& conn.COLD_DEFERRED.val) = _
    unfold TcpLayerRetransmitTimeout.coldMask
    split
    · exact (or_cold_rx_deferred before.incarnation.cold_mask).trans deferred
    · exact deferred
  have counted (c : conn.Conn B E) : TcpLayerRetransmitTimeout.counted c = c.incarnation.retrans.retransmissions ∨
      TcpLayerRetransmitTimeout.counted c =
        core.num.U8.saturating_add c.incarnation.retrans.retransmissions 1#u8 := (ite_eq_or_eq ..).symm
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now row').mp h with
  | listen clear _ _ synRcvd _ listen =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    have stopped := Stopped.of_listen (row := TcpLayerRetransmitTimeout.advised before) synRcvd listen
    exact .inl ⟨stopped.answers, stopped.timers, stopped.clear, stopped.state⟩
  | close clear _ _ _ _ _ _ _ closeRow =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    have stopped := Stopped.of_close closeRow
    exact .inl ⟨stopped.answers, stopped.timers, stopped.clear, stopped.state⟩
  | waitingFirst clear _ _ waiting backoff =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    rw [TcpEffect.backoff_waiting_first_eq] at backoff
    obtain ⟨estimate, expired, backoff⟩ := bind_ok_inv backoff
    obtain ⟨rto, readRto, backoff⟩ := bind_ok_inv backoff
    let marked : conn.Conn B E := { TcpLayerRetransmitTimeout.advised before with
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil
        (TcpLayerRetransmitTimeout.advised before).send (TcpLayerRetransmitTimeout.synUnacked before)
      incarnation.congestion.recover := before.incarnation.send.una,
      incarnation.cold_mask := TcpEffect.backoffColdMask (TcpLayerRetransmitTimeout.advised before),
      incarnation.send_cold.sack_dups := 0#u8 }
    have hb2 : marked.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val =
        row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val := by
      dsimp only [marked, TcpEffect.backoffColdMask]
      split
      · exact (TcpEffect.cold_clear _).trans hnodef.symm
      · exact hb1
    let deadline := core.num.U64.saturating_add now rto
    let backed : conn.Conn B E :=
      { marked with
        incarnation.rtt := estimate, incarnation.timers.retransmit := deadline,
        incarnation.keep_alive_owed := conn.KeepAlive.No }
    have floor := expiry_floor hcfg hbnd hmin expired
    have positive := rto_ms_pos iR iM eR eM _ rto floor readRto
    have retry := timerReached_sat_add_pos now rto positive
    have grows : row.rtt.rto.val ≤ estimate.rto.val := expiry_grows expired
    have later : (core.num.U64.saturating_add row.incarnation.retrans.una_since (TcpEffect.rtoMs row)).val ≤
        (core.num.U64.saturating_add backed.incarnation.retrans.una_since (TcpEffect.rtoMs backed)).val := by
      rw [core.num.U64.saturating_add_val_eq, core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val,
        TcpEffect.rtoMs_val]
      exact min_le_min le_rfl (Nat.add_le_add_left (min_le_min grows le_rfl) _)
    change (do
      let active ← alive.Conn.idle_on iR iM eR eM backed
      if active then do
        let s1 ← alive.Conn.arm_idle iR iM eR eM backed
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.owe_keep_alive iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1
      else ok backed) = ok row' at backoff
    obtain ⟨active, idleOn, finish⟩ := bind_ok_inv backoff
    cases active with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at finish
      obtain rfl := ok_inj finish
      exact .inr ⟨rfl, hb2, rfl, ⟨rfl, rfl⟩, rfl, le_refl _, le_refl _, retry, floor,
        probeWork_le id id rfl rfl (.inr rfl) later fun _ => le_max_right _ _,
        fun flat => ordered.trans_eq (congrArg UScalar.val flat)⟩
    | true =>
      simp only [↓reduceIte] at finish
      obtain ⟨ko, ackOwed, ackAt, hko, hda, armed⟩ :=
        TcpLayerTopTimersBackoffIdle.backoff_idle_tail iR iM eR eM backed row' now rfl finish
      let marked' : conn.Conn B E :=
        { marked with
          incarnation.ack_owed := ackOwed,
          incarnation.timers := { marked.incarnation.timers with ack := ackAt } }
      have on : row.incarnation.idle = .On := TcpLayerIdleOn.on_of_idle_on iR iM eR eM (row := backed) idleOn
      have back : row.incarnation.send.next.val ≤ row.incarnation.send.una.val :=
        ordered.trans_eq (congrArg UScalar.val waiting)
      have idle := waiting_idle_rearm_owed iR iM eR eM (before := row)
        (row := { marked' with incarnation.rtt := estimate, incarnation.timers.retransmit := deadline })
        covered ⟨rfl, rfl, fun half _ => .inr ⟨hdue, counted before, TcpEffect.resendLeft_false back
          (TcpEffect.backoffColdMask_clear (self := TcpLayerRetransmitTimeout.advised before) half on)⟩⟩
        on rfl grows retry hko armed
      rw [TcpEffect.arm_idle_eq] at armed
      obtain rfl := ok_inj armed
      have ack : timerReached ackAt now ≤ timerReached row.incarnation.timers.ack now := by
        rcases hda.timer_cases with far | same
        · rw [show ackAt = seq.FAR from far, timerReached_far]
          exact Nat.zero_le _
        · rw [show ackAt = row.incarnation.timers.ack from same]
      exact .inr ⟨rfl, hb2, rfl, ⟨rfl, rfl⟩, rfl, idle, ack, retry, floor,
        probeWork_le id id rfl rfl hda.timer_cases later fun _ => le_max_right _ _, fun _ => back⟩
  | @retransmit _ x _ _ _ _ _ un rto _ _ _ _ t clear _ _ outstanding _ _ _ refresh expire _ rtoMs rearm =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨hm_eq, hcm_def⟩ := refresh_cold_mask_spec iR iM eR eM _ x refresh
    have keep {α : Type} (f : conn.Conn B E → α) := congrArg f hm_eq
    have ht_ge : 1000 ≤ _ := expiry_floor
      (config := x.incarnation.rtt_config) (est := x.incarnation.rtt)
      (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd) (by rw [hm_eq]; exact hmin) expire
    have hi5_pos := rto_ms_pos iR iM eR eM _ _ ht_ge rtoMs
    have hretx_zero := timerReached_sat_add_pos now rto hi5_pos
    have apart : x.incarnation.send.max ≠ x.incarnation.send.una :=
      keep (fun y => y.incarnation.send.max ≠ y.incarnation.send.una) ▸ outstanding
    have quiet (c : conn.Conn B E) (same : c.incarnation.send.max = c.incarnation.send.una ↔
        x.incarnation.send.max = x.incarnation.send.una) : probeWork now c ≤ probeWork now row :=
      (probeWork_of_not_probing (TcpEffect.probing_of_max_ne (apart ∘ same.mp))).trans_le (Nat.zero_le _)
    cases rearm with
    | keep _ =>
      exact .inr ⟨keep probeAnsBit, hcm_def.trans hb1,
        keep (fun y => y.incarnation.state),
        ⟨keep (fun y => y.reopen), keep (fun y => y.incarnation.tw_at_far)⟩,
        keep (fun y => y.incarnation.timers.time_wait),
        le_of_eq (keep (fun y => timerReached y.incarnation.timers.idle now)),
        le_of_eq (keep (fun y => timerReached y.incarnation.timers.ack now)),
        hretx_zero, ht_ge, quiet _ Iff.rfl, (absurd · apart)⟩
    | arm resumes arm =>
      have unmarked := TcpEffect.marked_clear
        (row := TcpLayerRetransmitTimeout.rearmed before x t un now rto) (hcm_def.trans (hb1.trans hnodef))
      rw [unmarked, TcpEffect.arm_idle_eq] at arm
      obtain rfl := ok_inj arm
      set r_re := TcpLayerRetransmitTimeout.rearmed
        (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row))
        x t un now rto
      simp only [Bool.and_eq_true] at resumes
      have hho_r : TcpEffect.halfOpenPassive r_re = true := resumes.1
      have hst_re : r_re.incarnation.state = .SynReceived := ((TcpEffect.halfOpenPassive_iff r_re).mp hho_r).1
      have hka_far : TcpEffect.keepAliveAt r_re = seq.FAR := by
        simp only [TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.readyFlag, TcpEffect.eligibleFlag, hst_re]
        split <;> simp
      have hidle_ut : (TcpEffect.idleAt r_re).val = (TcpEffect.userTimeoutAt r_re).val := by
        unfold TcpEffect.idleAt
        rw [hka_far, TcpEffect.lesser_val]
        have hle := TcpLayerTopTimersTickRow.u64_val_le_far (TcpEffect.userTimeoutAt r_re)
        omega
      have on : r_re.incarnation.idle = .On := by
        cases idle : r_re.incarnation.idle with
        | On => rfl
        | Off => exact absurd resumes.2 (by simp [TcpLayerIdleOn.idleOn, idle])
      have hleft : TcpEffect.resendLeft r_re = false := by
        refine TcpEffect.resendLeft_false ?_ (hcm_def.trans (hb1.trans hnodef))
        have hun : x.incarnation.send.una = before.incarnation.send.una := keep (fun y => y.incarnation.send.una)
        have his : x.incarnation.send.iss = before.incarnation.send.iss := keep (fun y => y.incarnation.send.iss)
        change (TcpLayerRetransmitTimeout.nextFrom before x).val ≤ x.incarnation.send.una.val
        unfold TcpLayerRetransmitTimeout.nextFrom
        split
        · rename_i atIss; rw [his, hun, atIss]
        · exact le_refl _
      have grows : row.rtt.rto.val ≤ t.rto.val := expiry_grows (by
        have hr1 : x.incarnation.rtt_config = row.incarnation.rtt_config :=
          congrArg (fun y => y.incarnation.rtt_config) hm_eq
        have hr2 : x.incarnation.rtt = row.incarnation.rtt :=
          congrArg (fun y => y.incarnation.rtt) hm_eq
        change fictionet_core.rtt.Tcp.expire row.incarnation.rtt_config row.incarnation.rtt _ = ok t
        rwa [← hr1, ← hr2])
      have hidle_le : timerReached (TcpEffect.idleAt r_re) now ≤
          timerReached row.incarnation.timers.idle now := by
        unfold timerReached
        split
        · rename_i reached
          have hiss : HasFourTuple r_re.state → r_re.send.iss.val ≤ r_re.send.una.val := by
            change HasFourTuple x.incarnation.state →
              x.incarnation.send.iss.val ≤ x.incarnation.send.una.val
            rw [keep (fun y => y.incarnation.state), keep (fun y => y.incarnation.send.iss),
              keep (fun y => y.incarnation.send.una)]
            exact covered.1
          rw [hidle_ut, TcpLayerTopTimersTickRow.userTimeoutAt_val_eq r_re hiss] at reached
          rw [ite_eq_left (covered.2 (userTimeoutDeadline_after_backoff (before := row) (after := r_re) covered.1
            ⟨keep TcpEffect.userTimeoutReads, keep (fun y => y.incarnation.idle), fun _ _ => .inr ⟨hdue,
              (keep (fun y => y.incarnation.retrans.retransmissions)).symm ▸ counted before, hleft⟩⟩
            on (keep fun y => (y.settings.keep_alive_ms, y.incarnation.probes_unanswered, y.incarnation.idle_timeout_from,
              y.incarnation.keep_alive_from)) grows hretx_zero
            ((TcpEffect.probing_of_max_ne (row := r_re) fun flat => outstanding
                ((keep fun y => y.incarnation.send.max).symm.trans (flat.trans (keep fun y => y.incarnation.send.una)))).trans
              (TcpEffect.probing_of_max_ne outstanding).symm) reached))]
        · exact Nat.zero_le _
      exact .inr ⟨keep probeAnsBit, hcm_def.trans hb1,
        keep (fun y => y.incarnation.state),
        ⟨keep (fun y => y.reopen), keep (fun y => y.incarnation.tw_at_far)⟩,
        keep (fun y => y.incarnation.timers.time_wait),
        hidle_le,
        le_of_eq (keep (fun y => timerReached y.incarnation.timers.ack now)),
        hretx_zero, ht_ge, quiet _ Iff.rfl, (absurd · apart)⟩

end TcpLayerTopTimersBurstRows
