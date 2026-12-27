import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.CloseRfc.EndpointTraceUntimedAndNoPendingAppendTimerClose
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Rfc
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopTimersTickDeferredReceipt: the R2 conditions, the close and the return to LISTEN of a deferred handoff -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond TimerR2CloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due)
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickEcnRfc (ecn_pacing_deadline)
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

section DeferredRfc
variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- Unified R2-close / backoff-threshold equivalence for waiting deferred handoffs:
whenever the R2 threshold is `some r2`, `r2ReachedAtTimeout ... = true ∧ probesAnswered = false`
holds iff `RtoR2Hit row now`. -/
theorem deferred_r2_iff {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = conn.r2SynMs)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt))
    (hretry_le : row.retrans.retry_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    let y := UInt32.ofNat row.send.una.val
    let tr := entries inc.log
    (∃ r2, (thresholds tcpEndpointConfig inc.agreed tr y).2 = some r2 ∧
      r2ReachedAtTimeout inc.agreed tr y now.val r2 = true ∧
      probesAnswered inc.agreed inc.proto = false) ↔
    RtoR2Hit row now := by
  dsimp only
  obtain ⟨heo, hpos, hstall, _, _⟩ :=
    deferred_rtoStallSince_and_count (now := now) hrm hft hntw hiss huna hdef hrec horig htr armed
  obtain ⟨_, hth2⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  obtain ⟨_, _, hcnt⟩ := hrec.retryDeferred hft huna hdef
  obtain ⟨o, ho, hoseq, hotime, hosyn, harmedFacts⟩ := horig.origin_shape hft huna hdef
  obtain ⟨hoprobe, hunaFin⟩ := harmedFacts armed
  have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
  have hpaIff : (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
      probesAnswered inc.agreed inc.proto = true := (hrm.alive_sync hft).2.2.1 hntw
  have hr1Val : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  by_cases hsyn : row.send.una = row.send.iss
  · have hnoAck : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := hsynIff.mpr hsyn
    have hoEq : o = ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, true, none⟩ := by
      cases o; simp only [DeferredSend.mk.injEq] at *; exact ⟨hotime, hoseq, by simpa [hsyn] using hosyn, by simpa [hsyn] using hoprobe⟩
    subst hoEq
    have hread := TcpLayerTopTimersRtoRfc.deferred_syn_r2_readback row tcpEndpointConfig inc.agreed
      (entries inc.log) now hsyn hnoAck ho hpos hunaFin hcnt rfl rfl
    have hnoPa : probesAnswered inc.agreed inc.proto = false := by
      cases hp : probesAnswered inc.agreed inc.proto with
      | false => rfl
      | true => have hpy := (hpaIff.mpr hp).2; rw [hrm.syn_probe_unanswered hft hsyn] at hpy; cases hpy
    rw [hread.1]
    constructor
    · rintro ⟨r2, hr2Eq, hreach, _⟩
      obtain rfl := Option.some.inj hr2Eq
      rw [hread.2, decide_eq_true_eq] at hreach
      change 4 ≤ (rtoExpiryCount row).val ∧ row.retrans.retry_since.val + conn.r2SynMs.val ≤ now.val at hreach
      unfold RtoR2Hit
      simp only [hsyn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hr2s, hr1Val]
      exact ⟨hunaFin, by omega, conn.r2SynMs_lt_far, by omega, fun h => h.1 rfl⟩
    · intro hr2
      unfold RtoR2Hit at hr2
      simp only [hsyn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hr2s, hr1Val] at hr2
      refine ⟨_, rfl, ?_, hnoPa⟩
      rw [hread.2, decide_eq_true_eq]
      change 4 ≤ (rtoExpiryCount row).val ∧ row.retrans.retry_since.val + conn.r2SynMs.val ≤ now.val
      have hcnt4 : 4 ≤ (rtoExpiryCount row).val := by have := hr2.2.1; omega
      have hel : conn.r2SynMs.val ≤ now.val - row.retrans.retry_since.val := hr2.2.2.2.1
      have := conn.r2SynMs_val
      exact ⟨hcnt4, by omega⟩
  · have hzwIff := zeroWindowRegime_iff_window_zero hrm hft hntw hiss (Nat.le_of_eq (congrArg UScalar.val huna)) hsyn
    by_cases hr2Far : row.settings.r2_ms = seq.FAR
    · rw [hth2]; simp only [hsyn, hr2Far, ↓reduceIte]
      constructor
      · rintro ⟨_, h, _, _⟩; cases h
      · intro hr2; unfold RtoR2Hit at hr2
        simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, hr2Far] at hr2
        exact (Nat.lt_irrefl _ hr2.2.2.1).elim
    · have hr2Lt : row.settings.r2_ms.val < seq.FAR.val := (u64_lt_far_iff _).mpr hr2Far
      rw [hth2]; simp only [hsyn, hr2Far, ↓reduceIte]
      by_cases hw0 : row.send.window = 0#u64
      · have hzw : zeroWindowRegime inc.agreed (proj (entries inc.log)) = true := hzwIff.mpr hw0
        cases hpa : row.probe_answered with
        | Yes =>
          have hpaT : probesAnswered inc.agreed inc.proto = true := hpaIff.mp ⟨hw0, hpa⟩
          constructor
          · rintro ⟨_, _, _, hf⟩; rw [hpaT] at hf; cases hf
          · intro hr2; unfold RtoR2Hit at hr2
            exact (hr2.2.2.2.2 ⟨hsyn, hw0, hpa⟩).elim
        | No =>
          have hpaF : probesAnswered inc.agreed inc.proto = false := by
            cases hp : probesAnswered inc.agreed inc.proto with
            | false => rfl
            | true => have hpy := (hpaIff.mpr hp).2; rw [hpa] at hpy; cases hpy
          by_cases hpFar : row.retrans.probe_since = seq.FAR
          · constructor
            · rintro ⟨r2, hr2Eq, hreach, _⟩
              obtain rfl := Option.some.inj hr2Eq
              have hlt : row.send.iss.val < row.send.max.val := by
                have hne : row.send.una.val ≠ row.send.iss.val := fun h => hsyn (UScalar.eq_of_val_eq h)
                rw [← huna]; omega
              have hunaSnd : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val :=
                (hrm.snd_sync hft hlt).2.1
              have hstNone : rtoStallSince inc.agreed (entries inc.log ++ [.timerExpired now.val])
                  (UInt32.ofNat row.send.una.val) = none := by
                rw [← hoseq, rtoStallSince_snoc_timer_of_deferred (entries inc.log) o now.val
                  htr.events_ok heo ho (fun _ _ => hoseq.trans hunaSnd.symm),
                  hoseq, hstall]
                simp [hsyn, hw0, hpFar]
              change reached inc.agreed (entries inc.log ++ [.timerExpired now.val])
                (UInt32.ofNat row.send.una.val) now.val (.timeoutsAndElapsed 4 row.settings.r2_ms.val) = true at hreach
              rw [reached_timeoutsAndElapsed, Bool.and_eq_true] at hreach
              have h2 := hreach.2
              unfold reached at h2; rw [hstNone] at h2; cases h2
            · intro hr2; unfold RtoR2Hit at hr2
              simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, hw0, beq_self_eq_true,
                ↓reduceIte, hpFar] at hr2
              exact (Nat.lt_irrefl _ hr2.1).elim
          · have hpFin : row.retrans.probe_since.val < seq.FAR.val := (u64_lt_far_iff _).mpr hpFar
            have hpLe : row.retrans.probe_since.val ≤ now.val := hprobe_le.resolve_left hpFar
            have hoEq : o = ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, false,
                some row.retrans.probe_since.val⟩ := by
              cases o; simp only [DeferredSend.mk.injEq] at *
              exact ⟨hotime, hoseq, by simpa [hsyn] using hosyn, by simpa [hsyn, hw0, hpFar] using hoprobe⟩
            subst hoEq
            have hread := (TcpLayerTopTimersRtoRfc.deferred_probe_r2_readback row inc.agreed
              (entries inc.log) now row.settings.r2_ms.val hsyn hw0 hzw (by rw [hpa]; intro h; cases h)
              hpaF ho hpos hpFin hcnt).2
            constructor
            · rintro ⟨r2, hr2Eq, hreach, _⟩
              obtain rfl := Option.some.inj hr2Eq
              rw [hread, decide_eq_true_eq] at hreach
              unfold RtoR2Hit
              simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, hw0, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte, hr1Val]
              exact ⟨hpFin, by omega, hr2Lt, by omega, fun h => by rw [hpa] at h; cases h.2.2⟩
            · intro hr2
              unfold RtoR2Hit at hr2
              simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, hw0, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte, hr1Val] at hr2
              refine ⟨.timeoutsAndElapsed 4 row.settings.r2_ms.val, rfl, ?_, hpaF⟩
              rw [hread, decide_eq_true_eq]
              exact ⟨by omega, by omega⟩
      · have hzw : zeroWindowRegime inc.agreed (proj (entries inc.log)) = false := by
          cases hz : zeroWindowRegime inc.agreed inc.proto with
          | false => exact hz
          | true => exact absurd (hzwIff.mp hz) hw0
        have hpaF : probesAnswered inc.agreed inc.proto = false := by
          cases hp : probesAnswered inc.agreed inc.proto with
          | false => rfl
          | true => exact absurd (hpaIff.mpr hp).1 hw0
        have hoEq : o = ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, false, none⟩ := by
          cases o; simp only [DeferredSend.mk.injEq] at *
          exact ⟨hotime, hoseq, by simpa [hsyn] using hosyn, by simpa [hsyn, hw0] using hoprobe⟩
        subst hoEq
        have hread := TcpLayerTopTimersRtoRfc.deferred_data_r2_readback row inc.agreed
          (entries inc.log) now row.settings.r2_ms.val hw0 hzw ho hpos hunaFin hcnt
        constructor
        · rintro ⟨r2, hr2Eq, hreach, _⟩
          obtain rfl := Option.some.inj hr2Eq
          rw [hread, decide_eq_true_eq] at hreach
          unfold RtoR2Hit
          simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, beq_false_of_ne hw0,
            Bool.false_eq_true, ↓reduceIte, hr1Val]
          exact ⟨hunaFin, by omega, hr2Lt, by omega, fun h => hw0 h.2.1⟩
        · intro hr2
          unfold RtoR2Hit at hr2
          simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, beq_false_of_ne hw0,
            Bool.false_eq_true, ↓reduceIte, hr1Val] at hr2
          refine ⟨.timeoutsAndElapsed 4 row.settings.r2_ms.val, rfl, ?_, hpaF⟩
          rw [hread, decide_eq_true_eq]
          exact ⟨by omega, by omega⟩

/-- On a waiting deferred handoff whose stall clock is active (`zeroWindowRegime → o.probe.isSome`),
metadata entries (`.negativeAdvice` or `.report`) preserve `deferredRtoOrigin`,
`earliestRtoPosition`, `rtoStallSince`, `retransmissionTimeouts`, `thresholds`, R1/R2 `reached`,
`userTimeoutExpiredAt`, and `TimerCloseCond`. -/
theorem deferred_r2_cond_snoc_metadata {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (e : Entry M) (o : DeferredSend)
    (heo : earliestOutstanding a (proj tr) = none)
    (ho : deferredRtoOrigin a tr = some o)
    (hprobeSome : zeroWindowRegime a (proj tr) = true → o.probe.isSome = true)
    (hnt : TcpLayerTopTimersUserTimeout.IsNonWireTxRx e)
    (hproj : proj (tr ++ [e]) = proj tr)
    (hnDef : ∀ t' y syn, e ≠ .lowerDeferred t' y syn)
    (hnClose : ∀ t' c, e ≠ .wire (.closed t' c))
    (hnexp : ∀ te, e ≠ .timerExpired te)
    (hnr2 : ∀ t' r, e ≠ .user t' (.setR2 r))
    (hnut : ∀ t' ms, e ≠ .user t' (.setUserTimeout ms))
    (hreact : ∀ i x m, tr[i]? = some (.received x m) →
      rtoAtReaction cfg.rto a (tr ++ [e]) i = rtoAtReaction cfg.rto a tr i) :
    earliestOutstanding a (proj (tr ++ [e])) = none ∧
    deferredRtoOrigin a (tr ++ [e]) = some o ∧
    earliestRtoPosition a (tr ++ [e]) = some o.seq ∧
    (userTimeoutExpiredAt a tr t = false → userTimeoutExpiredAt a (tr ++ [e]) t = false) ∧
    thresholds cfg a (tr ++ [e]) o.seq = thresholds cfg a tr o.seq ∧
    rtoStallSince a (tr ++ [e]) o.seq = rtoStallSince a tr o.seq ∧
    retransmissionTimeouts a (tr ++ [e]) o.seq = retransmissionTimeouts a tr o.seq ∧
    (∀ n, reached a (tr ++ [e]) o.seq t (.timeouts n) = reached a tr o.seq t (.timeouts n)) ∧
    (∀ n ms, reached a ((tr ++ [e]) ++ [.timerExpired t]) o.seq t (.timeoutsAndElapsed n ms) =
      reached a (tr ++ [.timerExpired t]) o.seq t (.timeoutsAndElapsed n ms)) ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      (∀ r2, (thresholds cfg a tr o.seq).2 = some r2 → ∃ n ms, r2 = .timeoutsAndElapsed n ms) →
      TimerCloseCond cfg a tr t kind → TimerCloseCond cfg a (tr ++ [e]) t kind) := by
  have hsnd : sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by rw [hproj]
  have horig : deferredRtoOrigin a (tr ++ [e]) = some o := by
    rw [TcpLayerTopTimersTickCloseR2Rfc.deferredRtoOrigin_snoc_metadata a tr e hnt hnDef hnClose, ho]
  have hpos0 : earliestRtoPosition a tr = some o.seq := by
    unfold earliestRtoPosition; rw [heo, ho]; rfl
  have heo' : earliestOutstanding a (proj (tr ++ [e])) = none := by rw [hproj]; exact heo
  have hpos : earliestRtoPosition a (tr ++ [e]) = some o.seq := by
    unfold earliestRtoPosition; rw [heo', horig]; rfl
  have hr2Eq : r2Now cfg (tr ++ [e]) = r2Now cfg tr := by
    unfold r2Now settingsNow; rw [Settings.read_append]
    cases e with
    | user t' uc => cases uc with | setR2 r => exact absurd rfl (hnr2 t' r) | _ => rfl
    | _ => rfl
  have hut : userTimeoutExpiredAt a tr t = false → userTimeoutExpiredAt a (tr ++ [e]) t = false :=
    TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_snoc_nonTxRx a tr e t hnt (horig.trans ho.symm)
      (by rw [hproj]) (.inr hnexp) hnut
  have hth : thresholds cfg a (tr ++ [e]) o.seq = thresholds cfg a tr o.seq := by
    unfold thresholds; rw [hsnd, hr2Eq, horig, ho]
  have hordVal : ∀ xs : List (Entry M), deferredRtoOrigin a xs = some o →
      ordinaryRtoStallSince a xs o.seq = some o.time := fun xs hxs => by
    simp [ordinaryRtoStallSince, hxs]
  have hstallVal : ∀ xs : List (Entry M), proj xs = proj tr → deferredRtoOrigin a xs = some o →
      rtoStallSince a xs o.seq =
        if zeroWindowRegime a (proj tr) then o.probe else some o.time := fun xs hpx hxs => by
    unfold rtoStallSince
    rw [hpx]
    by_cases hzw : zeroWindowRegime a (proj tr) = true
    · obtain ⟨pt, hpt⟩ := Option.isSome_iff_exists.mp (hprobeSome hzw)
      simp [hzw, rtoProbeSince, hxs, hpt, Option.filter_some, Option.bind_some, Option.some_or]
    · have hzwF : zeroWindowRegime a (proj tr) = false := Bool.eq_false_iff.mpr hzw
      simp [hzwF, hordVal xs hxs]
  have hclock : rtoStallSince a (tr ++ [e]) o.seq = rtoStallSince a tr o.seq := by
    rw [hstallVal _ hproj horig, hstallVal _ rfl ho]
  have hclockExp : rtoStallSince a ((tr ++ [e]) ++ [.timerExpired t]) o.seq =
      rtoStallSince a (tr ++ [.timerExpired t]) o.seq := by
    rw [hstallVal _ (by rw [TcpLayerTopTimersTickRfc.proj_snoc_timerExpired, hproj])
        (by rw [deferredRtoOrigin_snoc_timer, horig]),
      hstallVal _ (TcpLayerTopTimersTickRfc.proj_snoc_timerExpired tr t)
        (by rw [deferredRtoOrigin_snoc_timer, ho])]
  have hqual : rtoCounts a (tr ++ [e]) o.seq = rtoCounts a tr o.seq := by
    unfold rtoCounts; rw [hclock, hproj]
  have htime : retransmissionTimeouts a (tr ++ [e]) o.seq = retransmissionTimeouts a tr o.seq := by
    rw [retransmissionTimeouts_snoc_other a tr o.seq e hnexp hnt.2.1, hpos]; simp
  have htimeExp : retransmissionTimeouts a ((tr ++ [e]) ++ [.timerExpired t]) o.seq =
      retransmissionTimeouts a (tr ++ [.timerExpired t]) o.seq := by
    rw [retransmissionTimeouts_snoc_timeout, retransmissionTimeouts_snoc_timeout, hpos, hpos0,
      hqual, htime]
  have hr1Eq : ∀ n, reached a (tr ++ [e]) o.seq t (.timeouts n) =
      reached a tr o.seq t (.timeouts n) := fun n => by simp [reached, htime]
  have hr2Eq' : ∀ n ms,
      reached a ((tr ++ [e]) ++ [.timerExpired t]) o.seq t (.timeoutsAndElapsed n ms) =
      reached a (tr ++ [.timerExpired t]) o.seq t (.timeoutsAndElapsed n ms) := fun n ms => by
    rw [reached_timeoutsAndElapsed, reached_timeoutsAndElapsed]
    simp only [reached, htimeExp, hclockExp]
  have heceStep :
      (∀ i r m', tr[i]? = some (.received r m') → r.d.action = .process →
        r.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow a (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        (r.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) →
      (∀ i r m', (tr ++ [e])[i]? = some (.received r m') → r.d.action = .process →
        r.seg.header.flags.ece = true → ecnMayMark (proj ((tr ++ [e]).take i)) = true →
        reducedThisWindow a ((tr ++ [e]).take i) = false →
        ∀ c, congestionNow ((tr ++ [e]).take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < (tr ++ [e]).length → ∀ e', (tr ++ [e])[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        (r.t : Rat) + rtoAtReaction cfg.rto a (tr ++ [e]) i ≤ (t : Rat)) := by
    intro hold i r m' hi ha hece hmay hred c hc hcw hno
    have hilt : i < tr.length := by
      have hlen := (List.getElem?_eq_some_iff.mp hi).1
      rw [List.length_append, List.length_singleton] at hlen
      by_contra hge
      have hieq : i = tr.length := by omega
      subst hieq; rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hi
      exact hnt.2.1 r m' (Option.some.inj hi)
    have hi0 : tr[i]? = some (.received r m') := by rwa [List.getElem?_append_left hilt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hred hc
    rw [hreact i r m' hi0]
    exact hold i r m' hi0 ha hece hmay hred c hc hcw (fun j hj1 hj2 e' he' =>
      hno j hj1 (by simp; omega) e' (by rwa [List.getElem?_append_left hj2]))
  refine ⟨heo', horig, hpos, hut, hth, hclock, htime, hr1Eq, hr2Eq', fun kind hkind hr2Shape hcond => ?_⟩
  have hcore :
      TimerR2CloseCond cfg a tr t → TimerR2CloseCond cfg a (tr ++ [e]) t := by
    rintro ⟨hut0, ⟨episode⟩, hece0⟩
    have posEq : episode.sequence = o.seq :=
      Option.some.inj (episode.selected_position.symm.trans hpos0)
    obtain ⟨n, ms, thresholdEq⟩ := hr2Shape episode.threshold
      (by rw [← posEq]; exact episode.selected_threshold)
    refine ⟨hut hut0, ⟨{
      sequence := o.seq, threshold := .timeoutsAndElapsed n ms
      probes_unanswered := by rw [hproj]; exact episode.probes_unanswered
      selected_position := hpos
      selected_threshold := (congrArg Prod.snd hth).trans
        (by simpa only [posEq, thresholdEq] using episode.selected_threshold)
      threshold_reached := (hr2Eq' n ms).trans
        (by simpa only [posEq, thresholdEq] using episode.threshold_reached)
      syn_floor := ?_
    }⟩, heceStep hece0⟩
    intro hawait first hfirst
    rw [hproj] at hawait
    rw [hordVal _ (by rw [deferredRtoOrigin_snoc_timer, horig])] at hfirst
    exact episode.syn_floor hawait first (by
      rw [posEq, hordVal _ (by rw [deferredRtoOrigin_snoc_timer, ho])]
      exact hfirst)
  rcases hkind with rfl | rfl
  · exact ⟨hcore hcond.1, by rw [hproj]; exact hcond.2⟩
  · exact ⟨hcore hcond.1, by rw [hproj]; exact hcond.2⟩

/-- Full RFC trace preservation for the deferred R2 abort close or return-to-LISTEN
prefix (`[.negativeAdvice t]` + optional `[.report t .excessiveRetransmission]` +
`timerCloseEntries t kind`). -/
theorem deferred_r2_prefix_and_close_rfc {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Msg)) (reopened : Bool) (t : Nat) (fresh : Bool)
    (kind : TimerCloseKind) (hkind : kind = .r2Timeout ∨ kind = .r2ToListen)
    (o : DeferredSend)
    (heo : earliestOutstanding a (proj tr) = none)
    (ho : deferredRtoOrigin a tr = some o)
    (hprobeSome : zeroWindowRegime a (proj tr) = true → o.probe.isSome = true)
    (hr2Shape : ∀ r2, (thresholds cfg a tr o.seq).2 = some r2 → ∃ n ms, r2 = .timeoutsAndElapsed n ms)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hno_abort : tr.any Entry.abortCall = false)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t kind)))
    (hcond : TimerCloseCond cfg a tr t kind)
    (hr1 : fresh = true → (thresholds cfg a tr o.seq).1 = .timeouts 3 ∧
      reached a tr o.seq t (.timeouts 3) = true ∧
      probesAnswered a (proj tr) = false) :
    let pre : List (Entry Msg) :=
      Entry.negativeAdvice t :: (if fresh then [Entry.report t .excessiveRetransmission] else [])
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ pre ++ timerCloseEntries t kind) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ pre ++ timerCloseEntries t kind) reopened cookie ∧
    RetransmittedOnExpiry a (tr ++ pre ++ timerCloseEntries t kind) ∧
    ActiveOpenSentOk net a (tr ++ pre ++ timerCloseEntries t kind) := by
  dsimp only
  let tr1 : List (Entry Msg) := tr ++ [Entry.negativeAdvice t]
  have hproj1 : proj tr1 = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  have hval0 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  obtain ⟨htr1, hno1, hbar1⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr reopened t
      .negativeAdvice htr hno ht (fun h => by cases h)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj1]; exact hval0) trivial trivial
  dsimp only [TimerAuxEntry.toEntry] at htr1 hno1 hbar1
  have ht1 : ∀ y ∈ tr1, y.time ≤ t := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact ht y h
    · obtain rfl := List.mem_singleton.mp h; exact le_refl _
  have hntNA : TcpLayerTopTimersUserTimeout.IsNonWireTxRx (Entry.negativeAdvice t : Entry Msg) :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨heo1, ho1, hpos1, _, hth1, _, _, hr1Eq1, _, hcondStep1⟩ :=
    deferred_r2_cond_snoc_metadata cfg a tr t (Entry.negativeAdvice t) o heo ho hprobeSome hntNA hproj1
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun i x m hi => TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction cfg.rto a tr
        (Entry.negativeAdvice t) rfl (List.getElem?_eq_some_iff.mp hi).1)
  have hcond1 : TimerCloseCond cfg a tr1 t kind := hcondStep1 kind hkind hr2Shape hcond
  cases fresh with
  | false =>
    have hnoab1 : tr1.any Entry.abortCall = false := by
      rw [List.any_append, hno_abort]; rfl
    obtain ⟨a1, a2, _, _, _, a6, a7⟩ :=
      endpointTraceUntimed_and_noPending_append_timer_close cfgOf secret net tolPpm cfg a
        tr1 reopened t kind htr1 hno1 ht1 hnoab1
        (by simpa [tr1, List.append_assoc] using hvalid) hcond1
    simpa [tr1, List.append_assoc] using And.intro a1 (And.intro a2 (And.intro a6 a7))
  | true =>
    obtain ⟨hthR1, hyReach, hyPa⟩ := hr1 rfl
    have hproj2 : proj (tr1 ++ [Entry.report t .excessiveRetransmission]) = proj tr1 := by
      rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
    have hr1Cond : TimerAuxCond net cfg a tr1 t .reportR1 :=
      ⟨o.seq, Or.inr hpos1,
        by rw [congrArg Prod.fst hth1, hthR1, hr1Eq1 3]; exact hyReach,
        by rw [hproj1]; exact hyPa⟩
    obtain ⟨htr2, hno2, _⟩ :=
      endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr1 reopened t
        .reportR1 htr1 hno1 ht1 (fun _ => hbar1)
        (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj2, hproj1]; exact hval0) hr1Cond trivial
    dsimp only [TimerAuxEntry.toEntry] at htr2 hno2
    have ht2 : ∀ z ∈ tr1 ++ [Entry.report t .excessiveRetransmission], z.time ≤ t := fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact ht1 z h
      · obtain rfl := List.mem_singleton.mp h; exact le_refl _
    have hntRep : TcpLayerTopTimersUserTimeout.IsNonWireTxRx
        (Entry.report t .excessiveRetransmission : Entry Msg) :=
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ h => by cases h), (fun _ h => by cases h)⟩
    have hreact2 : ∀ i x m, tr1[i]? = some (.received x m) →
        rtoAtReaction cfg.rto a (tr1 ++ [Entry.report t .excessiveRetransmission]) i =
          rtoAtReaction cfg.rto a tr1 i := by
      intro i x m hi
      have hlen := (List.getElem?_eq_some_iff.mp hi).1
      change i < (tr ++ [Entry.negativeAdvice t]).length at hlen
      rw [List.length_append, List.length_singleton] at hlen
      have hilt : i < tr.length := by
        by_contra hge
        have hieq : i = tr.length := by omega
        subst hieq
        change (tr ++ [Entry.negativeAdvice t])[tr.length]? = some (.received x m) at hi
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hi; cases hi
      have hboth := TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction cfg.rto a tr
        (Entry.negativeAdvice t) [Entry.report t .excessiveRetransmission] rfl hilt
      have hadv := TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction cfg.rto a tr
        (Entry.negativeAdvice t) rfl hilt
      simpa [tr1, List.append_assoc] using hboth.trans hadv.symm
    obtain ⟨_, _, _, _, _, _, _, _, _, hcondStep2⟩ :=
      deferred_r2_cond_snoc_metadata cfg a tr1 t (Entry.report t .excessiveRetransmission) o
        heo1 ho1 (by rw [hproj1]; exact hprobeSome) hntRep
        hproj2 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) hreact2
    have hcond2 : TimerCloseCond cfg a (tr1 ++ [Entry.report t .excessiveRetransmission]) t kind :=
      hcondStep2 kind hkind (fun r2 hr2 => hr2Shape r2 ((congrArg Prod.snd hth1).symm.trans hr2)) hcond1
    have hnoab2 : (tr1 ++ [Entry.report t .excessiveRetransmission]).any Entry.abortCall = false := by
      rw [List.any_append, List.any_append, hno_abort]; rfl
    have heq : tr ++ (Entry.negativeAdvice t :: [Entry.report t .excessiveRetransmission]) =
        tr1 ++ [Entry.report t .excessiveRetransmission] := by simp [tr1, List.append_assoc]
    simp only [↓reduceIte] at hvalid ⊢
    obtain ⟨a1, a2, _, _, _, a6, a7⟩ :=
      endpointTraceUntimed_and_noPending_append_timer_close cfgOf secret net tolPpm cfg a
        (tr1 ++ [Entry.report t .excessiveRetransmission]) reopened t kind htr2 hno2 ht2 hnoab2
        (by rw [← heq]; exact hvalid) hcond2
    rw [heq]
    exact ⟨a1, a2, a6, a7⟩

/-- Core R2 condition (without the `relistens` polarity) on a waiting deferred handoff reaching `RtoR2Hit`. -/
private theorem deferred_r2_core_cond {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = conn.r2SynMs)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt))
    (hretry_le : row.retrans.retry_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (unexpired : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hr2 : RtoR2Hit row now)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    TimerR2CloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val := by
  have hece := ecn_pacing_deadline hrm hft hntw ⟨hret, (u64_lt_far_iff _).mpr armed⟩
  obtain ⟨_, hpos, _, _, _⟩ :=
    deferred_rtoStallSince_and_count (now := now) hrm hft hntw hiss huna hdef hrec horig htr armed
  obtain ⟨_, hth2⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  obtain ⟨r2, hr2Th, hr2Reach, hnoPa⟩ :=
    (deferred_r2_iff hrm hft hntw hiss huna hdef hr2s hrec horig htr hretry_le hprobe_le armed).mpr hr2
  have hr2Reach' : reached inc.agreed (entries inc.log ++ [.timerExpired now.val])
      (UInt32.ofNat row.send.una.val) now.val r2 = true := by
    rw [hth2] at hr2Th
    by_cases hsyn : row.send.una = row.send.iss
    · simp only [hsyn, ↓reduceIte, Option.some.injEq] at hr2Th
      subst hr2Th; exact hr2Reach
    · simp only [hsyn, ↓reduceIte] at hr2Th
      by_cases hf : row.settings.r2_ms = seq.FAR
      · simp [hf] at hr2Th
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hr2Th
        subst hr2Th; exact hr2Reach
  refine ⟨unexpired, ⟨{
    sequence := _, threshold := r2, probes_unanswered := hnoPa, selected_position := hpos
    selected_threshold := hr2Th, threshold_reached := hr2Reach', syn_floor := ?_
  }⟩, ?_⟩
  · intro hawait _ _
    have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
    have hsyn : row.send.una = row.send.iss := by
      unfold awaitingSynAck at hawait
      have h2 := (Bool.and_eq_true _ _).mp hawait |>.2
      exact hsynIff.mp (by
        cases hb : (sndState inc.agreed inc.proto).synAcked with
        | false => rfl
        | true => change (!(sndState inc.agreed inc.proto).synAcked) = true at h2; rw [hb] at h2; cases h2)
    have hmax : row.send.max.val = row.send.iss.val := by rw [← huna, hsyn]
    have hnosyn := (hrm.unsent_syn_no_syns hft hmax).1
    have hiss_n := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil
      inc.agreed inc.proto hnosyn
    unfold awaitingSynAck at hawait
    have h1 := (Bool.and_eq_true _ _).mp hawait |>.1
    change (sndState inc.agreed inc.proto).iss.isSome = true at h1
    rw [hiss_n] at h1; cases h1
  · intro i x m hi ha heceF hmay hred c hc hcw hno
    exact hece i x m hi ha heceF hmay hred c hc hcw
      (fun j hj1 hj2 e' he' => by cases e' <;> exact hno j hj1 hj2 _ he')

/-- `TimerCloseCond .r2Timeout` on any waiting deferred handoff reaching `RtoR2Hit`
when the connection does not return to LISTEN. -/
theorem deferred_r2_close_cond {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = conn.r2SynMs)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt))
    (hretry_le : row.retrans.retry_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (unexpired : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hr2 : RtoR2Hit row now)
    (armed : row.timers.retransmit ≠ seq.FAR)
    (hnot_rel : relistens inc.agreed inc.proto = false) :
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2Timeout :=
  ⟨deferred_r2_core_cond hrm hft hntw hiss huna hdef hr2s hrec horig htr hretry_le hprobe_le
    hret unexpired hr2 armed, hnot_rel⟩

/-- `TimerCloseCond .r2ToListen` on a `SYN-RECEIVED` waiting deferred handoff reaching
`RtoR2Hit` whose log returns to LISTEN (`relistens`). -/
theorem deferred_r2ToListen_cond {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynReceived) (hrel : relistens inc.agreed inc.proto = true)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = conn.r2SynMs)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt))
    (hretry_le : row.retrans.retry_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (unexpired : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hr2 : RtoR2Hit row now)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2ToListen := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  exact ⟨deferred_r2_core_cond hrm hft hntw hiss huna hdef hr2s hrec horig htr hretry_le hprobe_le
      hret unexpired hr2 armed, hrel⟩

/-- When `RtoR2Hit` holds on a waiting deferred handoff, the R1 report threshold is
also reached on the pre-expiry trace (since `retransmissions + 1 > 3 → retransmissions ≥ 3`). -/
theorem deferred_r1_of_r2 {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt))
    (hr2 : RtoR2Hit row now) :
    let y := UInt32.ofNat row.send.una.val
    (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = .timeouts 3 ∧
    reached inc.agreed (entries inc.log) y now.val (.timeouts 3) = true ∧
    probesAnswered inc.agreed inc.proto = false := by
  dsimp only
  obtain ⟨_, _, hcnt⟩ := hrec.retryDeferred hft huna hdef
  obtain ⟨hth1, _⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  have hpaIff : (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
      probesAnswered inc.agreed inc.proto = true := (hrm.alive_sync hft).2.2.1 hntw
  have hnoPa : probesAnswered inc.agreed inc.proto = false := by
    cases hp : probesAnswered inc.agreed inc.proto with
    | false => rfl
    | true =>
      have ⟨hw0, hpy⟩ := hpaIff.mpr hp
      by_cases hsyn : row.send.una = row.send.iss
      · rw [hrm.syn_probe_unanswered hft hsyn] at hpy; cases hpy
      · exact (hr2.2.2.2.2 ⟨hsyn, hw0, hpy⟩).elim
  have hge3 : 3 ≤ row.retrans.retransmissions.val := by
    have hgt : 3 < (rtoExpiryCount row).val := by
      have hr1 : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
      rw [← hr1]; exact hr2.2.1
    have hact := rtoExpiryCount_of_eligible row hr2.1 hr2.2.2.2.2
    have hsat := core.num.U8.saturating_add_val_eq row.retrans.retransmissions 1#u8
    have h1 : (1#u8).val = 1 := rfl
    rw [hact, hsat, h1] at hgt
    omega
  have hleCnt : row.retrans.retransmissions.val ≤
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
    rw [hcnt]; exact Nat.min_le_left _ _
  have h3 : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log)
      (UInt32.ofNat row.send.una.val) := hge3.trans hleCnt
  exact ⟨hth1, decide_eq_true h3, hnoPa⟩

/-- Helper: when `RtoR2Hit` holds on a waiting deferred handoff, `o.probe` is `some` whenever
`zeroWindowRegime` holds, and `(thresholds ...).2` always has shape `.timeoutsAndElapsed`. -/
theorem deferred_r2_meta_helpers {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64} {o : DeferredSend}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (horig : DeferredOriginFacts row inc)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt))
    (ho : deferredRtoOrigin inc.agreed (entries inc.log) = some o)
    (hr2 : RtoR2Hit row now)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    o.seq = UInt32.ofNat row.send.una.val ∧
    (zeroWindowRegime inc.agreed inc.proto = true → o.probe.isSome = true) ∧
    (∀ r2, (thresholds tcpEndpointConfig inc.agreed (entries inc.log) o.seq).2 = some r2 →
      ∃ n ms, r2 = .timeoutsAndElapsed n ms) := by
  obtain ⟨o', ho', hoseq, _, _, harmedFacts⟩ := horig.origin_shape hft huna hdef
  have hoprobe := (harmedFacts armed).1
  obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
  obtain ⟨_, hth2⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  refine ⟨hoseq, ?_, ?_⟩
  · intro hzw
    have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
    have hnotSyn : row.send.una ≠ row.send.iss := by
      intro hs
      unfold zeroWindowRegime at hzw
      rw [hsynIff.mpr hs] at hzw; cases hzw
    have hw0 : row.send.window = 0#u64 :=
      (zeroWindowRegime_iff_window_zero hrm hft hntw hiss (Nat.le_of_eq (congrArg UScalar.val huna)) hnotSyn).mp hzw
    have hpFin : row.retrans.probe_since.val < seq.FAR.val := by
      have h1 := hr2.1
      simpa [hnotSyn, hw0] using h1
    have hpNe : row.retrans.probe_since ≠ seq.FAR := (u64_lt_far_iff _).mp hpFin
    rw [hoprobe]
    simp [hnotSyn, hw0, hpNe]
  · intro r2 hr2Th
    rw [hoseq, hth2] at hr2Th
    by_cases hsyn : row.send.una = row.send.iss
    · simp only [hsyn, ↓reduceIte, Option.some.injEq] at hr2Th
      exact ⟨4, _, hr2Th.symm⟩
    · simp only [hsyn, ↓reduceIte] at hr2Th
      by_cases hf : row.settings.r2_ms = seq.FAR
      · simp [hf] at hr2Th
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hr2Th
        exact ⟨4, row.settings.r2_ms.val, hr2Th.symm⟩

end DeferredRfc

#print axioms deferred_r2_iff

#print axioms deferred_r2_cond_snoc_metadata

#print axioms deferred_r2_prefix_and_close_rfc

#print axioms deferred_r2_close_cond

#print axioms deferred_r2ToListen_cond

#print axioms deferred_r1_of_r2

end TcpLayerTopTimersTickDeferredReceipt
