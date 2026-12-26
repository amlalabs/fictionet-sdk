import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc.Spec
import TcpLayer.Lemmas.Timers.Tick.Row.PutOffEnd

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersUserTimeout (userTimeoutExpiredAt_eq_true_of
  userTimeoutExpiredAt_eq_false_of_none_timeout
  userTimeoutExpiredAt_eq_false_of_none_outstanding
  userTimeoutExpiredAt_eq_false_of_probes_answered
  userTimeoutExpiredAt_eq_false_of_half_open_zero
  userTimeoutExpiredAt_eq_false_of_lt)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow


open IdleDueTrueRfcInternal
open TcpLayerTopTimersTickCalmIdle (IdleRearmed)

/-- When `idle_due` returns `closed = false` (so `user_timeout_at` was not reached),
`userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false` (provided
`now < FAR` or `outstanding_since + user_timeout_ms ≠ FAR`). -/
theorem userTimeoutExpiredAt_eq_false_of_not_reached {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.incarnation.state)
    (hnot_tw : row.incarnation.state ≠ conn.State.TimeWait)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hdiff : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hidle_off : row.incarnation.idle = conn.Idle.Off ↔
      (row.settings.keep_alive_ms = seq.FAR ∧ row.settings.user_timeout_ms = seq.FAR))
    (hut_exact : row.incarnation.idle = conn.Idle.On → row.incarnation.user_timeout_at.val = userTimeoutDeadline row)
    (hout_sync : row.incarnation.idle = conn.Idle.On → row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.outstanding_since = row.incarnation.retrans.una_since)
    (hnr : ¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val))
    (hfar_guard : now = seq.FAR → row.settings.user_timeout_ms ≠ seq.FAR →
      row.incarnation.send.una.val < row.incarnation.send.max.val →
      ¬ (TcpEffect.halfOpenPassive row = true ∧ row.incarnation.retrans.retransmissions = 0#u8) →
      row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val ≠ seq.FAR.val)
    (hrel_ho : TcpEffect.halfOpenPassive row = true → relistens inc.agreed inc.proto = true)
    (hcnt_zero : TcpEffect.halfOpenPassive row = true →
      row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.retrans.retransmissions = 0#u8 →
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.incarnation.send.una.val) = 0)
    (hrto_due : TcpEffect.halfOpenPassive row = true →
      row.incarnation.retrans.retransmissions ≠ 0#u8 →
      TcpEffect.resendLeft row = false →
      now.val < row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val ∨
        (TcpEffect.resendUntil row).val ≤ now.val ∧ (TcpEffect.resendUntil row).val < seq.FAR.val) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false := by
  by_cases hms : row.settings.user_timeout_ms = seq.FAR
  · apply userTimeoutExpiredAt_eq_false_of_none_timeout
    have hset := hrm.settings_sync.2.2.2.1
    rw [show row.user_timeout_ms = seq.FAR from hms] at hset; simpa using hset
  by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
  · by_cases hpa : probesAnswered inc.agreed inc.proto = true
    · exact userTimeoutExpiredAt_eq_false_of_probes_answered _ _ _ hpa
    · have hpa_f : probesAnswered inc.agreed inc.proto = false := by
        cases h' : probesAnswered inc.agreed inc.proto <;> simp_all
      have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
      simp only [hmax, ↓reduceIte] at heo
      by_cases hfirst : TcpEffect.halfOpenPassive row = true ∧
          row.incarnation.retrans.retransmissions = 0#u8
      · exact userTimeoutExpiredAt_eq_false_of_half_open_zero inc.agreed (entries inc.log) now.val
          (UInt32.ofNat row.incarnation.send.una.val) heo (hrel_ho hfirst.1)
          (hcnt_zero hfirst.1 hmax hfirst.2)
      have hidle_on : row.incarnation.idle = conn.Idle.On := by
        cases ho : row.incarnation.idle with
        | On => rfl
        | Off => exact absurd (hidle_off.mp ho).2 hms
      have hnot_zw : ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes) := by
        intro hzw
        have := ((hrm.alive_sync hft).2.2.1 hnot_tw).mp hzw
        rw [hpa_f] at this; cases this
      have hut_min_nr : ¬ (min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val ≤ now.val ∧
          min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val < seq.FAR.val) := by
        have hut_val : row.incarnation.user_timeout_at.val =
            if TcpEffect.halfOpenPassive row = true then
              if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR.val
              else if TcpEffect.resendLeft row then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
                else max (min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val)
                  (TcpEffect.resendUntil row).val
            else min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val := by
          rw [hut_exact hidle_on, userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
          cases hpa' : row.incarnation.probe_answered with
          | Yes =>
            have hw : row.incarnation.send.window ≠ 0#u64 := fun h => hnot_zw ⟨h, hpa'⟩
            simp only [hms, hmax, hw, false_and, ↓reduceIte]
          | No =>
            simp only [hms, hmax, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
        by_cases hho : TcpEffect.halfOpenPassive row = true
        · have hnz : row.incarnation.retrans.retransmissions ≠ 0#u8 := fun hz => hfirst ⟨hho, hz⟩
          simp only [hho, hnz, ↓reduceIte] at hut_val
          cases hleft : TcpEffect.resendLeft row with
          | true =>
            simp only [hleft, ↓reduceIte] at hut_val
            rwa [hut_val] at hnr
          | false =>
            simp only [hleft, Bool.false_eq_true, ↓reduceIte] at hut_val
            rw [hut_val] at hnr
            intro ⟨hle, hlt⟩
            rcases hrto_due hho hnz hleft with early | hrto
            · omega
            · exact hnr ⟨max_le hle hrto.1, max_lt hlt hrto.2⟩
        · simp only [hho, ↓reduceIte] at hut_val
          rwa [hut_val] at hnr
      have hlt : now.val < row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val := by
        have hnow_le : now.val ≤ seq.FAR.val := u64_val_le_far now
        by_cases hlt_far : row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val < seq.FAR.val
        · omega
        · by_cases hnow_eq : now = seq.FAR
          · have hneq := hfar_guard hnow_eq hms hmax hfirst
            omega
          · have hnow_lt : now.val < seq.FAR.val := by
              have : now.val ≠ seq.FAR.val := fun h => hnow_eq (UScalar.eq_of_val_eq h)
              omega
            omega
      have hset := hrm.settings_sync.2.2.2.1
      simp only [conn.Conn.user_timeout_ms, hms, ↓reduceIte] at hset
      have hst := (hrm.retrans_sync hft hmax).1
      have hos := hout_sync hidle_on hmax
      rw [← hos] at hst
      exact userTimeoutExpiredAt_eq_false_of_lt inc.agreed (entries inc.log) now.val
        row.settings.user_timeout_ms.val row.incarnation.outstanding_since.val (UInt32.ofNat row.incarnation.send.una.val)
        hset heo hst hlt
  · apply userTimeoutExpiredAt_eq_false_of_none_outstanding
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    exact heo

/-- When `idle_due` returns `closed = true`, both `CloseOk` and `TimerCloseCond`
hold for `.idleUserTimeout` (if `una < max`) or `.idleKeepAlive` (if `una = max`).
The row may still hold a resend the layer below put off: `PutOffEnd` has such logs. -/
theorem idle_due_true_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hidle_on : row.incarnation.idle = conn.Idle.On)
    (hut_le : row.incarnation.user_timeout_at.val ≤ now.val)
    (hut_lt : row.incarnation.user_timeout_at.val < seq.FAR.val)
    (hut_eq : row.incarnation.user_timeout_at.val = userTimeoutDeadline row)
    (hms_ne : row.settings.user_timeout_ms ≠ seq.FAR)
    (hft : HasFourTuple row.incarnation.state)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hdiff : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hnot_tw : row.incarnation.state ≠ conn.State.TimeWait)
    (hout_sync : row.incarnation.idle = conn.Idle.On → row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.outstanding_since = row.incarnation.retrans.una_since)
    (hsyn_no_pa : row.incarnation.send.una = row.incarnation.send.iss → probesAnswered inc.agreed inc.proto = false)
    (hrel_ho : relistens inc.agreed inc.proto = true → TcpEffect.halfOpenPassive row = true)
    (hcnt_pos : TcpEffect.halfOpenPassive row = true →
      row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.retrans.retransmissions ≠ 0#u8 →
      0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.incarnation.send.una.val)) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val
      (if row.incarnation.send.una.val < row.incarnation.send.max.val
       then TimerCloseKind.idleUserTimeout else TimerCloseKind.idleKeepAlive) := by
  have htw_f : timeWait inc.agreed inc.proto = false := by
    have hst := (hrm.state_sync hft).1
    cases hs : row.incarnation.state <;> simp [hs, HasFourTuple] at hft hnot_tw hst <;> exact hst
  refine ⟨htw_f, ?_⟩
  have hut_dl : userTimeoutDeadline row < seq.FAR.val := by rw [← hut_eq]; exact hut_lt
  rw [userTimeoutDeadline_of_hasFourTuple row hft hnot_tw] at hut_dl
  simp only [hms_ne, ↓reduceIte] at hut_dl
  have hnz_cond : ¬ (row.incarnation.send.window = 0#u64 ∧
      row.incarnation.probe_answered = conn.Answered.Yes ∧
      (row.incarnation.send.una == row.incarnation.send.iss) = false) := by
    rintro ⟨hw, hp, hne⟩; simp only [hw, hp, hne, and_self, ↓reduceIte] at hut_dl; omega
  have hut_body : userTimeoutDeadline row =
      (if row.incarnation.send.una.val < row.incarnation.send.max.val then
        if TcpEffect.halfOpenPassive row = true then
          if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR.val
          else if TcpEffect.resendLeft row then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
            else max (min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val)
              (TcpEffect.resendUntil row).val
        else min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
          (min (row.incarnation.keep_alive_from.val + TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val)
      else seq.FAR.val) := by
    rw [userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
    simp only [hms_ne, ↓reduceIte]
    cases hpa' : row.incarnation.probe_answered with
    | No => simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte]
    | Yes =>
      dsimp only
      split
      · rename_i h
        exact absurd ⟨h.1, hpa', h.2.2⟩ hnz_cond
      · rfl
  replace hut_dl : (if row.incarnation.send.una.val < row.incarnation.send.max.val then
        if TcpEffect.halfOpenPassive row = true then
          if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR.val
          else if TcpEffect.resendLeft row then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
            else max (min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val)
              (TcpEffect.resendUntil row).val
        else min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
          (min (row.incarnation.keep_alive_from.val + TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val)
      else seq.FAR.val) < seq.FAR.val := by
    rw [← hut_body, ← hut_eq]; exact hut_lt
  by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
  · simp only [hmax, ↓reduceIte] at hut_dl ⊢
    have hpa_f : probesAnswered inc.agreed inc.proto = false := by
      by_cases hsyn : row.incarnation.send.una = row.incarnation.send.iss
      · exact hsyn_no_pa hsyn
      · cases hpa : probesAnswered inc.agreed inc.proto with
        | false => rfl
        | true =>
          obtain ⟨hw, hp⟩ := ((hrm.alive_sync hft).2.2.1 hnot_tw).mpr hpa
          have hsyn_f : (row.incarnation.send.una == row.incarnation.send.iss) = false := by
            simp [beq_eq_false_iff_ne, hsyn]
          exact absurd ⟨hw, hp, hsyn_f⟩ hnz_cond
    have hset := hrm.settings_sync.2.2.2.1
    simp only [conn.Conn.user_timeout_ms, hms_ne, ↓reduceIte] at hset
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    have hst := (hrm.retrans_sync hft hmax).1
    have hos := hout_sync hidle_on hmax
    rw [← hos] at hst
    have hho_and_le :
        (relistens inc.agreed inc.proto = false ∨
          0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.incarnation.send.una.val)) ∧
        row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val ≤ now.val := by
      by_cases hho : TcpEffect.halfOpenPassive row = true
      · simp only [hho, ↓reduceIte] at hut_dl
        have hnz : row.incarnation.retrans.retransmissions ≠ 0#u8 := by
          intro hz; simp only [hz, ↓reduceIte] at hut_dl; omega
        have hut_val : row.incarnation.user_timeout_at.val =
            if TcpEffect.resendLeft row then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
              else max (min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val)
                (TcpEffect.resendUntil row).val := by
          rw [hut_eq, hut_body]
          simp only [hmax, hho, hnz, ↓reduceIte]
        have hmin_ge : min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val ≤
            row.incarnation.user_timeout_at.val := by
          rw [hut_val]
          split
          · exact le_refl _
          · exact Nat.le_max_left _ _
        have hmin_lt : min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val < seq.FAR.val := by
          omega
        have hmin_le : min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val ≤ now.val := by
          omega
        exact ⟨Or.inr (hcnt_pos hho hmax hnz), by omega⟩
      · have hrel_f : relistens inc.agreed inc.proto = false := by
          cases hrel : relistens inc.agreed inc.proto with
          | false => rfl
          | true => exact absurd (hrel_ho hrel) hho
        have hut_val : row.incarnation.user_timeout_at.val =
            min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val := by
          rw [hut_eq, hut_body]
          simp only [hmax, hho, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inl hrel_f, by omega⟩
    exact userTimeoutExpiredAt_eq_true_of inc.agreed (entries inc.log) now.val
      row.settings.user_timeout_ms.val row.incarnation.outstanding_since.val (UInt32.ofNat row.incarnation.send.una.val)
      hpa_f hset heo hho_and_le.1 hst hho_and_le.2
  · simp only [hmax, ↓reduceIte] at hut_dl ⊢
    have hka2 : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val := by
      by_contra hc; simp only [hc, ↓reduceIte] at hut_dl; omega
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    have hka_on : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true := by
      have hset := hrm.settings_sync.2.2.2.2.1
      rw [hset]; simp [conn.Conn.keep_alive_ms, hka2.1]
    have hprobes : 2 ≤ keepAlivesUnanswered inc.agreed inc.proto := by
      have hcounts := (hrm.alive_sync hft).1
      simp only [conn.Conn.probes_unanswered] at hcounts
      omega
    refine ⟨heo, hka_on, hprobes, ?_⟩
    intro tk htk
    have htk_le : tk ≤ row.incarnation.keep_alive_from.val :=
      ((hrm.alive_sync hft).2.1 hidle_on).2.2 tk htk
    have hrto_le : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
        (row.incarnation.rtt.rto.val : Rat) := (hrm.rto_sync hft).1
    have hby_rto : min (row.incarnation.keep_alive_from.val + TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val ≤
        row.incarnation.user_timeout_at.val := by
      rw [hut_eq, hut_body]
      simp only [hmax, hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact le_max_right _ _
    have passed := fullMs_reached (hby_rto.trans hut_le) (hby_rto.trans_lt hut_lt)
    have hsum_le : row.incarnation.keep_alive_from.val + row.incarnation.rtt.rto.val ≤ now.val := by omega
    have hnat_rat : ((tk : Rat) + (row.incarnation.rtt.rto.val : Rat)) ≤ (now.val : Rat) := by
      exact_mod_cast (show tk + row.incarnation.rtt.rto.val ≤ now.val by omega)
    linarith

#print axioms close_row_spec
#print axioms arm_idle_notBefore
#print axioms idle_due_spec
#print axioms userTimeoutExpiredAt_eq_false_of_not_reached
#print axioms idle_due_true_rfc

/-- When `KeepAliveAbortDue row now` closes the row, the RFC predicates needed by
`AbortCloseOk` (7th disjunct), `ValidTraceUntimed`, and `UserTimeoutOk` hold on
`entries inc.log`. -/
theorem keep_alive_abort_due_true_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hka_due : KeepAliveAbortDue row now)
    (hidle_on : row.incarnation.idle = conn.Idle.On)
    (hka_eq : row.incarnation.keep_alive_at.val = keepAliveDeadline row)
    (helig : TcpEffect.KeepAliveEligible row.incarnation.state)
    (hft : HasFourTuple row.incarnation.state)
    (hntw : row.incarnation.state ≠ conn.State.TimeWait)
    (hms : row.settings.keep_alive_ms ≠ seq.FAR)
    (hmax : row.incarnation.send.max = row.incarnation.send.una)
    (howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hdiff : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hprobes_min : 2 ≤ row.settings.keep_alive_probes.val)
    (hrto_far : row.incarnation.rtt.rto.val ≤ seq.FAR.val) :
    let q := entries inc.log
    earliestOutstanding inc.agreed (proj q) = none ∧
    (keepAliveNow tcpEndpointConfig q).1 = true ∧
    userTimeoutNow q = none ∧
    2 ≤ keepAlivesUnanswered inc.agreed (proj q) ∧
    (∀ tk, lastKeepAliveTime inc.agreed (proj q) = some tk →
      (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed q).rto ≤ (now.val : Rat)) ∧
    abortMayRst inc.agreed (proj q) = true ∧
    lastAck inc.agreed (proj q) = false ∧
    timeWait inc.agreed (proj q) = false ∧
    userTimeoutExpiredAt inc.agreed q now.val = false := by
  intro q
  have heo : earliestOutstanding inc.agreed (proj q) = none := by
    have h0 := earliestOutstanding_of_row hrm hft hiss huna hdiff
    have hnlt : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := by rw [hmax]; exact Nat.lt_irrefl _
    simp only [hnlt, ↓reduceIte] at h0
    exact h0
  have hka_on : (keepAliveNow tcpEndpointConfig q).1 = true := by
    rw [hrm.settings_sync.2.2.2.2.1]
    exact bne_iff_ne.mpr hms
  have hut_none : userTimeoutNow q = none := by
    rw [hrm.settings_sync.2.2.2.1]
    simp [conn.Conn.user_timeout_ms, hka_due.2.2.1]
  have hprobes : 2 ≤ keepAlivesUnanswered inc.agreed (proj q) := by
    have h1 := (hrm.alive_sync hft).1
    have h2 := hka_due.2.2.2
    change row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val at h2
    change row.incarnation.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed inc.proto at h1
    change 2 ≤ keepAlivesUnanswered inc.agreed inc.proto
    omega
  have hrto_elapsed : ∀ tk, lastKeepAliveTime inc.agreed (proj q) = some tk →
      (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed q).rto ≤ (now.val : Rat) := by
    intro tk htk
    have htk_eq := ((hrm.alive_sync hft).2.2.2.1 hntw) tk htk
    have htk_le : tk ≤ row.incarnation.keep_alive_from.val :=
      ((hrm.alive_sync hft).2.1 hidle_on).2.2 tk htk
    have hrto_le : (rtoAfter tcpEndpointConfig.rto inc.agreed q).rto ≤
        (row.incarnation.rtt.rto.val : Rat) := (hrm.rto_sync hft).1
    have hpu_pos : 0 < row.incarnation.probes_unanswered.val := by
      have h2 := hka_due.2.2.2; omega
    have hdl_eq := keepAliveDeadline_of_eligible row
      (by rcases helig with h | h | h <;> simp [h]) hms hmax howed
    have hlka_ne : row.incarnation.last_keep_alive ≠ seq.FAR := by
      intro heq
      have hfar_le : seq.FAR.val ≤ row.incarnation.keep_alive_from.val := by
        rw [← heq, htk_eq]; exact htk_le
      simp only [hdl_eq, heq, ↓reduceIte, hpu_pos] at hka_eq
      have hlt := hka_due.2.1
      rw [hka_eq] at hlt
      exact absurd ((Nat.le_add_right _ _).trans_lt (fullMs_reached le_rfl (max_lt_iff.mp hlt).2).2)
        (Nat.not_lt.mpr hfar_le)
    have hby_rto : min (row.incarnation.last_keep_alive.val + TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val))
        seq.FAR.val ≤ row.incarnation.keep_alive_at.val := by
      simp only [hdl_eq, hlka_ne, ↓reduceIte] at hka_eq
      rw [hka_eq]
      exact le_max_right _ _
    rw [Nat.min_eq_left hrto_far] at hby_rto
    have hlt := hka_due.2.1
    have hle := hka_due.1
    have hsum_le : tk + row.incarnation.rtt.rto.val ≤ now.val := by
      rw [← htk_eq]
      exact (fullMs_reached (hby_rto.trans hle) (hby_rto.trans_lt hlt)).1
    have hnat_rat : ((tk : Rat) + (row.incarnation.rtt.rto.val : Rat)) ≤ (now.val : Rat) := by
      exact_mod_cast hsum_le
    linarith
  have hcl : closing inc.agreed inc.proto = false := by
    have h1 := (hrm.state_sync hft).2.1
    rcases helig with h | h | h <;> simpa [conn.Conn.state, h] using h1.symm
  have hla0 : lastAck inc.agreed inc.proto = false := by
    have h1 := (hrm.state_sync hft).2.2.1
    rcases helig with h | h | h <;> simpa [conn.Conn.state, h] using h1.symm
  have htw0 : timeWait inc.agreed inc.proto = false := by
    have h1 := (hrm.state_sync hft).1
    rcases helig with h | h | h <;> simpa [conn.Conn.state, h] using h1.symm
  have hsync0 : synced inc.agreed inc.proto = true := by
    have hph := hrm.phase_eq
    have hrp : rowPhase row = .synchronized := by
      rcases helig with h | h | h <;> simp [rowPhase, h]
    unfold synced
    rw [hph, hrp]
  have habMay : abortMayRst inc.agreed (proj q) = true := by
    unfold abortMayRst
    change (synced inc.agreed inc.proto && !closing inc.agreed inc.proto && !lastAck inc.agreed inc.proto &&
      !timeWait inc.agreed inc.proto) = true
    simp [hsync0, hcl, hla0, htw0]
  have hut_false : userTimeoutExpiredAt inc.agreed q now.val = false := by
    exact userTimeoutExpiredAt_eq_false_of_none_timeout inc.agreed q now.val hut_none
  exact ⟨heo, hka_on, hut_none, hprobes, hrto_elapsed, habMay, hla0, htw0, hut_false⟩

theorem not_keepAliveAbortDue_of_ut_ne_far {B E : Type} {row : conn.Conn B E} {now : U64}
    (hne : row.settings.user_timeout_ms ≠ seq.FAR) : ¬ KeepAliveAbortDue row now :=
  fun h => hne h.2.2.1

theorem not_keepAliveAbortDue_of_not_eligible {B E : Type} {row : conn.Conn B E} {now : U64}
    (hnot : ¬ TcpEffect.KeepAliveEligible row.incarnation.state)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row)) :
    ¬ KeepAliveAbortDue row now :=
  fun h => hnot (keepAliveAbortRow_info row now h hidle_exact).2.2.1

theorem not_keepAliveAbortDue_of_slot_not_eligible
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hNB : NotBeforeInv deviceMtu mem laws s cs l) (hslot : SlotSome mem s slot row)
    (hnot : ¬ TcpEffect.KeepAliveEligible row.incarnation.state) :
    ¬ KeepAliveAbortDue row now := by
  obtain ⟨hmin, _, hoff, hon, _⟩ := hNB.idle_deadlines_exact slot row hslot
  exact not_keepAliveAbortDue_of_not_eligible hnot
    ⟨hmin, fun h => ⟨(hoff h).1, (hoff h).2.1⟩, hon⟩

theorem not_keepAliveAbortDue_of_una_lt_max {B E : Type} {row : conn.Conn B E} {now : U64}
    (hlt : row.incarnation.send.una.val < row.incarnation.send.max.val)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row)) :
    ¬ KeepAliveAbortDue row now := by
  intro h
  have hmax := (keepAliveAbortRow_info row now h hidle_exact).2.2.2.2.2.2.1
  rw [hmax] at hlt
  exact absurd hlt (lt_irrefl _)

#print axioms keep_alive_abort_due_true_rfc
end TcpLayerTopTimersTickRow
