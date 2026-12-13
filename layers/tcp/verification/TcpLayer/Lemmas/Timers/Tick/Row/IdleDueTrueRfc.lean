import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpLayer.Effect.Conn.ReopenNone
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.UserTimeoutAtFar
import TcpLayer.Effect.Alive.OweKeepAlive
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.User.QueueActiveReset
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Conn.TimersNone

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
  userTimeoutExpiredAt_eq_false_of_lt)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow

theorem close_row_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ rs row', conn.ReopenState.NONE = rs ∧
      arrive.Conn.close_row bR bM eR eM row = ok row' ∧
      row' = { row with
        incarnation.state := conn.State.Closed,
        owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
        incarnation.ack_owed := false,
        changed := true,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
        incarnation.timers := conn.Timers.NONE,
        incarnation.send := { row.incarnation.send with fin := conn.Fin.None },
        incarnation.retrans.first_handoff := .None,
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.tw_at_far := false,
        reopen := rs,
        flight := TcpEffect.flightCleared row.flight } ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      rs.prev_max = seq.CYCLE ∧
      rs.from_tw = false ∧
      row'.incarnation.timers.wake = seq.FAR := by
  obtain ⟨rs, hrs_eq, htw, hftw⟩ := reopenState_none_total
  have hcm_zero : ((row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&&
      conn.COLD_DEFERRED.val) = 0 := by
    have hval : (row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW)).val =
        (row.incarnation.cold_mask.bv &&& ~~~ (conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)).toNat := rfl
    have hbv : (row.incarnation.cold_mask.bv &&& ~~~ (conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&&
        conn.COLD_DEFERRED.bv = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp
      intro _ _ h _
      exact h
    rw [hval]
    have hnat := congrArg BitVec.toNat hbv
    simpa [BitVec.toNat_and] using hnat
  refine ⟨rs, { row with
        incarnation.state := conn.State.Closed,
        owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
        incarnation.ack_owed := false,
        changed := true,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
        incarnation.timers := conn.Timers.NONE,
        incarnation.send := { row.incarnation.send with fin := conn.Fin.None },
        incarnation.retrans.first_handoff := .None,
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.tw_at_far := false,
        reopen := rs,
        flight := TcpEffect.flightCleared row.flight }, hrs_eq, ?_, rfl, hcm_zero, htw, hftw, by simp [conn.Timers.NONE_eq]⟩
  rw [TcpEffect.close_row_eq, ← hrs_eq, reopenState_NONE_lit]
  cases hr : row.reset <;> simp [TcpEffect.closeRowOwes, hr]

private theorem userTimeoutDeadline_of_hasFourTuple {B E : Type} (row : conn.Conn B E)
    (hft : HasFourTuple row.incarnation.state) (hntw : row.incarnation.state ≠ conn.State.TimeWait) :
    userTimeoutDeadline row =
      if row.settings.user_timeout_ms = seq.FAR then seq.FAR.val
      else if row.incarnation.send.window = 0#u64 ∧
          (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
          (row.incarnation.send.una == row.incarnation.send.iss) = false
      then seq.FAR.val
      else if row.incarnation.send.una.val < row.incarnation.send.max.val
      then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
      then max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
               (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
  unfold userTimeoutDeadline
  simp only [conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
    conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.outstanding_since,
    conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
  cases hs : row.incarnation.state with
  | Closed | Listen => simp [hs, HasFourTuple] at hft
  | TimeWait => exact absurd hs hntw
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [Bool.false_eq_true, or_false]; rfl

/-- After `arm_idle` on an `idle = .On` row satisfying `slot_wf` bounds, any armed
`timers.idle ≠ FAR` satisfies `IdleEligibleOrUserTimeoutActive` and lies strictly
above some timestamp `t_arm ≤ row.now`. -/
theorem arm_idle_notBefore {B E : Type} (row row' : conn.Conn B E)
    (ka ut idle_t wake_t : U64)
    (hrow' : row' = { row with
      incarnation.timers := { row.incarnation.timers with idle := idle_t, wake := wake_t },
      incarnation.keep_alive_at := ka,
      incarnation.user_timeout_at := ut })
    (hidle_on : row.incarnation.idle = conn.Idle.On)
    (hka_val : ka.val = keepAliveDeadline row)
    (hut_val : ut.val = userTimeoutDeadline row)
    (hidle_val : idle_t.val = min ka.val ut.val)
    (hka_ms : row.settings.keep_alive_ms = seq.FAR ∨ (1 ≤ row.settings.keep_alive_ms.val ∧ row.settings.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : row.settings.user_timeout_ms = seq.FAR ∨ (1 ≤ row.settings.user_timeout_ms.val ∧ row.settings.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hft_bounds : HasFourTuple row.incarnation.state →
      row.incarnation.send.iss.val ≤ row.incarnation.send.una.val ∧
      row.incarnation.keep_alive_from.val ≤ row.now.val ∧
      row.incarnation.outstanding_since.val ≤ row.now.val ∧
      row.incarnation.last_heard.val ≤ row.now.val ∧
      1000 ≤ row.incarnation.rtt.rto.val) :
    (row'.incarnation.user_timeout_at ≠ seq.FAR →
      row'.settings.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row'.incarnation.state ∧
      (row'.incarnation.send.una.val < row'.incarnation.send.max.val ∨
        (row'.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.incarnation.probes_unanswered.val))) ∧
    (row'.incarnation.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive row' ∧
      ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.incarnation.timers.idle.val) := by
  subst hrow'
  have hut_valid : ut ≠ seq.FAR →
      row.settings.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row.incarnation.state ∧
      row.incarnation.state ≠ conn.State.TimeWait ∧
      ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧ row.incarnation.send.una ≠ row.incarnation.send.iss) ∧
      (row.incarnation.send.una.val < row.incarnation.send.max.val ∨
        (row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val)) := by
    intro hne
    have hlt : ut.val < seq.FAR.val := by
      have hle := u64_val_le_far ut
      have hnv : ut.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    rw [hut_val] at hlt
    by_cases hms : row.settings.user_timeout_ms = seq.FAR
    · unfold userTimeoutDeadline at hlt; simp [hms] at hlt
    have hft : HasFourTuple row.incarnation.state := by
      unfold userTimeoutDeadline at hlt
      cases hs : row.incarnation.state <;> simp [hs, HasFourTuple] at hlt ⊢
    have hntw : row.incarnation.state ≠ conn.State.TimeWait := by
      intro h; unfold userTimeoutDeadline at hlt; simp [h] at hlt
    rw [userTimeoutDeadline_of_hasFourTuple row hft hntw] at hlt
    simp only [hms, ↓reduceIte] at hlt
    have hnz : ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧ row.incarnation.send.una ≠ row.incarnation.send.iss) := by
      rintro ⟨hw, hp, hsyn⟩
      have hsyn_f : (row.incarnation.send.una == row.incarnation.send.iss) = false := by
        simp [beq_eq_false_iff_ne, hsyn]
      simp [hw, hp, hsyn_f] at hlt
    by_cases hcond : row.incarnation.send.window = 0#u64 ∧
        (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
        (row.incarnation.send.una == row.incarnation.send.iss) = false
    · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte] at hlt; omega
    simp only [hcond, ↓reduceIte] at hlt
    refine ⟨hms, hft, hntw, hnz, ?_⟩
    by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
    · exact Or.inl hmax
    · simp only [hmax, ↓reduceIte] at hlt
      by_cases hka2 : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
      · exact Or.inr hka2
      · simp only [hka2, ↓reduceIte] at hlt; omega
  refine ⟨fun h => let ⟨h1, h2, _, _, h4⟩ := hut_valid h; ⟨h1, h2, h4⟩, ?_⟩
  intro hidle_ne
  have hidle_lt : idle_t.val < seq.FAR.val := by
    have hle := u64_val_le_far idle_t
    have hnv : idle_t.val ≠ seq.FAR.val := fun h => hidle_ne (UScalar.eq_of_val_eq h)
    omega
  rw [hidle_val] at hidle_lt
  have hka_or_ut : ka.val < seq.FAR.val ∨ ut.val < seq.FAR.val := by omega
  -- Helper: if `ka.val < FAR`, then keep-alive is eligible and `keep_alive_from < ka.val`.
  have hka_info : ka.val < seq.FAR.val →
      ka ≠ seq.FAR ∧ row.settings.keep_alive_ms ≠ seq.FAR ∧ row.incarnation.keep_alive_owed = conn.KeepAlive.No ∧
      (row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2) ∧
      row.incarnation.send.max = row.incarnation.send.una ∧ row.incarnation.keep_alive_from.val ≤ row.now.val ∧
      row.incarnation.keep_alive_from.val < ka.val := by
    intro hlt
    have hne : ka ≠ seq.FAR := fun h => by rw [h] at hlt; omega
    have hlt' := hlt
    rw [hka_val] at hlt'
    by_cases hms : row.settings.keep_alive_ms = seq.FAR
    · unfold keepAliveDeadline at hlt'; simp [hms] at hlt'
    have hst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2 := by
      unfold keepAliveDeadline at hlt'
      cases hs : row.incarnation.state <;> simp [hs] at hlt' ⊢
    have hft : HasFourTuple row.incarnation.state := by
      rcases hst with h | h | h <;> rw [h] <;> trivial
    have hmax : row.incarnation.send.max = row.incarnation.send.una := by
      by_contra hneq; unfold keepAliveDeadline at hlt'; simp [hneq] at hlt'
    have howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No := by
      unfold keepAliveDeadline at hlt'
      cases ho : row.incarnation.keep_alive_owed <;> simp [ho] at hlt' ⊢
    have hms_pos : 1 ≤ row.settings.keep_alive_ms.val := by
      rcases hka_ms with h | ⟨h1, _⟩
      · exact absurd h hms
      · exact h1
    have hka_eq := keepAliveDeadline_of_eligible row hst hms hmax howed
    rw [hka_eq] at hlt'
    have hrto_pos : 1 ≤ min row.incarnation.rtt.rto.val seq.FAR.val := by
      have h1 := (hft_bounds hft).2.2.2.2
      have h2 : 1 ≤ seq.FAR.val := by rw [seq.FAR_val]; omega
      omega
    have hpos_ka : row.incarnation.keep_alive_from.val < ka.val := by
      rw [hka_val, hka_eq]
      by_cases hp : 0 < row.incarnation.probes_unanswered.val <;>
        by_cases hl : row.incarnation.last_keep_alive = seq.FAR <;>
        simp only [hp, hl, ↓reduceIte] at hlt' ⊢ <;> omega
    exact ⟨hne, hms, howed, hst, hmax, (hft_bounds hft).2.1, hpos_ka⟩
  have hut_info : ut.val < seq.FAR.val →
      ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < ut.val := by
    intro hlt
    have hne : ut ≠ seq.FAR := fun h => by rw [h] at hlt; omega
    obtain ⟨hms, hft, hntw, _, hdisj⟩ := hut_valid hne
    have hms_pos : 1 ≤ row.settings.user_timeout_ms.val := by
      rcases hut_ms with h | ⟨h1, _⟩
      · exact absurd h hms
      · exact h1
    obtain ⟨_, hka_le, hout_le, hlh_le, _⟩ := hft_bounds hft
    have hlt' := hlt
    rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw] at hlt'
    simp only [hms, ↓reduceIte] at hlt'
    by_cases hcond : row.incarnation.send.window = 0#u64 ∧
        (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
        (row.incarnation.send.una == row.incarnation.send.iss) = false
    · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte] at hlt'; omega
    simp only [hcond, ↓reduceIte] at hlt'
    by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
    · simp only [hmax, ↓reduceIte] at hlt'
      refine ⟨row.incarnation.outstanding_since.val, hout_le, ?_⟩
      rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw]
      simp only [hms, hcond, hmax, ↓reduceIte]
      omega
    · simp only [hmax, ↓reduceIte] at hlt'
      have hka2 : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val := by
        rcases hdisj with h | h
        · exact absurd h hmax
        · exact h
      simp only [hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hlt'
      refine ⟨row.incarnation.last_heard.val, hlh_le, ?_⟩
      rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw]
      simp only [hms, hcond, hmax, hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      omega
  constructor
  · refine ⟨hidle_on, ?_⟩
    rcases hka_or_ut with hka_lt | hut_lt
    · obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hka_info hka_lt
      exact Or.inl ⟨h1, h2, h3, h4, h5⟩
    · have hne : ut ≠ seq.FAR := fun h => by rw [h] at hut_lt; omega
      obtain ⟨h1, h2, _, h3, h4⟩ := hut_valid hne
      exact Or.inr ⟨hne, h1, h2, h3, h4⟩
  · dsimp only
    by_cases hle : ka.val ≤ ut.val
    · have hidle_eq : idle_t.val = ka.val := by rw [hidle_val, Nat.min_eq_left hle]
      have hka_lt : ka.val < seq.FAR.val := by rwa [Nat.min_eq_left hle] at hidle_lt
      obtain ⟨_, _, _, _, _, h1, h2⟩ := hka_info hka_lt
      exact ⟨row.incarnation.keep_alive_from.val, h1, by rw [hidle_eq]; exact h2⟩
    · have hle' : ut.val ≤ ka.val := Nat.le_of_not_le hle
      have hidle_eq : idle_t.val = ut.val := by rw [hidle_val, Nat.min_eq_right hle']
      have hut_lt : ut.val < seq.FAR.val := by rwa [Nat.min_eq_right hle'] at hidle_lt
      obtain ⟨t_arm, h1, h2⟩ := hut_info hut_lt
      exact ⟨t_arm, h1, by rw [hidle_eq]; exact h2⟩

end TcpLayerTopTimersTickRow

namespace TcpLayerTopTimersTickCalmIdle

/-- The deadlines set by the idle step. -/
structure IdleRearmDeadlines where
  keep_alive_at : U64
  user_timeout_at : U64
  idle_at : U64
  wake_at : U64

/-- The row and deadline facts when the idle step rearms a connection. -/
structure IdleRearmFacts {B E : Type} (row intermediate : conn.Conn B E) (now : U64)
    (deadlines : IdleRearmDeadlines) : Prop where
  idle_on : row.idle = conn.Idle.On
  row_change : intermediate = row ∨
    (row.keep_alive_at.val ≤ now.val ∧ row.keep_alive_at.val < seq.FAR.val ∧
      TcpEffect.OweKeepAliveRun row now intermediate)
  keep_alive_val : deadlines.keep_alive_at.val = keepAliveDeadline intermediate
  user_timeout_val : deadlines.user_timeout_at.val = userTimeoutDeadline intermediate
  idle_val : deadlines.idle_at.val = min deadlines.keep_alive_at.val deadlines.user_timeout_at.val
  wake_val : deadlines.wake_at.val = min intermediate.timers.retransmit.val
    (min intermediate.timers.ack.val (min intermediate.timers.time_wait.val
      (min intermediate.timers.persist.val deadlines.idle_at.val)))

/-- The output row and deadline facts when the idle step rearms. -/
def IdleRearmed {B E : Type} (row row' : conn.Conn B E) (now : U64) : Prop :=
  ∃ (intermediate : conn.Conn B E) (deadlines : IdleRearmDeadlines),
    row' = { intermediate with
      incarnation.timers := { intermediate.timers with idle := deadlines.idle_at, wake := deadlines.wake_at },
      incarnation.keep_alive_at := deadlines.keep_alive_at,
      incarnation.user_timeout_at := deadlines.user_timeout_at } ∧
    IdleRearmFacts row intermediate now deadlines

end TcpLayerTopTimersTickCalmIdle

namespace TcpLayerTopTimersTickRow

open TcpLayerTopTimersTickCalmIdle (IdleRearmed)

/-- The keep-alive abort limit was reached with no user timeout. Under
`idle_deadlines_exact`, `keep_alive_at < FAR` forces `idle = On`, keep-alives
enabled, an eligible synchronized state (`ESTABLISHED`, `CLOSE-WAIT` or
`FIN-WAIT-2`), and nothing outstanding (`SND.MAX = SND.UNA`). -/
def KeepAliveAbortDue {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  row.incarnation.keep_alive_at.val ≤ now.val ∧
  row.incarnation.keep_alive_at.val < seq.FAR.val ∧
  row.settings.user_timeout_ms = seq.FAR ∧
  row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val

/-- An idle tick can close on a user timeout or an exhausted keep-alive probe count. -/
def IdleCloseDue {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  ((row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
    idleUtAtFar row now) ∨ KeepAliveAbortDue row now

theorem keepAliveAbortRow_info {B E : Type} (row : conn.Conn B E) (now : U64)
    (hka_due : KeepAliveAbortDue row now)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row)) :
    row.incarnation.idle = conn.Idle.On ∧
    row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
    TcpEffect.KeepAliveEligible row.incarnation.state ∧
    HasFourTuple row.incarnation.state ∧
    row.incarnation.state ≠ conn.State.TimeWait ∧
    row.settings.keep_alive_ms ≠ seq.FAR ∧
    row.incarnation.send.max = row.incarnation.send.una ∧
    row.incarnation.keep_alive_owed = conn.KeepAlive.No ∧
    row.incarnation.user_timeout_at = seq.FAR ∧
    row.incarnation.timers.idle = row.incarnation.keep_alive_at := by
  have hidle_on : row.incarnation.idle = conn.Idle.On := by
    cases ho : row.incarnation.idle with
    | On => rfl
    | Off =>
      obtain ⟨hka, _⟩ := hidle_exact.2.1 ho
      have := hka_due.2.1
      rw [hka] at this
      exact absurd this (lt_irrefl _)
  obtain ⟨hka_eq, hut_eq⟩ := hidle_exact.2.2 hidle_on
  have hka_lt : keepAliveDeadline row < seq.FAR.val := by rw [← hka_eq]; exact hka_due.2.1
  have hms : row.settings.keep_alive_ms ≠ seq.FAR := by
    intro h; unfold keepAliveDeadline at hka_lt; simp [h] at hka_lt
  have helig : TcpEffect.KeepAliveEligible row.incarnation.state := by
    unfold keepAliveDeadline at hka_lt
    cases hs : row.incarnation.state <;> simp [hs, TcpEffect.KeepAliveEligible] at hka_lt ⊢
  have hft : HasFourTuple row.incarnation.state := by
    rcases helig with h | h | h <;> rw [h] <;> trivial
  have hntw : row.incarnation.state ≠ conn.State.TimeWait := by
    rcases helig with h | h | h <;> rw [h] <;> intro hc <;> cases hc
  have hmax : row.incarnation.send.max = row.incarnation.send.una := by
    by_contra hne; unfold keepAliveDeadline at hka_lt; simp [hne] at hka_lt
  have howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No := by
    unfold keepAliveDeadline at hka_lt
    cases ho : row.incarnation.keep_alive_owed <;> simp [ho] at hka_lt ⊢
  have hut_far : row.incarnation.user_timeout_at = seq.FAR := by
    apply UScalar.eq_of_val_eq
    rw [hut_eq]
    unfold userTimeoutDeadline
    simp [hka_due.2.2.1]
  have hidle_ka : row.incarnation.timers.idle = row.incarnation.keep_alive_at := by
    apply UScalar.eq_of_val_eq
    have h1 := hidle_exact.1
    rw [hut_far] at h1
    have h2 : row.incarnation.keep_alive_at.val ≤ seq.FAR.val := Nat.le_of_lt hka_due.2.1
    omega
  exact ⟨hidle_on, hka_eq, helig, hft, hntw, hms, hmax, howed, hut_far, hidle_ka⟩

theorem keep_alive_abort_row_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ w tv : U32, ∃ queued closed rs,
      user.Conn.queue_active_reset bR bM eR eM row = ok queued ∧
      alive.Conn.delete_timed_out bR bM eR eM queued .Aborted = ok closed ∧
      conn.ReopenState.NONE = rs ∧
      w.val = (if row.incarnation.send.iss.val < row.incarnation.send.max.val
        then row.incarnation.send.max.val % 4294967296 else 0) ∧
      UInt32.ofNat tv.val = UInt32.ofNat row.now.val + UInt32.ofNat row.send_cold.ts_offset.val ∧
      (closed.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      closed = { row with
        incarnation.state := conn.State.Closed,
        owes := true,
        incarnation.ack_owed := false,
        changed := true,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
        incarnation.timers := conn.Timers.NONE,
        incarnation.send.fin := conn.Fin.None,
        incarnation.retrans.first_handoff := .None,
        send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
        recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
        early := { row.early with len := 0#usize, dropped := 0#u64 },
        sacked := { row.sacked with len := 0#usize, dropped := 0#u64 },
        reports := { row.reports with close := conn.CloseReport.Aborted, pending := true },
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.tw_at_far := false,
        reopen := rs,
        flight := TcpEffect.flightCleared row.flight,
        reset := conn.Reset.Owed row.incarnation.ends w (row.settings.tos &&& 252#u8)
          row.settings.hop_limit
          (match row.incarnation.agreed.stamps with | .On => true | .Off => false)
          (match row.incarnation.agreed.stamps with | .On => tv | .Off => 0#u32)
          0#u32 } := by
  obtain ⟨w, tv, hwv, htvv, hq⟩ :=
    TcpLayerTopCloseSpec.queue_active_reset_spec bR bM eR eM row
  let queued : conn.Conn B E := { row with
    reset := conn.Reset.Owed row.incarnation.ends w (row.settings.tos &&& 252#u8)
      row.settings.hop_limit
      (match row.incarnation.agreed.stamps with | .On => true | .Off => false)
      (match row.incarnation.agreed.stamps with | .On => tv | .Off => 0#u32) 0#u32 }
  let queuedMid : conn.Conn B E :=
    { queued with
      reports := { queued.reports with close := conn.CloseReport.Aborted, pending := true },
      sacked := { queued.sacked with len := 0#usize, dropped := 0#u64 },
      send_buffer := { queued.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { queued.recv_buffer with start := 0#usize, len := 0#usize },
      early := { queued.early with len := 0#usize, dropped := 0#u64 } }
  obtain ⟨rs, closed, hrs_eq, hcl_eq, hcl_shape, hcm_zero, _, _, _⟩ := close_row_spec bR bM eR eM queuedMid
  have hdel : alive.Conn.delete_timed_out bR bM eR eM queued .Aborted = ok closed := by
    unfold alive.Conn.delete_timed_out
    rw [TcpEffect.discard_and_close_eq]
    exact hcl_eq
  refine ⟨w, tv, queued, closed, rs, hq, hdel, hrs_eq, hwv, htvv, ?_, ?_⟩
  · rw [hcl_shape] at hcm_zero ⊢; exact hcm_zero
  · rw [hcl_shape]

/-- Exact specification of `alive.Conn.idle_due` when `NotBeforeInv.idle_deadlines_exact`
holds on `row` (making the dead `window = 0 ∧ probe_answered = Yes ∧ una > iss` branch
unreachable). -/
theorem idle_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row)) :
    ∃ closed row',
      alive.Conn.idle_due bR bM eR eM row now = ok (closed, row') ∧
      (closed = true →
        ((((row.incarnation.idle = conn.Idle.On ∧
            row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val ∧
            row.incarnation.user_timeout_at.val = userTimeoutDeadline row ∧
            row.settings.user_timeout_ms ≠ seq.FAR ∧
            HasFourTuple row.incarnation.state ∧
            row.incarnation.state ≠ conn.State.TimeWait ∧
            ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
               row.incarnation.send.una ≠ row.incarnation.send.iss)) ∨
           idleUtAtFar row now) ∧
          row'.reset = row.reset ∧
          row'.reports.close = (if row.incarnation.send.una.val < row.incarnation.send.max.val
            then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted)) ∨
         (KeepAliveAbortDue row now ∧
          row.incarnation.idle = conn.Idle.On ∧
          row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
          TcpEffect.KeepAliveEligible row.incarnation.state ∧
          HasFourTuple row.incarnation.state ∧
          row.incarnation.state ≠ conn.State.TimeWait ∧
          row.settings.keep_alive_ms ≠ seq.FAR ∧
          row.incarnation.send.max = row.incarnation.send.una ∧
          row.incarnation.keep_alive_owed = conn.KeepAlive.No ∧
          row.incarnation.user_timeout_at = seq.FAR ∧
          row.incarnation.timers.idle = row.incarnation.keep_alive_at ∧
          row'.reports.close = conn.CloseReport.Aborted ∧
          ∃ w tv : U32,
            w.val = (if row.incarnation.send.iss.val < row.incarnation.send.max.val
              then row.incarnation.send.max.val % 4294967296 else 0) ∧
            UInt32.ofNat tv.val = UInt32.ofNat row.now.val + UInt32.ofNat row.send_cold.ts_offset.val ∧
            row'.reset = conn.Reset.Owed row.incarnation.ends w (row.settings.tos &&& 252#u8)
              row.settings.hop_limit
              (match row.incarnation.agreed.stamps with | .On => true | .Off => false)
              (match row.incarnation.agreed.stamps with | .On => tv | .Off => 0#u32)
              0#u32)) ∧
        (∃ rs, conn.ReopenState.NONE = rs ∧
          row' = { row with
            incarnation.state := conn.State.Closed,
            owes := match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
            incarnation.ack_owed := false,
            changed := true,
            incarnation.keep_alive_owed := conn.KeepAlive.No,
            incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
            incarnation.timers := conn.Timers.NONE,
            incarnation.send.fin := conn.Fin.None,
            incarnation.retrans.first_handoff := .None,
            send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
            recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
            early := { row.early with len := 0#usize, dropped := 0#u64 },
            sacked := { row.sacked with len := 0#usize, dropped := 0#u64 },
            reports := { row.reports with close := row'.reports.close, pending := true },
            incarnation.keep_alive_at := seq.FAR,
            incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := false,
            reopen := rs,
            flight := TcpEffect.flightCleared row.flight,
            reset := row'.reset })) ∧
      (closed = false →
        (¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ∧
         ¬ idleUtAtFar row now ∧
         ¬ KeepAliveAbortDue row now) ∧
        ((¬ (row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val) ∧ row' = row) ∨
         IdleRearmed row row' now)) := by
  obtain ⟨el, hel, helv⟩ := seq_sub0_spec now row.incarnation.outstanding_since
  have atFarIff := userTimeoutAtFar_iff row now el helv
  have utReached := TcpLayerTier1.seq_reached_eq row.incarnation.user_timeout_at now
  have idleReached := TcpLayerTier1.seq_reached_eq row.incarnation.timers.idle now
  have kaReached := TcpLayerTier1.seq_reached_eq row.incarnation.keep_alive_at now
  by_cases hut_any : (row.incarnation.user_timeout_at.val ≤ now.val ∧
      row.incarnation.user_timeout_at.val < seq.FAR.val) ∨ idleUtAtFar row now
  · have hpost_and_quiet :
        ((row.incarnation.idle = conn.Idle.On ∧
          row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val ∧
          row.incarnation.user_timeout_at.val = userTimeoutDeadline row ∧
          row.settings.user_timeout_ms ≠ seq.FAR ∧
          HasFourTuple row.incarnation.state ∧
          row.incarnation.state ≠ conn.State.TimeWait ∧
          ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
             row.incarnation.send.una ≠ row.incarnation.send.iss)) ∨
         idleUtAtFar row now) ∧ ¬ TcpEffect.ProbeAnswered row := by
      rcases hut_any with hut_r | hfar
      · have hidle_on : row.incarnation.idle = conn.Idle.On := by
          cases ho : row.incarnation.idle with
          | On => rfl
          | Off =>
            obtain ⟨_, hut⟩ := hidle_exact.2.1 ho
            rw [hut] at hut_r; omega
        obtain ⟨_, hut_eq⟩ := hidle_exact.2.2 hidle_on
        have hut_lt : userTimeoutDeadline row < seq.FAR.val := by rw [← hut_eq]; exact hut_r.2
        have hms_ne : row.settings.user_timeout_ms ≠ seq.FAR := by
          intro h; unfold userTimeoutDeadline at hut_lt; simp [h] at hut_lt
        have hft : HasFourTuple row.incarnation.state := by
          unfold userTimeoutDeadline at hut_lt
          cases hs' : row.incarnation.state <;> simp [hs', HasFourTuple] at hut_lt ⊢
        have hntw : row.incarnation.state ≠ conn.State.TimeWait := by
          intro h; unfold userTimeoutDeadline at hut_lt; simp [h] at hut_lt
        have hnz : ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
            row.incarnation.send.una ≠ row.incarnation.send.iss) := by
          rintro ⟨hw, hp, hsyn⟩
          rw [userTimeoutDeadline_of_hasFourTuple row hft hntw] at hut_lt
          have hsyn_f : (row.incarnation.send.una == row.incarnation.send.iss) = false := by
            simp [beq_eq_false_iff_ne, hsyn]
          simp [hms_ne, hw, hp, hsyn_f] at hut_lt
        refine ⟨Or.inl ⟨hidle_on, hut_r.1, hut_r.2, hut_eq, hms_ne, hft, hntw, hnz⟩, ?_⟩
        rintro ⟨hw, hp, hlt⟩
        exact hnz ⟨hw, hp, fun heq => by rw [heq] at hlt; omega⟩
      · exact ⟨Or.inr hfar, (atFarIff.mpr hfar).not_answered⟩
    obtain ⟨hpost, notAnswered⟩ := hpost_and_quiet
    set cr : conn.CloseReport :=
      if row.incarnation.send.una.val < row.incarnation.send.max.val
      then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted
    have hcr : TcpEffect.closeReport row = cr := by
      unfold TcpEffect.closeReport
      by_cases h : row.incarnation.send.una.val < row.incarnation.send.max.val
      · have hgt : row.incarnation.send.max > row.incarnation.send.una := by simpa [uscalar_gt_iff] using h
        simp [cr, h, hgt]
      · have hngt : ¬ (row.incarnation.send.max > row.incarnation.send.una) := by simpa [uscalar_gt_iff] using h
        simp [cr, h, hngt]
    set rowMid : conn.Conn B E :=
      { row with
        send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
        recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
        early := { row.early with len := 0#usize, dropped := 0#u64 },
        reports := { row.reports with close := cr, pending := true },
        sacked := { row.sacked with len := 0#usize, dropped := 0#u64 } }
    obtain ⟨rs, row', hrs_eq, hcl_eq, hrow'_eq, _, _, _, _⟩ := close_row_spec bR bM eR eM rowMid
    have timedOut : decide (row.incarnation.user_timeout_at.val ≤ now.val ∧
        row.incarnation.user_timeout_at.val < seq.FAR.val) = true ∨
        TcpEffect.UserTimeoutAtFar row now el := by
      rcases hut_any with h | h
      · exact .inl (decide_eq_true h)
      · exact .inr (atFarIff.mpr h)
    have hreset' : row'.reset = row.reset := by rw [hrow'_eq]
    have hcr' : row'.reports.close = cr := by rw [hrow'_eq]
    refine ⟨true, row', (TcpEffect.idle_due_effect bR bM eR eM row now _).mpr
      (.close hel utReached idleReached timedOut notAnswered rfl rfl rfl rfl ?_),
      (fun _ => ⟨Or.inl ⟨hpost, hreset', hcr'⟩, rs, hrs_eq, by
        rw [hreset', hcr', hrow'_eq]⟩),
      (fun h => by cases h)⟩
    rw [hcr]
    exact hcl_eq
  · have hut_nr : ¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧
        row.incarnation.user_timeout_at.val < seq.FAR.val) := fun h => hut_any (Or.inl h)
    have hfar_nr : ¬ idleUtAtFar row now := fun h => hut_any (Or.inr h)
    have utFalse : seq.reached row.incarnation.user_timeout_at now = ok false := by
      rw [utReached, decide_eq_false hut_nr]
    have notFar : ¬ TcpEffect.UserTimeoutAtFar row now el := fun far => hfar_nr (atFarIff.mp far)
    by_cases hidle_r : row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val
    · have idleTrue : seq.reached row.incarnation.timers.idle now = ok true := by
        rw [idleReached, decide_eq_true hidle_r]
      have hidle_on : row.incarnation.idle = conn.Idle.On := by
        cases ho : row.incarnation.idle with
        | On => rfl
        | Off =>
          obtain ⟨hka, hut⟩ := hidle_exact.2.1 ho
          have := hidle_exact.1
          rw [hka, hut] at this
          omega
      by_cases hka_r : row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val
      · have kaTrue : seq.reached row.incarnation.keep_alive_at now = ok true := by
          rw [kaReached, decide_eq_true hka_r]
        by_cases hka_abort : KeepAliveAbortDue row now
        · obtain ⟨_, hka_eq, helig, hft, hntw, hms, hmax, howed, hut_far, hidle_ka⟩ :=
            keepAliveAbortRow_info row now hka_abort hidle_exact
          obtain ⟨w, tv, queued, closed, rs, hq, hd, hrs_eq, hwv, htvv, _, hclosed_eq⟩ :=
            keep_alive_abort_row_spec bR bM eR eM row
          have hab_cond : TcpEffect.KeepAliveAbortCond row := ⟨hka_abort.2.2.1, hka_abort.2.2.2⟩
          have hreset' : closed.reset = conn.Reset.Owed row.incarnation.ends w (row.settings.tos &&& 252#u8)
              row.settings.hop_limit
              (match row.incarnation.agreed.stamps with | .On => true | .Off => false)
              (match row.incarnation.agreed.stamps with | .On => tv | .Off => 0#u32)
              0#u32 := by
            rw [hclosed_eq]
          have hcr' : closed.reports.close = conn.CloseReport.Aborted := by rw [hclosed_eq]
          refine ⟨true, closed, (TcpEffect.idle_due_effect bR bM eR eM row now _).mpr
              (.rearm hel utFalse idleTrue notFar
                (.keepAliveClosed kaTrue
                  (TcpEffect.keep_alive_due_of_run bR bM eR eM (.abort helig hmax hab_cond hq hd)))),
            (fun _ => ⟨Or.inr ⟨hka_abort, hidle_on, hka_eq, helig, hft, hntw, hms, hmax, howed,
                hut_far, hidle_ka, hcr', w, tv, hwv, htvv, hreset'⟩,
              rs, hrs_eq, by
                rw [hreset', hcr', hclosed_eq]⟩),
            (fun h => by cases h)⟩
        · have no_abort : ¬ TcpEffect.KeepAliveAbortCond row := fun hab =>
            hka_abort ⟨hka_r.1, hka_r.2, hab.1, hab.2⟩
          have rearmOf : ∀ kept : conn.Conn B E, TcpEffect.OweKeepAliveRun row now kept →
              TcpEffect.KeepAliveDueRun bR bM eR eM row now (false, kept) →
              (HasFourTuple kept.incarnation.state →
                kept.incarnation.send.iss.val ≤ kept.incarnation.send.una.val) →
              ∃ closed row', alive.Conn.idle_due bR bM eR eM row now = ok (closed, row') ∧
                closed = false ∧ IdleRearmed row row' now := by
            intro kept oweRun dueRun keptIss
            obtain ⟨ka, ut, idle_t, wake_t, harm, hka1, hut1, hidle1, hwake1⟩ :=
              arm_idle_spec bR bM eR eM kept keptIss
            exact ⟨false, _, (TcpEffect.idle_due_effect bR bM eR eM row now _).mpr
                (.rearm hel utFalse idleTrue notFar (.keepAlive kaTrue
                  (TcpEffect.keep_alive_due_of_run bR bM eR eM dueRun) harm)),
              rfl, kept, ⟨ka, ut, idle_t, wake_t⟩, rfl,
                { idle_on := hidle_on
                  row_change := Or.inr ⟨hka_r.1, hka_r.2, oweRun⟩
                  keep_alive_val := hka1
                  user_timeout_val := hut1
                  idle_val := hidle1
                  wake_val := hwake1 }⟩
          have runs : ∃ kept, TcpEffect.OweKeepAliveRun row now kept ∧
              TcpEffect.KeepAliveDueRun bR bM eR eM row now (false, kept) := by
            by_cases hcond : TcpEffect.KeepAliveEligible row.incarnation.state ∧
                row.incarnation.send.max = row.incarnation.send.una
            · by_cases hack : row.incarnation.timers.ack = seq.FAR
              · exact ⟨_, .owed hcond.1 hcond.2 hack, .owed hcond.1 hcond.2 no_abort hack⟩
              · have hsettle := TcpEffect.settle_eq { row.incarnation.timers with ack := seq.FAR }
                exact ⟨_, .owedAck hcond.1 hcond.2 hack hsettle,
                  .owedAck hcond.1 hcond.2 no_abort hack hsettle⟩
            · exact ⟨_, .restart hcond, .restart hcond⟩
          obtain ⟨keptRow, oweRun, dueRun⟩ := runs
          have keptIss : HasFourTuple keptRow.incarnation.state →
              keptRow.incarnation.send.iss.val ≤ keptRow.incarnation.send.una.val := by
            cases oweRun <;> exact hiss
          obtain ⟨closed, row', hrun, hclosed, hrearmed⟩ := rearmOf keptRow oweRun dueRun keptIss
          subst hclosed
          exact ⟨false, row', hrun, (fun h => by cases h),
            (fun _ => ⟨⟨hut_nr, hfar_nr, hka_abort⟩, Or.inr hrearmed⟩)⟩
      · have not_ka_abort : ¬ KeepAliveAbortDue row now := fun h => hka_r ⟨h.1, h.2.1⟩
        have kaFalse : seq.reached row.incarnation.keep_alive_at now = ok false := by
          rw [kaReached, decide_eq_false hka_r]
        obtain ⟨ka, ut, idle_t, wake_t, harm, hka1, hut1, hidle1, hwake1⟩ :=
          arm_idle_spec bR bM eR eM row hiss
        exact ⟨false, _, (TcpEffect.idle_due_effect bR bM eR eM row now _).mpr
            (.rearm hel utFalse idleTrue notFar (.noKeepAlive kaFalse harm)),
          (fun h => by cases h), (fun _ =>
          ⟨⟨hut_nr, hfar_nr, not_ka_abort⟩, Or.inr ⟨row, ⟨ka, ut, idle_t, wake_t⟩, rfl,
            { idle_on := hidle_on
              row_change := Or.inl rfl
              keep_alive_val := hka1
              user_timeout_val := hut1
              idle_val := hidle1
              wake_val := hwake1 }⟩⟩)⟩
    · have not_ka_abort : ¬ KeepAliveAbortDue row now := by
        intro h
        have h1 : row.incarnation.timers.idle.val ≤ row.incarnation.keep_alive_at.val :=
          hidle_exact.1 ▸ Nat.min_le_left _ _
        have h2 := h.1
        have h3 := h.2.1
        exact hidle_r ⟨Nat.le_trans h1 h2, lt_of_le_of_lt h1 h3⟩
      have idleFalse : seq.reached row.incarnation.timers.idle now = ok false := by
        rw [idleReached, decide_eq_false hidle_r]
      exact ⟨false, row, TcpEffect.idle_due_quiet_eq bR bM eR eM row now el hel utFalse idleFalse notFar,
        (fun h => by cases h), (fun _ => ⟨⟨hut_nr, hfar_nr, not_ka_abort⟩, Or.inl ⟨hidle_r, rfl⟩⟩)⟩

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
      row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val ≠ seq.FAR.val) :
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
      have hidle_on : row.incarnation.idle = conn.Idle.On := by
        cases ho : row.incarnation.idle with
        | On => rfl
        | Off => exact absurd (hidle_off.mp ho).2 hms
      have hnot_zw : ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes) := by
        intro hzw
        have := ((hrm.alive_sync hft).2.2.1 hnot_tw).mp hzw
        rw [hpa_f] at this; cases this
      have hut_eq : row.incarnation.user_timeout_at.val =
          min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val := by
        rw [hut_exact hidle_on, userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
        have hnz : ¬ (row.incarnation.send.window = 0#u64 ∧
            (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
            (row.incarnation.send.una == row.incarnation.send.iss) = false) := by
          rintro ⟨hw, hp, _⟩
          have hp' : row.incarnation.probe_answered = conn.Answered.Yes := by
            cases h' : row.incarnation.probe_answered <;> simp [h'] at hp ⊢
          exact hnot_zw ⟨hw, hp'⟩
        simp only [hms, hnz, hmax, ↓reduceIte]
      have hlt : now.val < row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val := by
        have hnow_le : now.val ≤ seq.FAR.val := u64_val_le_far now
        by_cases hlt_far : row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val < seq.FAR.val
        · rw [hut_eq] at hnr; omega
        · by_cases hnow_eq : now = seq.FAR
          · have hneq := hfar_guard hnow_eq hms hmax
            omega
          · have hnow_lt : now.val < seq.FAR.val := by
              have : now.val ≠ seq.FAR.val := fun h => hnow_eq (UScalar.eq_of_val_eq h)
              omega
            omega
      have hset := hrm.settings_sync.2.2.2.1
      simp only [conn.Conn.user_timeout_ms, hms, ↓reduceIte] at hset
      have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
      simp only [hmax, ↓reduceIte] at heo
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
hold for `.idleUserTimeout` (if `una < max`) or `.idleKeepAlive` (if `una = max`). -/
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
    (hsyn_no_pa : row.incarnation.send.una = row.incarnation.send.iss → probesAnswered inc.agreed inc.proto = false) :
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
      (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
      (row.incarnation.send.una == row.incarnation.send.iss) = false) := by
    intro h; simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceIte] at hut_dl; omega
  simp only [hnz_cond, ↓reduceIte] at hut_dl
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
          change row.incarnation.probe_answered = .Yes at hp
          exact absurd ⟨hw, by rw [hp], hsyn_f⟩ hnz_cond
    have hset := hrm.settings_sync.2.2.2.1
    simp only [conn.Conn.user_timeout_ms, hms_ne, ↓reduceIte] at hset
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    have hst := (hrm.retrans_sync hft hmax).1
    have hos := hout_sync hidle_on hmax
    rw [← hos] at hst
    have hle : row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val ≤ now.val := by
      have : row.incarnation.user_timeout_at.val =
          min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val := by
        rw [hut_eq, userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
        simp only [hms_ne, hnz_cond, hmax, ↓reduceIte]
      omega
    exact userTimeoutExpiredAt_eq_true_of inc.agreed (entries inc.log) now.val
      row.settings.user_timeout_ms.val row.incarnation.outstanding_since.val (UInt32.ofNat row.incarnation.send.una.val)
      hpa_f hset heo hst hle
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
    have hby_rto : min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ≤
        row.incarnation.user_timeout_at.val := by
      rw [hut_eq, userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
      simp only [hms_ne, hnz_cond, hmax, hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact le_max_right _ _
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
    have htk_eq := ((hrm.alive_sync hft).2.2.2 hntw) tk htk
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
      omega
    have hby_rto : min (row.incarnation.last_keep_alive.val + min row.incarnation.rtt.rto.val seq.FAR.val)
        seq.FAR.val ≤ row.incarnation.keep_alive_at.val := by
      simp only [hdl_eq, hlka_ne, ↓reduceIte] at hka_eq
      rw [hka_eq]
      exact le_max_right _ _
    rw [Nat.min_eq_left hrto_far] at hby_rto
    have hlt := hka_due.2.1
    have hle := hka_due.1
    have hsum_le : tk + row.incarnation.rtt.rto.val ≤ now.val := by
      rcases min_le_iff.mp hby_rto with h | h
      · rw [← htk_eq]; exact Nat.le_trans h hle
      · exact absurd (lt_of_le_of_lt h hlt) (lt_irrefl _)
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
