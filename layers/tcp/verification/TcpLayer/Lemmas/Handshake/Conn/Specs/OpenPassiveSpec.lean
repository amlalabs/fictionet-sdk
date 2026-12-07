import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Effect.User.OpenPassiveRefusal
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SettingsDefault

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeConnSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! ## `conn.Conn.refresh_cold_mask` -/

theorem refresh_cold_mask_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with incarnation.cold_mask := mask } ∧
      (mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) := by
  obtain ⟨mask, run, deferred⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM c
  exact ⟨mask, run, UScalar.eq_of_val_eq deferred⟩

/-- `conn.Conn.refresh_cold_mask` establishes `ColdMaskSound` on the updated row. -/
theorem refresh_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mask : U8)
    (hm : conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with incarnation.cold_mask := mask }) :
    ColdMaskSound { c with incarnation.cold_mask := mask } := by
  exact (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM c _ hm).2

/-- `conn.Conn.refresh_cold_mask` keeps the `COLD_LIMITED` bit. -/
theorem refresh_cold_mask_lim {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c d : conn.Conn B E) (hm : conn.Conn.refresh_cold_mask bR bM eR eM c = ok d) :
    d.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
      c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM c d hm
  obtain ⟨i, _, run, _, kept⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_eval bR bM eR eM c
  rw [run] at hm
  have same := congrArg conn.Conn.cold_mask (TcpLayerArrive.ok_inj hm)
  have k : (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
      (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) :=
    (congrArg (· &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) same).symm.trans kept
  have kv := congrArg UScalar.val k
  rw [UScalar.val_and, UScalar.val_and] at kv
  have sixteen : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_LIMITED.val = conn.COLD_LIMITED.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide
  change m.val &&& conn.COLD_LIMITED.val = c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val
  rw [← sixteen, ← Nat.and_assoc, ← Nat.and_assoc, kv]

/-- Total specification of `user.Conn.reset_settings`: resets all per-connection
settings to their `Conn::closed` defaults and refreshes `cold_mask` preserving
`COLD_DEFERRED`. -/
theorem reset_settings_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ mask : U8,
      user.Conn.reset_settings bR bM eR eM c =
        ok { c with
             incarnation := { c.incarnation with
               idle := conn.Idle.Off,
               keep_alive_owed := conn.KeepAlive.No,
               keep_alive_at := seq.FAR,
               user_timeout_at := seq.FAR,
               soft_error := none,
               retrans := conn.RetransLimits.DEFAULT,
               challenge := conn.ChallengeLimit.DEFAULT,
               ecn := conn.EcnState.OFF,
               cc := conn.Cc.DEFAULT,
               cold_mask := mask },
             settings := conn.Settings.DEFAULT } ∧
      (mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) := by
  simp only [TcpEffect.reset_settings_eq, TcpEffect.settingsReset]
  exact refresh_cold_mask_spec bR bM eR eM _

theorem open_passive_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (port : U16) (bound : conn.Bound) (generation : U64) :
    ∃ r row', user.Conn.open_passive bR bM eR eM row port bound generation = ok (r, row') ∧
      (row.state = .Closed → PassiveOpenInitialized row row' port bound generation r) ∧
      (row.state = .Listen → r = .Err .RemoteSocketUnspecified ∧ row' = row) ∧
      (HasFourTuple row.state → r = .Err .ConnectionAlreadyExists ∧ row' = row) := by
  have hreop_none := reopenState_none_spec
  simp only [TcpEffect.open_passive_eq, TcpEffect.passiveRow, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal]
  have aliases : row.incarnation.state = row.state := rfl
  rw [aliases]
  cases hst : row.state with
  | Closed =>
    simp only [lift, bind_ok]
    obtain ⟨m, hm, -⟩ := reset_settings_spec bR bM eR eM row
    rw [hm, bind_ok]
    unfold arrive.Conn.listen_again
    simp only [TcpEffect.ring_clear_eq]
    simp only [TcpEffect.runs_clear_eq, lift, bind_ok]
    refine ⟨.Ok (), _, rfl, (fun _ => ?_), (fun h => by cases h), (fun h => by simp [HasFourTuple] at h)⟩
    constructor <;> simp only [conn.Settings.DEFAULT_eq, conn.ChallengeLimit.DEFAULT_eq,
      conn.RetransLimits.DEFAULT_eq, hreop_none]
    have h1 : (m &&& ~~~conn.COLD_DEFERRED).val = (m.bv &&& ~~~conn.COLD_DEFERRED.bv).toNat := rfl
    have h2 : conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.bv.toNat := rfl
    rw [h1, h2, ← BitVec.toNat_and, BitVec.and_assoc]
    have hzero : (~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv) = 0#8 := by ext i; simp
    rw [hzero, BitVec.and_zero]; rfl
  | Listen =>
    exact ⟨.Err .RemoteSocketUnspecified, row, by simp, (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩),
      (fun h => by simp [HasFourTuple] at h)⟩
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    exact ⟨.Err .ConnectionAlreadyExists, row, by simp, (fun h => by cases h),
      (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩)⟩

theorem arm_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ ka ut idle1 w : U64,
      alive.Conn.arm_idle bR bM eR eM c =
        ok { c with incarnation.timers := { c.incarnation.timers with idle := idle1, wake := w },
                    incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
                (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.ack.val idle1.val))) ∧
      (c.incarnation.state = .Closed ∨ c.incarnation.state = .Listen → ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR) ∧
      ka.val = keepAliveDeadline c ∧
      ((c.incarnation.probe_answered = .Yes → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) → ut.val = userTimeoutDeadline c) := by
  refine ⟨TcpEffect.keepAliveAt c, TcpEffect.userTimeoutAt c, TcpEffect.idleAt c,
    TcpEffect.wakeOf { c.incarnation.timers with idle := TcpEffect.idleAt c },
    TcpEffect.arm_idle_eq bR bM eR eM c, TcpEffect.lesser_val _ _, ?_, ?_, ?_, ?_⟩
  · rw [TcpEffect.wakeOf_val]
    dsimp only
    omega
  · rintro (hcl | hcl)
    · have hka : TcpEffect.keepAliveAt c = seq.FAR := by
        cases hko : c.incarnation.keep_alive_owed <;>
          simp [TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.eligibleFlag, hcl, hko]
      have hut : TcpEffect.userTimeoutAt c = seq.FAR := by
        simp [TcpEffect.userTimeoutAt, TcpEffect.inactive, hcl]
      have hidle : TcpEffect.idleAt c = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [TcpEffect.idleAt, TcpEffect.lesser_val, hka, hut, min_self]
      exact ⟨hka, hut, hidle⟩
    · have hka : TcpEffect.keepAliveAt c = seq.FAR := by
        cases hko : c.incarnation.keep_alive_owed <;>
          simp [TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.eligibleFlag, hcl, hko]
      have hut : TcpEffect.userTimeoutAt c = seq.FAR := by
        simp [TcpEffect.userTimeoutAt, TcpEffect.inactive, hcl]
      have hidle : TcpEffect.idleAt c = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [TcpEffect.idleAt, TcpEffect.lesser_val, hka, hut, min_self]
      exact ⟨hka, hut, hidle⟩
  · have how : (match c.incarnation.keep_alive_owed with | .Owed => true | .No => false) = true ↔
        c.incarnation.keep_alive_owed = .Owed := by
      cases c.incarnation.keep_alive_owed <;> simp
    rw [ka_body_eq c (TcpEffect.eligibleFlag c.incarnation.state)
      (match c.incarnation.keep_alive_owed with | .Owed => true | .No => false)
      (TcpEffect.eligibleFlag_iff c.incarnation.state) how]
    unfold TcpEffect.keepAliveAt TcpEffect.keepAliveDue
    cases hko : c.incarnation.keep_alive_owed with
    | Owed => simp [hko]
    | No =>
      simp only [hko, Bool.false_eq_true, or_false]
      cases hst : c.incarnation.state <;>
        simp only [hst, TcpEffect.eligibleFlag, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, Bool.true_eq_false, Bool.true_or, Bool.or_true,
          Bool.false_or, Bool.or_false, not_false_eq_true, not_true_eq_false,
          decide_true, decide_false, false_or, true_or, or_true, or_false,
          eq_self_iff_true, ↓reduceIte]
      all_goals
        by_cases h1 : c.settings.keep_alive_ms = seq.FAR
        · simp [h1]
        · by_cases h3 : c.incarnation.send.max = c.incarnation.send.una
          · simp only [h1, h3, decide_false, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
              ne_eq, not_true_eq_false, false_or, ↓reduceIte]
            by_cases hp : c.incarnation.probes_unanswered > 0#u8
            · have hpv : 0 < c.incarnation.probes_unanswered.val := hp
              by_cases hl : c.incarnation.last_keep_alive = seq.FAR <;>
                simp only [hp, hpv, hl, ↓reduceIte, sat_add_u64_val_far,
                  TcpEffect.greater_val, TcpEffect.rtoMs_val]
            · have hpv : ¬ (0 < c.incarnation.probes_unanswered.val) := hp
              by_cases hl : c.incarnation.last_keep_alive = seq.FAR <;>
                simp only [hp, hpv, hl, Bool.false_eq_true, ↓reduceIte, sat_add_u64_val_far,
                  TcpEffect.greater_val, TcpEffect.rtoMs_val]
          · simp [h1, h3]
  · obtain ⟨d, hd, _, _, hut⟩ := user_timeout_deadline_spec bR bM eR eM c
    have hd_eq : TcpEffect.userTimeoutAt c = d :=
      ok_inj ((TcpEffect.user_timeout_deadline_eq bR bM eR eM c).symm.trans hd)
    rw [hd_eq]
    exact hut

theorem start_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ ka ut idle1 w : U64,
      alive.Conn.start_idle bR bM eR eM c =
        ok { c with
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.probes_unanswered := 0#u8,
              incarnation.probe_answered := conn.Answered.No,
              incarnation.last_heard := c.now,
              incarnation.keep_alive_from := c.now,
              incarnation.outstanding_since := c.now,
              incarnation.timers := { c.incarnation.timers with idle := idle1, wake := w },
              incarnation.keep_alive_at := ka,
              incarnation.user_timeout_at := ut } ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
                (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.ack.val idle1.val))) ∧
      ka.val = keepAliveDeadline { c with
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.probes_unanswered := 0#u8,
              incarnation.probe_answered := conn.Answered.No,
              incarnation.last_heard := c.now,
              incarnation.keep_alive_from := c.now,
              incarnation.outstanding_since := c.now } ∧
      ut.val = userTimeoutDeadline { c with
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.probes_unanswered := 0#u8,
              incarnation.probe_answered := conn.Answered.No,
              incarnation.last_heard := c.now,
              incarnation.keep_alive_from := c.now,
              incarnation.outstanding_since := c.now } := by
  rw [TcpEffect.start_idle_arm]
  obtain ⟨ka, ut, idle1, w, h, hmin, hw, -, hka_dl, hut_dl⟩ := arm_idle_spec bR bM eR eM
    { c with
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.probes_unanswered := 0#u8,
        incarnation.probe_answered := conn.Answered.No,
        incarnation.last_heard := c.now,
        incarnation.keep_alive_from := c.now,
        incarnation.outstanding_since := c.now }
  exact ⟨ka, ut, idle1, w, h, hmin, hw, hka_dl, hut_dl (fun hc => by cases hc)⟩

theorem heard_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ c', alive.Conn.heard bR bM eR eM c now = ok c' ∧
      c'.incarnation.state = c.incarnation.state ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.bound = c.bound ∧
      c'.generation = c.generation ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.incarnation.send = c.incarnation.send ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      c'.incarnation.agreed = c.incarnation.agreed ∧
      c'.incarnation.congestion = c.incarnation.congestion ∧
      c'.reset = c.reset ∧
      c'.reports = c.reports ∧
      c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
      c'.incarnation.timers.persist = c.incarnation.timers.persist ∧
      c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
      (c.incarnation.idle = .Off → c' = { c with incarnation := { c.incarnation with last_keep_alive := seq.FAR } }) ∧
      (c.incarnation.state = .Closed ∨ c.incarnation.state = .Listen →
        c'.incarnation.timers.idle = (match c.incarnation.idle with | .Off => c.incarnation.timers.idle | .On => seq.FAR)) := by
  cases hidle : c.incarnation.idle with
  | Off =>
    exact ⟨{ c with incarnation := { c.incarnation with last_keep_alive := seq.FAR } },
      TcpLayerHeard.heard_off_eq bR bM eR eM c now hidle,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl)⟩
  | On =>
    rw [TcpLayerHeard.heard_on_eq bR bM eR eM c now hidle]
    obtain ⟨ka, ut, idle1, w, harm, -, -, hcl, -, -⟩ := arm_idle_spec bR bM eR eM
      { c with
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          incarnation.probes_unanswered := 0#u8,
          incarnation.last_heard := now,
          incarnation.keep_alive_from := now, incarnation.last_keep_alive := seq.FAR }
    refine ⟨_, harm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, (fun h => by cases h), (fun hst => ?_)⟩
    exact (hcl hst).2.2

end TcpLayerTopHandshakeConnSpecs
