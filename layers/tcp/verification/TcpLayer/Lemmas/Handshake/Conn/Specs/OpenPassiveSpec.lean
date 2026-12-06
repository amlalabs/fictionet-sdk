import FictionetLayerTcp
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
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs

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
  unfold user.Conn.reset_settings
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
  unfold user.Conn.open_passive user.Conn.open_passive_refusal
  have aliases : row.incarnation.state = row.state := rfl
  rw [aliases]
  cases hst : row.state with
  | Closed =>
    simp only [lift, bind_ok]
    obtain ⟨m, hm, -⟩ := reset_settings_spec bR bM eR eM row
    rw [hm, bind_ok]
    unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear
    simp only [lift, bind_ok]
    refine ⟨.Ok (), _, rfl, (fun _ => ?_), (fun h => by cases h), (fun h => by simp [HasFourTuple] at h)⟩
    constructor <;> simp only [conn.Settings.DEFAULT, conn.ChallengeLimit.DEFAULT,
      conn.RetransLimits.DEFAULT, hreop_none]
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
  have hstep : ∀ (s : conn.State) (eligible : Bool),
      s = c.incarnation.state →
      (eligible = true ↔ c.incarnation.state = .Established ∨ c.incarnation.state = .CloseWait ∨ c.incarnation.state = .FinWait2) →
      (s = .Closed ∨ s = .Listen → eligible = false) →
      ∃ ka ut idle1 w : U64,
        (do
          let keep_alive ←
            if ((c.settings.keep_alive_ms = seq.FAR) || (¬ eligible)) || (c.incarnation.send.max != c.incarnation.send.una)
            then ok seq.FAR
            else
              do
              let by_idle ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from c.settings.keep_alive_ms)
              let keep_alive1 ←
                if c.incarnation.probes_unanswered > 0#u8
                then
                  do
                  let i ← conn.Conn.rto_ms bR bM eR eM { c with incarnation.state := s }
                  let i1 ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from i)
                  seq.max64 by_idle i1
                else ok by_idle
              if c.incarnation.last_keep_alive = seq.FAR
              then ok keep_alive1
              else
                let i ← conn.Conn.rto_ms bR bM eR eM { c with incarnation.state := s }
                let i1 ← lift (core.num.U64.saturating_add c.incarnation.last_keep_alive i)
                seq.max64 keep_alive1 i1
          let b ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          let keep_alive1 ← if b then ok seq.FAR else ok keep_alive
          let i ← alive.Conn.user_timeout_deadline bR bM eR eM
            { c with incarnation.state := s, incarnation.keep_alive_at := keep_alive1 }
          let i1 ← seq.min64 keep_alive1 i
          let t ← conn.Timers.settle { c.incarnation.timers with idle := i1 }
          ok { c with incarnation.state := s, incarnation.timers := t, incarnation.keep_alive_at := keep_alive1, incarnation.user_timeout_at := i }) =
          ok { c with incarnation.state := s, incarnation.timers := { c.incarnation.timers with idle := idle1, wake := w },
                      incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } ∧
        idle1.val = min ka.val ut.val ∧
        w.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
                  (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.ack.val idle1.val))) ∧
        (s = .Closed ∨ s = .Listen → ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR) ∧
        ka.val = keepAliveDeadline c ∧
        ((c.incarnation.probe_answered = .Yes → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) → ut.val = userTimeoutDeadline c) := by
    intro s eligible hse hel_iff hcl_el
    have hka0_ex : ∃ ka0 : U64,
        (if ((c.settings.keep_alive_ms = seq.FAR) || (¬ eligible)) || (c.incarnation.send.max != c.incarnation.send.una)
         then ok seq.FAR
         else
           do
           let by_idle ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from c.settings.keep_alive_ms)
           let keep_alive1 ←
             if c.incarnation.probes_unanswered > 0#u8
             then
               do
               let i ← conn.Conn.rto_ms bR bM eR eM { c with incarnation.state := s }
               let i1 ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from i)
               seq.max64 by_idle i1
             else ok by_idle
           if c.incarnation.last_keep_alive = seq.FAR
           then ok keep_alive1
           else
             let i ← conn.Conn.rto_ms bR bM eR eM { c with incarnation.state := s }
             let i1 ← lift (core.num.U64.saturating_add c.incarnation.last_keep_alive i)
             seq.max64 keep_alive1 i1) = ok ka0 ∧
        (eligible = false → ka0 = seq.FAR) ∧
        (c.incarnation.keep_alive_owed = .No → ka0.val = keepAliveDeadline c) := by
      by_cases hc : (((c.settings.keep_alive_ms = seq.FAR) || (¬ eligible)) || (c.incarnation.send.max != c.incarnation.send.una)) = true
      · simp only [hc, ↓reduceIte]
        refine ⟨seq.FAR, rfl, fun _ => rfl, fun hno => ?_⟩
        rw [ka_body_eq c eligible false hel_iff (by simp [hno])]
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
        rcases hc with (h1 | h2) | h3
        · simp [h1]
        · have hf : eligible = false := by cases eligible <;> simp_all
          simp [hf]
        · simp [h3]
      · simp only [hc, ↓reduceIte, lift, bind_ok]
        have hnc : c.settings.keep_alive_ms ≠ seq.FAR ∧ eligible = true ∧ c.incarnation.send.max = c.incarnation.send.una := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at hc
          exact ⟨hc.1.1, by cases eligible <;> simp_all, hc.2⟩
        by_cases hp : c.incarnation.probes_unanswered > 0#u8
        · simp only [hp, ↓reduceIte]
          obtain ⟨rto, hrto, hrtov⟩ := TcpEffect.rto_ms_exists bR bM eR eM { c with incarnation.state := s }
          rw [hrto, bind_ok]
          obtain ⟨m, hm64, hmv⟩ := TcpEffect.max64_exists
            (core.num.U64.saturating_add c.incarnation.keep_alive_from c.settings.keep_alive_ms)
            (core.num.U64.saturating_add c.incarnation.keep_alive_from rto)
          rw [hm64, bind_ok]
          have hp0 : 0 < c.incarnation.probes_unanswered.val := hp
          by_cases hl : c.incarnation.last_keep_alive = seq.FAR
          · simp only [hl, ↓reduceIte]
            refine ⟨m, rfl, (fun hf => by rw [hnc.2.1] at hf; cases hf), fun hno => ?_⟩
            rw [ka_body_eq c eligible false hel_iff (by simp [hno]), hmv, sat_add_u64_val_far, sat_add_u64_val_far, hrtov]
            simp [hnc.1, hnc.2.1, hnc.2.2, hp0, hl]
          · simp only [hl, ↓reduceIte, lift, bind_ok]
            obtain ⟨m2, hm2, hmv2⟩ := TcpEffect.max64_exists m
              (core.num.U64.saturating_add c.incarnation.last_keep_alive rto)
            rw [hm2]
            refine ⟨m2, rfl, (fun hf => by rw [hnc.2.1] at hf; cases hf), fun hno => ?_⟩
            rw [ka_body_eq c eligible false hel_iff (by simp [hno]), hmv2, hmv, sat_add_u64_val_far,
              sat_add_u64_val_far, sat_add_u64_val_far, hrtov]
            simp [hnc.1, hnc.2.1, hnc.2.2, hp0, hl]
        · simp only [hp, ↓reduceIte, bind_ok]
          have hp0 : ¬ (0 < c.incarnation.probes_unanswered.val) := hp
          by_cases hl : c.incarnation.last_keep_alive = seq.FAR
          · simp only [hl, ↓reduceIte]
            refine ⟨_, rfl, (fun hf => by rw [hnc.2.1] at hf; cases hf), fun hno => ?_⟩
            rw [ka_body_eq c eligible false hel_iff (by simp [hno]), sat_add_u64_val_far]
            simp [hnc.1, hnc.2.1, hnc.2.2, hp0, hl]
          · simp only [hl, ↓reduceIte, lift, bind_ok]
            obtain ⟨rto, hrto, hrtov⟩ := TcpEffect.rto_ms_exists bR bM eR eM { c with incarnation.state := s }
            rw [hrto, bind_ok]
            obtain ⟨m2, hm2, hmv2⟩ := TcpEffect.max64_exists
              (core.num.U64.saturating_add c.incarnation.keep_alive_from c.settings.keep_alive_ms)
              (core.num.U64.saturating_add c.incarnation.last_keep_alive rto)
            rw [hm2]
            refine ⟨m2, rfl, (fun hf => by rw [hnc.2.1] at hf; cases hf), fun hno => ?_⟩
            rw [ka_body_eq c eligible false hel_iff (by simp [hno]), hmv2, sat_add_u64_val_far,
              sat_add_u64_val_far, hrtov]
            simp [hnc.1, hnc.2.1, hnc.2.2, hp0, hl]
    obtain ⟨ka0, hka0, hka0_el, hka0_dl⟩ := hka0_ex
    have hka_owed : ∃ b, (match c.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok false
        | conn.KeepAlive.Owed => ok true) = ok b ∧
        (b = true ↔ c.incarnation.keep_alive_owed = .Owed) := by
      cases c.incarnation.keep_alive_owed <;> exact ⟨_, rfl, by simp⟩
    obtain ⟨bo, hbo, hbo_iff⟩ := hka_owed
    let ka : U64 := if bo then seq.FAR else ka0
    have hka : (if bo then ok seq.FAR else ok ka0) = ok ka := by cases bo <;> rfl
    have hka_dl : ka.val = keepAliveDeadline c := by
      cases hkow : c.incarnation.keep_alive_owed with
      | No =>
        have hbf : bo = false := by cases bo <;> simp_all
        simp only [ka, hbf, Bool.false_eq_true, ↓reduceIte]
        exact hka0_dl hkow
      | Owed =>
        have hbt : bo = true := hbo_iff.mpr hkow
        simp only [ka, hbt, ↓reduceIte]
        rw [ka_body_eq c eligible true hel_iff (by simp [hkow])]; simp
    obtain ⟨ut, hut, -, hut_cl, hut_dl⟩ := user_timeout_deadline_spec bR bM eR eM
      { c with incarnation.state := s, incarnation.keep_alive_at := ka }
    have hut_dl_c : (c.incarnation.probe_answered = .Yes → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) → ut.val = userTimeoutDeadline c := by
      intro hiss; rw [hut_dl hiss]; unfold userTimeoutDeadline; rw [hse]
    obtain ⟨idle1, hidle1, hidle1v⟩ := TcpEffect.min64_exists ka ut
    obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists { c.incarnation.timers with idle := idle1 }
    refine ⟨ka, ut, idle1, w, ?_, hidle1v, (by have h := hwv; dsimp only at h; omega), (fun hcl => ?_), hka_dl, hut_dl_c⟩
    · simp only [hka0, hbo, hka, hut, hidle1, hw, bind_ok]
    · have hel : eligible = false := hcl_el hcl
      have hka0_far : ka0 = seq.FAR := hka0_el hel
      have hka_far : ka = seq.FAR := by cases bo <;> simp [ka, hka0_far]
      have hut_far : ut = seq.FAR := hut_cl hcl
      have hidle_far : idle1 = seq.FAR := UScalar.eq_of_val_eq (by rw [hidle1v, hka_far, hut_far]; omega)
      exact ⟨hka_far, hut_far, hidle_far⟩
  unfold alive.Conn.arm_idle
  cases hst : c.incarnation.state with
  | Established | FinWait2 | CloseWait =>
    simp only [bind_ok, uncurry_apply_pair]
    obtain ⟨ka, ut, idle1, w, h1, h2, h3, h4, h5, h6⟩ := hstep _ true hst.symm (by simp [hst]) (by simp)
    exact ⟨ka, ut, idle1, w, by cases hkow : c.incarnation.keep_alive_owed <;> simpa [hst, hkow] using h1, h2, h3, (fun h => h4 (by simp at h)), h5, h6⟩
  | Closed | Listen =>
    simp only [bind_ok, uncurry_apply_pair]
    obtain ⟨ka, ut, idle1, w, h1, h2, h3, h4, h5, h6⟩ := hstep _ false hst.symm (by simp [hst]) (by simp)
    exact ⟨ka, ut, idle1, w, by cases hkow : c.incarnation.keep_alive_owed <;> simpa [hst, hkow] using h1, h2, h3, (fun _ => h4 (by simp)), h5, h6⟩
  | SynSent | SynReceived | FinWait1 | Closing | LastAck | TimeWait =>
    simp only [bind_ok, uncurry_apply_pair]
    obtain ⟨ka, ut, idle1, w, h1, h2, h3, h4, h5, h6⟩ := hstep _ false hst.symm (by simp [hst]) (by simp)
    exact ⟨ka, ut, idle1, w, by cases hkow : c.incarnation.keep_alive_owed <;> simpa [hst, hkow] using h1, h2, h3, (fun h => h4 (by simp at h)), h5, h6⟩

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
