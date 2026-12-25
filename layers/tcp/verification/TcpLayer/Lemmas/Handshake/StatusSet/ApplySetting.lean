import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.ArmIdle
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.RowTimers
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.SetKeepAlive
import TcpLayer.Effect.Alive.SetKeepAliveIntvl
import TcpLayer.Effect.Alive.SetKeepAliveProbes
import TcpLayer.Effect.Alive.SetUserTimeout
import TcpLayer.Effect.Conn.ApplySetting
import TcpLayer.Effect.Conn.SetR2
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.User.ReleaseNagle
import TcpLayer.Effect.User.SetNagle
import TcpLayer.Effect.Conn.ApplySetting
import TcpLayer.Effect.Conn.SetChallengeAckInterval
import TcpLayer.Effect.Conn.SetChallengeAckLimit
import TcpLayer.Effect.Conn.SetHopLimit
import TcpLayer.Effect.Conn.SetReports
import TcpLayer.Effect.Conn.SetTos

/-! # TcpLayerTopHandshakeStatusSet: the invariant-preservation spec of conn.Conn.apply_setting and the refreshed cold mask -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow (refresh_cold_mask_spec)

private theorem refresh_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mask : U8)
    (run : conn.Conn.refresh_cold_mask bR bM eR eM c =
      ok { c with incarnation.cold_mask := mask }) :
    ColdMaskSound { c with incarnation.cold_mask := mask } :=
  (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM c _ run).2

theorem apply_setting_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (hcms : ColdMaskSound c)
    (hack_le : c.ack_delay_ms.val ≤ 200)
    (hchal_le : c.challenge.count.val ≤ c.settings.challenge_limit.val)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨ (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c.user_timeout_ms = seq.FAR ∨ (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hka_intvl : 1 ≤ c.settings.keep_alive_intvl_ms.val ∧ c.settings.keep_alive_intvl_ms.val ≤ seq.FAR.val / 4)
    (hka_probes : 2 ≤ c.settings.keep_alive_probes.val ∧ c.settings.keep_alive_probes.val ≤ 127)
    (hidle_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (hlis_wake : c.state = .Listen → c.timers.wake = seq.FAR)
    (hwake_eq : c.timers.wake.val =
      min c.timers.retransmit.val (min c.timers.ack.val
        (min c.timers.time_wait.val (min c.timers.persist.val c.timers.idle.val))))
    (hiss_le : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (hrto : HasFourTuple c.state → 1000 ≤ c.rtt.rto.val)
    (huna_le : HasFourTuple c.state → c.retrans.una_since.val ≤ c.now.val)
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val)
    (hout_sync : HasFourTuple c.state → c.send.una.val < c.send.max.val → c.idle = conn.Idle.On →
      c.outstanding_since = c.retrans.una_since)
    (hidle_dl :
      c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val ∧
      (c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.Off →
        c.keep_alive_at = seq.FAR ∧ c.user_timeout_at = seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.On →
        c.keep_alive_at.val = keepAliveDeadline c ∧ c.user_timeout_at.val = userTimeoutDeadline c) ∧
      KaOwedDue c)
    (hut_val : c.user_timeout_at ≠ seq.FAR →
      c.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c.state ∧
      (c.send.una.val < c.send.max.val ∨ (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val)))
    (hidle_pos : c.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c ∧ ∃ t_arm, t_arm ≤ c.now.val ∧ t_arm < c.timers.idle.val) :
    ∃ c' : conn.Conn B E,
      conn.Conn.apply_setting bR bM eR eM c setting = ok c' ∧
      SettingWf c c' setting ∧
      SettingReadsStep c c' setting := by
  obtain ⟨c', hset, hpres, hreads⟩ := apply_setting_spec bR bM eR eM c setting hiss_le
  refine ⟨c', hset, ?_, hreads⟩
  have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
  have hlis_of_wake : c.state = .Listen →
      c.timers.retransmit = seq.FAR ∧ c.timers.persist = seq.FAR ∧
      c.timers.time_wait = seq.FAR ∧ c.timers.ack = seq.FAR := by
    intro hlis
    have hw := hlis_wake hlis
    have hwv : c.timers.wake.val = U64.max := by rw [hw, hfar_val]
    rw [hwv] at hwake_eq
    have h1 : c.timers.retransmit.val ≤ U64.max := by scalar_tac
    have h2 : c.timers.ack.val ≤ U64.max := by scalar_tac
    have h3 : c.timers.time_wait.val ≤ U64.max := by scalar_tac
    have h4 : c.timers.persist.val ≤ U64.max := by scalar_tac
    have h5 : c.timers.idle.val ≤ U64.max := by scalar_tac
    exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega),
           UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩
  have hdl_of_eq_idle : ∀ c0 : conn.Conn B E,
      c0.state = c.state → c0.send = c.send → c0.rtt = c.rtt →
      c0.idle = c.idle → c0.keep_alive_ms = c.keep_alive_ms →
      c0.user_timeout_ms = c.user_timeout_ms → c0.keep_alive_owed = c.keep_alive_owed →
      c0.keep_alive_from = c.keep_alive_from → c0.keep_alive_at = c.keep_alive_at →
      c0.user_timeout_at = c.user_timeout_at → c0.last_heard = c.last_heard →
      c0.outstanding_since = c.outstanding_since → c0.probes_unanswered = c.probes_unanswered →
      c0.probe_answered = c.probe_answered → c0.timers = c.timers → c0.now = c.now →
      c0.last_keep_alive = c.last_keep_alive →
      (hka_intvl_eq : c0.settings.keep_alive_intvl_ms = c.settings.keep_alive_intvl_ms := by rfl) →
      (hopen_eq : c0.incarnation.opened = c.incarnation.opened := by rfl) →
      (hretrans_eq : c0.incarnation.retrans = c.incarnation.retrans := by rfl) →
      (hmask_eq : (c0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by rfl) →
      (howes : c.owes = true → c0.owes = true := by exact id) →
      (c0.timers.idle.val = min c0.keep_alive_at.val c0.user_timeout_at.val ∧
       (c0.keep_alive_ms = seq.FAR → c0.keep_alive_owed = conn.KeepAlive.No) ∧
       (c0.idle = conn.Idle.Off →
         c0.keep_alive_at = seq.FAR ∧ c0.user_timeout_at = seq.FAR ∧ c0.keep_alive_owed = conn.KeepAlive.No) ∧
       (c0.idle = conn.Idle.On →
         c0.keep_alive_at.val = keepAliveDeadline c0 ∧ c0.user_timeout_at.val = userTimeoutDeadline c0) ∧
       KaOwedDue c0) ∧
      (c0.user_timeout_at ≠ seq.FAR →
        c0.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c0.state ∧
        (c0.send.una.val < c0.send.max.val ∨ (c0.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c0.probes_unanswered.val))) ∧
      (c0.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c0 ∧ ∃ t_arm, t_arm ≤ c0.now.val ∧ t_arm < c0.timers.idle.val) := by
    intro c0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hka_intvl_eq hopen_eq hretrans_eq hmask_eq
      howes
    have hka_d : keepAliveDeadline c0 = keepAliveDeadline c := by
      unfold keepAliveDeadline; rw [h1, h2, h3, h5, h7, h8, h11, h13, h17, hka_intvl_eq]
    have hho_d : TcpEffect.halfOpenPassive c0 = TcpEffect.halfOpenPassive c := by
      simp only [TcpEffect.halfOpenPassive, TcpEffect.inSynReceived,
        TcpLayerReturnsToListen.returnsToListen, TcpLayerReturnsToListen.openedPassive,
        TcpLayerReturnsToListen.noFin, show c0.incarnation.state = c.incarnation.state from h1,
        hopen_eq, show c0.incarnation.send = c.incarnation.send from h2]
    have hcnt_eq := congrArg conn.RetransLimits.retransmissions hretrans_eq
    have hrt_eq : TcpEffect.resendUntil c0 = TcpEffect.resendUntil c :=
      TcpEffect.resendUntil_congr (congrArg conn.Timers.retransmit h15)
        (congrArg TcpEffect.resendLimits hretrans_eq)
    have hleft_eq : TcpEffect.resendLeft c0 = TcpEffect.resendLeft c :=
      TcpEffect.resendLeft_congr (congrArg conn.Sending.una h2) (congrArg conn.Sending.next h2) hmask_eq
    have hut_d : userTimeoutDeadline c0 = userTimeoutDeadline c := by
      unfold userTimeoutDeadline; rw [h1, h2, h3, h5, h6, h8, h11, h12, h13, h14, hho_d, hcnt_eq, hrt_eq, hleft_eq]
    have hie : IdleEligibleOrUserTimeoutActive c0 ↔ IdleEligibleOrUserTimeoutActive c := by
      unfold IdleEligibleOrUserTimeoutActive; rw [h1, h2, h4, h5, h6, h7, h9, h10, h13, h14]
    refine ⟨⟨by rw [h15, h9, h10]; exact hidle_dl.1,
             by rw [h5, h7]; exact hidle_dl.2.1,
             by rw [h4, h9, h10, h7]; exact hidle_dl.2.2.1,
             fun hon => by rw [h9, h10, hka_d, hut_d]; exact hidle_dl.2.2.2.1 (h4 ▸ hon),
             KaOwedDue.frame hidle_dl.2.2.2.2 h7 (by rw [h2]) (by rw [h2]) h8 h5 h17 (by rw [h3])
               (le_of_eq (by rw [h16])) h13 (fun k st => (k (h1 ▸ st)).imp howes (by rw [hmask_eq]; exact id))⟩,
            fun hne => by rw [h6, h1, h2, h5, h13]; exact hut_val (h10 ▸ hne),
            fun hne => by
              obtain ⟨he, ta, hta, hlt⟩ := hidle_pos (h15 ▸ hne)
              exact ⟨hie.mpr he, ta, by rw [h16]; exact hta, by rw [h15]; exact hlt⟩⟩
  cases setting with
  | Nagle on =>
    simp only [conn.Conn.apply_setting_eq, TcpEffect.set_nagle_eq] at hset
    cases on with
    | true =>
      simp only [↓reduceIte, bind_ok] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hset
      simp only [TcpEffect.release_nagle_eq, TcpEffect.nagleReleased, TcpEffect.nagleCanSend] at hset
      have hfin_nag : ∀ (st : conn.State) (hst : c.state = st) (ow ch : Bool),
          c' = { c with incarnation.state := st, owes := ow, changed := ch, settings.nagle := .Off } →
          (c.owes = true → ow = true) →
          SettingWf c c' (.Nagle false) := by
        intro st hst ow ch hceq how
        subst hceq
        have hdl := hdl_of_eq_idle { c with incarnation.state := st, owes := ow, changed := ch, settings.nagle := .Off }
          hst.symm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (howes := how)
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          (fun hft => hout_sync (hst.symm ▸ hft)), fun _ h => h,
          ⟨by simpa [coldTx, hst] using hcms.1, by simpa [coldRx, hst] using hcms.2⟩,
          hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, (fun h => hlis_wake (hst.symm ▸ h)),
          (fun hft => htimes (hst.symm ▸ hft)),
          hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
          (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
      cases hst : c.state <;> (
        simp only [hst, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte] at hset
        try (split at hset)
        all_goals refine hfin_nag _ hst _ _ (by rw [← hst]; exact (ok_inj hset).symm) ?_
        all_goals first | exact id | exact fun _ => rfl)
  | R2Ms ms =>
    rw [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    rw [conn.Conn.set_r2_eq] at hset
    generalize (!_ && _) = again at hset
    obtain rfl := ok_inj hset
    have hdl := hdl_of_eq_idle { c with settings.r2_ms := ms, owes := c.owes || again }
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (howes := fun owed => Bool.or_eq_true_iff.mpr (.inl owed))
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
      hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
      (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
  | R1Ms _ | FinTimeoutMs _ =>
    rewrite [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    try rw [TcpEffect.set_fin_timeout_eq bR bM eR eM _ _] at hset
    obtain rfl := ok_inj hset
    have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
      hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
      (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
  | UserTimeoutMs ms =>
    rewrite [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    match (TcpEffect.set_user_timeout_effect bR bM eR eM c ms c').mp hset with
    | .done (started := started) (clamped := clamped) (startKeeping := hsk) (clamp := hcl)
        (settle := hsettle) (arm := harm) .. =>
      obtain ⟨c1, hc1, h1_st, h1_now, h1_snd, h1_ret, h1_ka, _, h1_ad, h1_ch, h1_nag, h1_cc, h1_rep,
          h1_tos, h1_hl, h1_ecn, h1_ot, h1_hrx, h1_lrx, h1_karn, h1_pa, h1_tim, h1_cms, h1_kow, h1_ple, h1_clear,
          h1_lh, h1_kaf, h1_os, h1_tm, h1_cfg, h1_sc, h1_due⟩ :=
        start_keeping_wf bR bM eR eM c hcms hidle_dl.2.1 huna_le htimes hout_sync
      rw [hc1] at hsk
      obtain rfl := ok_inj hsk
      obtain ⟨i2, hi2, hi2_far, hi2_fin⟩ := clamp_idle_ms_spec ms
      rw [hi2] at hcl
      obtain rfl := ok_inj hcl
      let p : U64 × U64 :=
        if c1.user_timeout_ms = seq.FAR then
          (c1.now, if c1.send.max > c1.send.una then c1.retrans.una_since else c1.now)
        else (c1.last_heard, c1.outstanding_since)
      have hbefore : TcpEffect.setUserTimeoutBeforeSettle c1 i2 =
          { c1 with
            owes := match c1.incarnation.state with | .Closed => c1.owes | _ => true
            settings.user_timeout_ms := i2
            incarnation.last_heard := p.1
            incarnation.outstanding_since := p.2 } := by
        unfold TcpEffect.setUserTimeoutBeforeSettle
        dsimp only [p, conn.Conn.user_timeout_ms, conn.Conn.send, conn.Conn.retrans,
          conn.Conn.last_heard, conn.Conn.outstanding_since]
        by_cases huf : c1.settings.user_timeout_ms = seq.FAR <;> simp [huf] <;> rfl
      have hp_le : HasFourTuple c1.state → p.1.val ≤ c1.now.val ∧ p.2.val ≤ c1.now.val := by
        intro hft; dsimp only [p]
        by_cases huf : c1.user_timeout_ms = seq.FAR
        · simp only [huf, ↓reduceIte]
          by_cases hgt : c1.send.max > c1.send.una
          · simp only [hgt, ↓reduceIte]; exact ⟨Nat.le_refl _, by rw [h1_ret, h1_now]; exact huna_le (h1_st ▸ hft)⟩
          · simp only [hgt, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · simp only [huf, ↓reduceIte]; exact ⟨(h1_tm hft).2.2, (h1_tm hft).2.1⟩
      have hp_lh : p.1 = c.now ∨ (c.idle = conn.Idle.On ∧ p.1 = c.last_heard) := by
        dsimp only [p]
        by_cases huf : c1.user_timeout_ms = seq.FAR
        · simp only [huf, ↓reduceIte]; exact Or.inl h1_now
        · simp only [huf, ↓reduceIte]; exact h1_lh
      have hp_os : HasFourTuple c1.state → c1.send.una.val < c1.send.max.val → p.2 = c1.retrans.una_since := by
        intro hft hlt; dsimp only [p]
        by_cases huf : c1.user_timeout_ms = seq.FAR
        · have hgt : c1.send.max > c1.send.una := hlt
          simp only [huf, hgt, ↓reduceIte]
        · simp only [huf, ↓reduceIte]; exact h1_os hft hlt
      have hi2_fin' : ms ≠ seq.FAR → i2.val = tcpClampIdleMs ms.val := fun h => by
        rw [hi2_fin h]; unfold tcpClampIdleMs; split_ifs <;> omega
      have hi2_wf : i2 = seq.FAR ∨ (1 ≤ i2.val ∧ i2.val ≤ seq.FAR.val / 4) := by
        by_cases hf : ms = seq.FAR
        · exact Or.inl (hi2_far hf)
        · right
          have hv := hi2_fin hf
          have hmax : U64.max = 18446744073709551615 := U64.max_eq
          rw [hv, hfar_val, hmax]
          split_ifs <;> omega
      have hi2_far_iff : i2 = seq.FAR ↔ ms = seq.FAR := by
        constructor
        · intro hif; by_contra hne
          have hv := hi2_fin' hne
          have hlt : tcpClampIdleMs ms.val < seq.FAR.val := by
            unfold tcpClampIdleMs; rw [hfar_val]
            have hmax : U64.max = 18446744073709551615 := U64.max_eq
            rw [hmax]
            split_ifs <;> omega
          have : i2.val = seq.FAR.val := congrArg UScalar.val hif
          omega
        · exact hi2_far
      let c2 : conn.Conn B E :=
        { c1 with
          owes := match c1.incarnation.state with | .Closed => c1.owes | _ => true
          settings.user_timeout_ms := i2
          incarnation.last_heard := p.1
          incarnation.outstanding_since := p.2 }
      rw [hbefore] at hsettle
      obtain ⟨idl, hsidl, hidl_iff⟩ := settle_idle_wf bR bM eR eM c2
      rw [hsidl] at hsettle
      obtain rfl := ok_inj hsettle
      have hc2_tm : HasFourTuple c1.state →
          c1.keep_alive_from.val ≤ c1.now.val ∧ p.2.val ≤ c1.now.val ∧ p.1.val ≤ c1.now.val :=
        fun hft => ⟨(h1_tm hft).1, (hp_le hft).2, (hp_le hft).1⟩
      obtain ⟨ka, ut, idle1, w, harm_eq, hmin, hw, hcl_w, hkow', hoff', hka_dl, hut_dl, hut_v, hpos⟩ :=
        arm_idle_full_spec bR bM eR eM
          { c2 with incarnation.idle := idl } (by simpa [c2, h1_ka] using hka_ms) hi2_wf hidl_iff
          (by simpa [c2] using h1_kow) (by intro hft; rw [h1_snd]; exact hiss_le (h1_st ▸ hft)) hc2_tm
          (Or.inr (Or.inl (by simpa [c2, h1_cfg] using hka_intvl.1)))
      rw [harm_eq] at harm
      obtain rfl := ok_inj harm
      refine ⟨hpres, by simpa [c2] using congrArg conn.Reports.urgent_remaining h1_rep,
        by simpa [c2] using congrArg conn.RetransLimits.probe_since h1_ret,
        by simpa [c2] using h1_hrx, by simpa [c2] using h1_lrx,
        by simpa [c2] using congrArg conn.EcnState.ece_owed h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.cwr_owed h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.reduced_until h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.timer_hold h1_ecn,
        by simpa [c2] using h1_karn, by simpa [c2] using h1_pa, h1_ple, h1_clear, (fun _ => h1_ka),
        (fun _ => hp_lh), (fun _ => h1_kaf), (fun hft hlt _ => hp_os hft hlt),
        (fun _ h => by simpa [c2, h1_cfg] using h),
        h1_cms, by simpa [c2, h1_ad] using hack_le, by simpa [c2, h1_ch, h1_cfg] using hchal_le,
        by simpa [c2, h1_ka] using hka_ms, hi2_wf,
        by simpa [c2, h1_cfg] using hka_intvl, by simpa [c2, h1_cfg] using hka_probes,
        hidl_iff, ?_, hc2_tm,
        ⟨hmin, hkow', hoff', fun _ => ⟨hka_dl, hut_dl⟩,
          KaOwedDue.frame (h1_due hidle_dl.2.2.2.2) rfl rfl rfl rfl rfl rfl rfl (le_refl _)
            (ready := fun _ st => .inl (by
              have st : TcpEffect.KeepAliveEligible c1.incarnation.state := st
              rcases st with h | h | h <;> simp [c2, h]))⟩, hut_v, hpos,
        by simpa [c2] using h1_nag, by simpa [c2] using congrArg conn.Settings.algorithm h1_cfg,
        by simpa [c2] using congrArg conn.Settings.r2_ms h1_cfg,
        (fun ms' h => by cases h; dsimp only [c2]; exact ⟨hi2_far_iff, hi2_fin'⟩),
        (fun h => False.elim (h ms rfl)),
        (fun _ h => by cases h), (fun _ => h1_ka),
        by simpa [c2] using congrArg conn.Settings.reports h1_cfg,
        by simpa [c2] using h1_tos, by simpa [c2] using h1_hl,
        fun _ => ⟨by simp [c2, TcpLayerUser.connSynTimestampOffer, h1_cfg, h1_sc], by simpa [c2] using congrArg conn.EcnState.enabled h1_ecn⟩,
          fun _ offered => by simpa [c2, TcpLayerUser.connSynTimestampOffer, h1_cfg, h1_sc] using offered,
          by simpa [c2] using congrArg conn.SendCold.ts_offset h1_sc⟩
      intro hlis
      have hlis_c : c.state = .Listen := h1_st ▸ hlis
      obtain ⟨h1, h2, h3, h4⟩ := hlis_of_wake hlis_c
      have hi_far : idle1 = seq.FAR := (hcl_w (Or.inr hlis)).2.2
      apply UScalar.eq_of_val_eq
      dsimp only
      rw [hw, h1_tim, h1, h2, h3, h4, hi_far]
      simp
  | KeepAliveMs ms =>
    rewrite [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    match (TcpEffect.set_keep_alive_effect bR bM eR eM c ms c').mp hset with
    | .done (started := started) (clamped := clamped) (startKeeping := hsk) (clamp := hcl)
        (settle := hsettle) (arm := harm) .. =>
      obtain ⟨c1, hc1, h1_st, h1_now, h1_snd, h1_ret, _, h1_ut, h1_ad, h1_ch, h1_nag, h1_cc, h1_rep,
          h1_tos, h1_hl, h1_ecn, h1_ot, h1_hrx, h1_lrx, h1_karn, h1_pa, h1_tim, h1_cms, _, h1_ple, _,
          h1_lh, h1_kaf, h1_os, h1_tm, h1_cfg, h1_sc, h1_due⟩ :=
        start_keeping_wf bR bM eR eM c hcms hidle_dl.2.1 huna_le htimes hout_sync
      rw [hc1] at hsk
      obtain rfl := ok_inj hsk
      obtain ⟨i1, hi1, hi1_far, hi1_fin⟩ := clamp_idle_ms_spec ms
      rw [hi1] at hcl
      obtain rfl := ok_inj hcl
      let p : U8 × U64 :=
        (if c1.keep_alive_ms = seq.FAR ∨ ms = seq.FAR then 0#u8 else c1.probes_unanswered,
         if c1.keep_alive_ms = seq.FAR then c1.now else c1.keep_alive_from)
      have hkf_le : HasFourTuple c1.state → p.2.val ≤ c1.now.val := by
        intro hft
        dsimp only [p]; split
        · exact Nat.le_refl _
        · exact (h1_tm hft).1
      have hkf_ple : p.1.val ≤ c.probes_unanswered.val := by
        dsimp only [p]; split
        · exact Nat.zero_le _
        · exact h1_ple
      have hkf_kaf : p.2 = c.now ∨ (c.idle = conn.Idle.On ∧ p.2 = c.keep_alive_from) := by
        dsimp only [p]; split
        · exact Or.inl h1_now
        · exact h1_kaf
      have hi1_fin' : ms ≠ seq.FAR → i1.val = tcpClampIdleMs ms.val := fun h => by
        rw [hi1_fin h]; unfold tcpClampIdleMs; split_ifs <;> omega
      have hi1_wf : i1 = seq.FAR ∨ (1 ≤ i1.val ∧ i1.val ≤ seq.FAR.val / 4) := by
        by_cases hf : ms = seq.FAR
        · exact Or.inl (hi1_far hf)
        · right
          have hv := hi1_fin hf
          have hmax : U64.max = 18446744073709551615 := U64.max_eq
          rw [hv, hfar_val, hmax]
          split_ifs <;> omega
      have hi1_far_iff : i1 = seq.FAR ↔ ms = seq.FAR := by
        constructor
        · intro hif; by_contra hne
          have hv := hi1_fin' hne
          have hlt : tcpClampIdleMs ms.val < seq.FAR.val := by
            unfold tcpClampIdleMs; rw [hfar_val]
            have hmax : U64.max = 18446744073709551615 := U64.max_eq
            rw [hmax]
            split_ifs <;> omega
          have : i1.val = seq.FAR.val := congrArg UScalar.val hif
          omega
        · exact hi1_far
      let c2 : conn.Conn B E :=
        { c1 with
          owes := match c1.incarnation.state with | .Closed => c1.owes | _ => true
          settings.keep_alive_ms := i1
          incarnation := { c1.incarnation with
            keep_alive_owed := .No, probes_unanswered := p.1, keep_alive_from := p.2 } }
      change alive.Conn.settle_idle bR bM eR eM c2 = ok _ at hsettle
      obtain ⟨idl, hsidl, hidl_iff⟩ := settle_idle_wf bR bM eR eM c2
      rw [hsidl] at hsettle
      obtain rfl := ok_inj hsettle
      have hc2_tm : HasFourTuple c1.state →
          p.2.val ≤ c1.now.val ∧ c1.outstanding_since.val ≤ c1.now.val ∧ c1.last_heard.val ≤ c1.now.val :=
        fun hft => ⟨hkf_le hft, (h1_tm hft).2.1, (h1_tm hft).2.2⟩
      obtain ⟨ka, ut, idle1, w, harm_eq, hmin, hw, hcl_w, hkow', hoff', hka_dl, hut_dl, hut_v, hpos⟩ :=
        arm_idle_full_spec bR bM eR eM
          { c2 with incarnation.idle := idl } hi1_wf (by simpa [c2, h1_ut] using hut_ms) hidl_iff
          (fun _ => rfl) (by intro hft; rw [h1_snd]; exact hiss_le (h1_st ▸ hft)) hc2_tm
          (Or.inr (Or.inl (by simpa [c2, h1_cfg] using hka_intvl.1)))
      rw [harm_eq] at harm
      obtain rfl := ok_inj harm
      refine ⟨hpres, by simpa [c2] using congrArg conn.Reports.urgent_remaining h1_rep,
        by simpa [c2] using congrArg conn.RetransLimits.probe_since h1_ret,
        by simpa [c2] using h1_hrx, by simpa [c2] using h1_lrx,
        by simpa [c2] using congrArg conn.EcnState.ece_owed h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.cwr_owed h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.reduced_until h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.timer_hold h1_ecn,
        by simpa [c2] using h1_karn, by simpa [c2] using h1_pa, hkf_ple, (fun _ => rfl), (fun h => by cases h),
        (fun _ => h1_lh), (fun _ => hkf_kaf), (fun hft hlt _ => h1_os hft hlt),
        (fun _ h => by simpa [c2, h1_cfg] using h),
        h1_cms, by simpa [c2, h1_ad] using hack_le, by simpa [c2, h1_ch, h1_cfg] using hchal_le,
        hi1_wf, by simpa [c2, h1_ut] using hut_ms,
        by simpa [c2, h1_cfg] using hka_intvl, by simpa [c2, h1_cfg] using hka_probes,
        hidl_iff, ?_, hc2_tm,
        ⟨hmin, hkow', hoff', fun _ => ⟨hka_dl, hut_dl⟩, KaOwedDue.of_no rfl⟩, hut_v, hpos,
        by simpa [c2] using h1_nag, by simpa [c2] using congrArg conn.Settings.algorithm h1_cfg,
        by simpa [c2] using congrArg conn.Settings.r2_ms h1_cfg,
        (fun _ h => by cases h), (fun _ => h1_ut),
        (fun ms' h => by cases h; dsimp only [c2]; exact ⟨hi1_far_iff, hi1_fin'⟩),
        (fun h => False.elim (h ms rfl)),
        by simpa [c2] using congrArg conn.Settings.reports h1_cfg,
        by simpa [c2] using h1_tos, by simpa [c2] using h1_hl,
        fun _ => ⟨by simp [c2, TcpLayerUser.connSynTimestampOffer, h1_cfg, h1_sc], by simpa [c2] using congrArg conn.EcnState.enabled h1_ecn⟩,
          fun _ offered => by simpa [c2, TcpLayerUser.connSynTimestampOffer, h1_cfg, h1_sc] using offered,
          by simpa [c2] using congrArg conn.SendCold.ts_offset h1_sc⟩
      intro hlis
      have hlis_c : c.state = .Listen := h1_st ▸ hlis
      obtain ⟨h1, h2, h3, h4⟩ := hlis_of_wake hlis_c
      have hi_far : idle1 = seq.FAR := (hcl_w (Or.inr hlis)).2.2
      apply UScalar.eq_of_val_eq
      dsimp only
      rw [hw, h1_tim, h1, h2, h3, h4, hi_far]
      simp
  | KeepAliveIntvlMs ms =>
    rewrite [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    rw [TcpEffect.set_keep_alive_intvl_eq] at hset
    obtain rfl := ok_inj hset
    let i1 := TcpEffect.clampedKeepAliveIntvlMs ms
    let next : conn.Conn B E :=
      { c with settings := { c.settings with keep_alive_intvl_ms := i1 } }
    have hi1_wf : 1 ≤ next.settings.keep_alive_intvl_ms.val ∧
        next.settings.keep_alive_intvl_ms.val ≤ seq.FAR.val / 4 := by
      have hm : TcpEffect.maxIdleMs.val = seq.FAR.val / 4 := by
        rw [TcpEffect.maxIdleMs_val, hfar_val]
      have hz : (1#u64 : U64).val = 1 := rfl
      have hfar4 : 1 ≤ seq.FAR.val / 4 := by rw [hfar_val, U64.max_eq]; omega
      change 1 ≤ i1.val ∧ i1.val ≤ seq.FAR.val / 4
      unfold i1 TcpEffect.clampedKeepAliveIntvlMs
      split_ifs with h0 hgt
      · omega
      · rw [hm]; omega
      · have h0v : ms.val ≠ 0 := fun hv => h0 (UScalar.eq_of_val_eq hv)
        have hgtv : ¬ (ms.val > TcpEffect.maxIdleMs.val) := hgt
        rw [hm] at hgtv; omega
    change SettingPreserves c (if TcpLayerIdleOn.idleOn next then TcpEffect.armed next else next) at hpres
    change SettingWf c (if TcpLayerIdleOn.idleOn next then TcpEffect.armed next else next) _
    by_cases hi : TcpLayerIdleOn.idleOn next = true
    · obtain ⟨ka, ut, idle1, w, harm_eq, hmin, hw, hcl_w, hkow', hoff', hka_dl, hut_dl, hut_v, hpos⟩ :=
        arm_idle_full_spec bR bM eR eM next hka_ms hut_ms hidle_iff hidle_dl.2.1 hiss_le htimes
          (Or.inr (Or.inl hi1_wf.1))
      rw [TcpEffect.arm_idle_eq] at harm_eq
      simp only [ite_eq_left hi] at hpres ⊢
      rw [ok_inj harm_eq] at hpres ⊢
      refine ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, hchal_le,
        hka_ms, hut_ms, hi1_wf, hka_probes, hidle_iff, ?_, htimes,
        ⟨hmin, hkow', hoff', fun _ => ⟨hka_dl, hut_dl⟩,
          KaOwedDue.frame hidle_dl.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl (le_refl _)⟩, hut_v, hpos,
        rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ offer => offer, rfl⟩
      intro hlis
      obtain ⟨h1, h2, h3, h4⟩ := hlis_of_wake hlis
      have hi_far : idle1 = seq.FAR := (hcl_w (Or.inr hlis)).2.2
      apply UScalar.eq_of_val_eq
      dsimp only
      rw [hw, h1, h2, h3, h4, hi_far]
      simp
    · have hi_off : c.idle = conn.Idle.Off := by
        cases hcid : c.idle with
        | Off => rfl
        | On => exact absurd (show TcpLayerIdleOn.idleOn next = true by simp [TcpLayerIdleOn.idleOn, next, conn.Conn.idle, hcid]) hi
      obtain ⟨hka_f, hut_f, hkow_f⟩ := hidle_dl.2.2.1 hi_off
      have hidle_f : c.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [hidle_dl.1, hka_f, hut_f, Nat.min_self]
      simp only [ite_eq_right hi] at hpres ⊢
      refine ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => by rw [show c.idle = conn.Idle.Off from hi_off] at hon; cases hon),
        (fun hon => by rw [show c.idle = conn.Idle.Off from hi_off] at hon; cases hon),
        hout_sync, fun _ h => h, hcms, hack_le, hchal_le,
        hka_ms, hut_ms, hi1_wf, hka_probes, hidle_iff, hlis_wake, htimes,
        ⟨hidle_dl.1, hidle_dl.2.1, hidle_dl.2.2.1,
          (fun hon => by rw [hi_off] at hon; cases hon),
          KaOwedDue.of_no hkow_f⟩,
        (fun h => absurd hut_f h), (fun h => absurd hidle_f h),
        rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ offer => offer, rfl⟩
  | KeepAliveProbes n =>
    rewrite [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    rw [TcpEffect.set_keep_alive_probes_eq] at hset
    obtain rfl := ok_inj hset
    have hpr_wf : 2 ≤ (TcpEffect.clampedKeepAliveProbes n).val ∧
        (TcpEffect.clampedKeepAliveProbes n).val ≤ 127 := by
      unfold TcpEffect.clampedKeepAliveProbes
      split_ifs with hlt hgt <;> try decide
      have h1 : ¬ (n.val < 2) := by simpa [UScalar.lt_equiv] using hlt
      have h2 : ¬ (n.val > 127) := by simpa [UScalar.lt_equiv] using hgt
      omega
    have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hpr_wf, hidle_iff,
      hlis_wake, htimes, hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
      (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ offer => offer, rfl⟩
  | Reports on =>
    rewrite [conn.Conn.apply_setting_eq] at hset; dsimp only at hset
    rewrite [conn.Conn.set_reports_eq] at hset
    cases hrep : c.settings.reports with
    | Off =>
      cases on with
      | true =>
        simp only [hrep, Bool.and_true, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, (fun h _ => False.elim (Bool.false_ne_true h)),
          ⟨hcms.1, fun hrx => hcms.2 (by
            cases h1 : c.retrans.r1_advised
            · simpa [coldRx, h1] using hrx
            · simp [coldRx, h1])⟩,
          hack_le, hchal_le,
          hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes, hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl,
          (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl,
          fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
      | false =>
        simp only [hrep, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, (fun _ h => by cases h), hcms, hack_le, hchal_le,
          hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes, hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl,
          (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl,
          fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
    | On =>
      cases on <;> (
        simp only [hrep, Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, (fun _ _ => hrep), hcms, hack_le, hchal_le,
          hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes, hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl,
          (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl,
          fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩)
  | Tos v =>
    obtain ⟨mask, run, kept, sound⟩ := apply_setting_tos_readback bR bM eR eM c v
    obtain rfl := ok_inj (run.symm.trans hset)
    have dl := hdl_of_eq_idle { c with settings.tos := v &&& 252#u8, incarnation.cold_mask := mask }
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hmask_eq := kept)
    have timers := (TcpLayerRowTimers.RowTimers.mk dl.2.1 dl.2.2 dl.1 hwake_eq).unblocked
      ⟨hka_ms, hut_ms, fun four => ⟨hiss_le four, (htimes four).1, (htimes four).2.1, (htimes four).2.2, hrto four⟩⟩
    have listen (at_ : c.state = .Listen) := (congrArg conn.Timers.wake (TcpLayerRowTimers.unblocked_timers
      (row := { c with settings.tos := v &&& 252#u8, incarnation.cold_mask := mask })
      fun syn => by cases at_.symm.trans syn)).trans (hlis_wake at_)
    have sound := TcpLayerTopTimersDeferred.walkRow_cold_mask_sound true _ sound
    change ColdMaskSound (TcpEffect.clearDeferredRow _) at sound
    obtain ⟨_, _, frame⟩ := TcpEffect.clearDeferredRow_frame
      { c with settings.tos := v &&& 252#u8, incarnation.cold_mask := mask }
    rw [frame] at hpres timers listen sound ⊢
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, sound, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, listen, htimes,
      timers.idle_deadlines_exact, timers.user_timeout_valid, timers.idle_positive_and_eligible, rfl, rfl, rfl,
      (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl⟩, fun _ offered => offered, rfl⟩
  | HopLimit hl =>
    cases hl with
    | Default =>
      rewrite [conn.Conn.apply_setting_eq] at hset
      dsimp only at hset
      rewrite [conn.Conn.set_hop_limit_eq] at hset
      obtain ⟨m, hm, kept⟩ := refresh_cold_mask_spec bR bM eR eM { c with settings.hop_limit := none }
      have hsound := refresh_cold_mask_sound bR bM eR eM { c with settings.hop_limit := none } m hm
      simp only [hm, bind_ok] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle { c with settings.hop_limit := none, incarnation.cold_mask := m }
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hmask_eq := kept)
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hsound, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
    | Set v =>
      rewrite [conn.Conn.apply_setting_eq] at hset
      dsimp only at hset
      rewrite [conn.Conn.set_hop_limit_eq] at hset
      by_cases hv : v = 0#u8
      · simp only [hv, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
          hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
          (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, by simp [hv], fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
      · simp only [hv, ↓reduceIte] at hset
        obtain ⟨m, hm, kept⟩ := refresh_cold_mask_spec bR bM eR eM { c with settings.hop_limit := some v }
        have hsound := refresh_cold_mask_sound bR bM eR eM { c with settings.hop_limit := some v } m hm
        simp only [hm, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle { c with settings.hop_limit := some v, incarnation.cold_mask := m }
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hmask_eq := kept)
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, fun _ h => h, hsound, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
          hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
          (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, by simp [hv], fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
  | Timestamps on =>
    have run : conn.Conn.set_timestamps bR bM eR eM c on = ok c' := hset
    have setRun := run
    have wireOffer : TcpLayerUser.connSynOfferUnsettled c' = true →
        TcpLayerUser.connSynTimestampOffer c' = TcpLayerUser.connSynTimestampOffer c := by
      intro hopen
      have hcross := congrArg conn.SendCold.crossing hpres.send_cold
      change c'.send_cold.crossing = c.send_cold.crossing at hcross
      have hbefore : TcpLayerUser.connSynOfferUnsettled c = true := by
        rw [TcpLayerUser.connSynOfferUnsettled_iff, ← hpres.state, ← hpres.send, ← hcross,
          ← TcpLayerUser.connSynOfferUnsettled_iff]
        exact hopen
      have same := TcpLayerUser.set_timestamps_preserves_unsettled_syn_offer bR bM eR eM c c' on
        hbefore run
      simpa only [TcpLayerUser.syn_timestamp_offer_readback, ok.injEq] using same
    rw [TcpLayerUser.set_timestamps_readback] at run
    obtain rfl := ok_inj run
    have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
      hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
      (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun hopen => ⟨wireOffer hopen, rfl⟩,
      fun notOn offered => TcpLayerUser.set_timestamps_offer_le bR bM eR eM c _ on setRun
        (by cases on; rfl; exact absurd rfl notOn) offered, rfl⟩
  | Ecn on =>
    let offer : conn.Ecn := if on then .On else .Off
    let requested := { c with settings.offer_ecn := offer }
    let wire := { requested with incarnation.ecn.enabled := offer }
    let updateWire : Bool := match c.incarnation.state with
      | .Closed | .Listen => true
      | .SynSent => decide (c.incarnation.send.max = c.incarnation.send.iss)
      | _ => false
    have readback : conn.Conn.apply_setting bR bM eR eM c (.Ecn on) =
        if updateWire = true then conn.Conn.refresh_cold_mask bR bM eR eM wire else ok requested :=
      apply_setting_ecn_readback bR bM eR eM c on
    by_cases hu : updateWire = true
    · rw [readback, ite_eq_left hu] at hset
      obtain ⟨mask, run, kept⟩ := refresh_cold_mask_spec bR bM eR eM wire
      rw [run] at hset
      obtain rfl := ok_inj hset
      have sound := refresh_cold_mask_sound bR bM eR eM _ mask run
      have hdl := hdl_of_eq_idle { wire with incarnation.cold_mask := mask }
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hmask_eq := kept)
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, sound, hack_le, hchal_le,
        hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun hopen => by
          have hopen' : TcpLayerUser.connSynOfferUnsettled c = true := hopen
          rcases (TcpLayerUser.connSynOfferUnsettled_iff c).mp hopen' with ⟨hs, sent⟩ | ⟨hs, _⟩
          · have state : c.incarnation.state = .SynSent := hs
            have same : c.incarnation.send.max = c.incarnation.send.iss := by
              simpa only [updateWire, state, decide_eq_true_eq] using hu
            have hlt : c.incarnation.send.iss < c.incarnation.send.max := sent
            rw [same] at hlt
            exact (lt_irrefl _ hlt).elim
          · have state : c.incarnation.state = .SynReceived := hs
            simp [updateWire, state] at hu,
        fun _ offered => offered, rfl⟩
    · rw [readback, ite_eq_right hu] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
  | AckDelayMs ms =>
    rewrite [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    by_cases hgt : ms > 200#u64
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have h200 : (200#u64 : U64).val ≤ 200 := by decide
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, h200, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, by scalar_tac, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
  | Cubic on =>
    let chosen : conn.Conn B E := { c with
      settings.algorithm := if on then .Cubic else .Reno
      incarnation.cc := if (match c.settings.algorithm with | .Reno => on | .Cubic => !on) then
        { cubic := congestion.Cubic.INITIAL } else c.incarnation.cc }
    replace hset : conn.Conn.refresh_cold_mask bR bM eR eM chosen = ok c' :=
      (apply_setting_cubic_readback bR bM eR eM c on).symm.trans hset
    cases on <;> (
      obtain ⟨m, hm, kept⟩ := refresh_cold_mask_spec bR bM eR eM chosen
      have hsound := refresh_cold_mask_sound bR bM eR eM chosen m hm
      rw [hm] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle { chosen with incarnation.cold_mask := m }
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hmask_eq := kept)
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hsound, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl,
        (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩)
  | ChallengeAckLimit limit =>
    rewrite [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    rewrite [conn.Conn.set_challenge_ack_limit_eq] at hset
    by_cases hgt : c.challenge.count > limit
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, Nat.le_refl _, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, by scalar_tac, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩
  | ChallengeAckIntervalMs ms =>
    rewrite [conn.Conn.apply_setting_eq] at hset
    dsimp only at hset
    rewrite [conn.Conn.set_challenge_ack_interval_eq] at hset
    split at hset <;> (
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id, (fun _ => rfl),
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hka_intvl, hka_probes, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ offered => offered, rfl⟩)

end TcpLayerTopHandshakeStatusSet
