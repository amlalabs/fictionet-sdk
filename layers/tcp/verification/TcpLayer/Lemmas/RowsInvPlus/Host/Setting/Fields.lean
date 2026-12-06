import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.Host.Setting.Kept
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopRowsInvPlusHost: the records fields of apply_setting and RowRecords from RowStepOk -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section StatusSet
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Every `TcpSetting` variant preserves `SettingRecordsKept`. -/
theorem apply_setting_records_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (hset : conn.Conn.apply_setting bR bM eR eM c setting = ok c') :
    SettingRecordsKept c c' := by
  cases setting with
  | Nagle on =>
    cases on
    · unfold conn.Conn.apply_setting user.Conn.set_nagle user.Conn.release_nagle at hset
      cases hst : c.incarnation.state <;> simp only [hst, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte, bind_ok, uncurry_apply_pair] at hset
      all_goals try split at hset
      all_goals obtain rfl := ok_inj hset; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩
    · simp only [conn.Conn.apply_setting, user.Conn.set_nagle, ↓reduceIte, bind_ok] at hset
      obtain rfl := ok_inj hset; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩
  | R2Ms ms =>
    unfold conn.Conn.apply_setting at hset; obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩
  | R1Ms ms =>
    unfold conn.Conn.apply_setting at hset; obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩
  | UserTimeoutMs ms =>
    unfold conn.Conn.apply_setting alive.Conn.set_user_timeout at hset
    obtain ⟨c1, hsk, hset⟩ := bind_ok_inv hset
    obtain ⟨hk1, hst1, hsnd1, hka1⟩ := settingRecordsKept_start_keeping bR bM eR eM c c1 hsk
    obtain ⟨v, hcl, -, -⟩ := TcpLayerTopHandshakeRowSpecs.clamp_idle_ms_spec ms
    have hiss1 : HasFourTuple c1.state → c1.send.iss.val ≤ c1.send.una.val := by
      rw [hst1, hsnd1]; exact hiss
    dsimp only at hset
    by_cases h1 : c1.settings.user_timeout_ms = seq.FAR <;>
      by_cases h2 : c1.incarnation.send.max > c1.incarnation.send.una
    all_goals
      simp only [h1, h2, ↓reduceIte, bind_ok, uncurry_apply_pair, hcl] at hset
      cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
        Bool.false_eq_true, ↓reduceIte] at hset
      all_goals
        obtain ⟨hk2, hp2, hka2⟩ := settingRecordsKept_arm_after_settle bR bM eR eM _ c'
          (by simpa [hst] using hiss1) hset
        exact ⟨hk2.retry_since.trans hk1.retry_since, hk2.first_handoff.trans hk1.first_handoff, hk2.probe_seen.trans hk1.probe_seen,
          hk2.chal_window.trans hk1.chal_window, Nat.le_trans hk2.chal_count_le hk1.chal_count_le,
          fun hc => (hk1.ka_off_probes (hka1 ▸ hka2.symm.trans hc)).imp id (fun h0 => hp2.trans h0),
          fun h => hk2.limited (hk1.limited h), hk2.probe_at.trans hk1.probe_at, fun h => hk2.iw (hk1.iw h)⟩
  | KeepAliveMs ms =>
    unfold conn.Conn.apply_setting alive.Conn.set_keep_alive at hset
    obtain ⟨c1, hsk, hset⟩ := bind_ok_inv hset
    obtain ⟨hk1, hst1, hsnd1, hka1⟩ := settingRecordsKept_start_keeping bR bM eR eM c c1 hsk
    obtain ⟨v, hcl, -, hcl_fin⟩ := TcpLayerTopHandshakeRowSpecs.clamp_idle_ms_spec ms
    have hiss1 : HasFourTuple c1.state → c1.send.iss.val ≤ c1.send.una.val := by
      rw [hst1, hsnd1]; exact hiss
    dsimp only at hset
    by_cases h1 : c1.settings.keep_alive_ms = seq.FAR
    · simp only [h1, ↓reduceIte, bind_ok, hcl] at hset
      cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
        Bool.false_eq_true, ↓reduceIte] at hset <;>
        (obtain ⟨hk2, hp2, -⟩ := settingRecordsKept_arm_after_settle bR bM eR eM _ c'
          (by simpa [hst] using hiss1) hset;
         exact ⟨hk2.retry_since.trans hk1.retry_since, hk2.first_handoff.trans hk1.first_handoff, hk2.probe_seen.trans hk1.probe_seen,
           hk2.chal_window.trans hk1.chal_window, Nat.le_trans hk2.chal_count_le hk1.chal_count_le,
           fun _ => Or.inr hp2, fun h => hk2.limited (hk1.limited h), hk2.probe_at.trans hk1.probe_at, fun h => hk2.iw (hk1.iw h)⟩)
    · by_cases h2 : ms = seq.FAR
      · simp only [h1, ↓reduceIte, bind_ok, hcl] at hset
        simp only [h2, ↓reduceIte, bind_ok] at hset
        cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
          Bool.false_eq_true, ↓reduceIte] at hset <;>
          (obtain ⟨hk2, hp2, -⟩ := settingRecordsKept_arm_after_settle bR bM eR eM _ c'
            (by simpa [hst] using hiss1) hset;
           exact ⟨hk2.retry_since.trans hk1.retry_since, hk2.first_handoff.trans hk1.first_handoff, hk2.probe_seen.trans hk1.probe_seen,
             hk2.chal_window.trans hk1.chal_window, Nat.le_trans hk2.chal_count_le hk1.chal_count_le,
             fun _ => Or.inr hp2, fun h => hk2.limited (hk1.limited h), hk2.probe_at.trans hk1.probe_at, fun h => hk2.iw (hk1.iw h)⟩)
      · simp only [h1, h2, ↓reduceIte, bind_ok, hcl] at hset
        cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
          Bool.false_eq_true, ↓reduceIte] at hset <;>
          (obtain ⟨hk2, -, hka2⟩ := settingRecordsKept_arm_after_settle bR bM eR eM _ c'
            (by simpa [hst] using hiss1) hset;
           refine ⟨hk2.retry_since.trans hk1.retry_since, hk2.first_handoff.trans hk1.first_handoff, hk2.probe_seen.trans hk1.probe_seen,
             hk2.chal_window.trans hk1.chal_window, Nat.le_trans hk2.chal_count_le hk1.chal_count_le,
             fun hfar => False.elim ?_, fun h => hk2.limited (hk1.limited h), hk2.probe_at.trans hk1.probe_at, fun h => hk2.iw (hk1.iw h)⟩;
           have hv : v = seq.FAR := hka2.symm.trans hfar;
           have hfv := hcl_fin h2;
           have hfv2 : v.val = seq.FAR.val := congrArg UScalar.val hv;
           have hfarv : seq.FAR.val = U64.max := by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax];
           have hmaxv : U64.max = 18446744073709551615 := by simp [U64.max_eq, U64.rMax];
           rw [hmaxv] at hfv hfarv;
           split at hfv <;> omega)
  | Reports on =>
    unfold conn.Conn.apply_setting conn.Conn.set_reports at hset
    cases hr : c.settings.reports <;> cases on <;>
      simp only [hr, bind_ok, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hset <;>
      (obtain rfl := ok_inj hset; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩)
  | Tos v =>
    unfold conn.Conn.apply_setting conn.Conn.set_tos at hset
    simp only [lift, bind_ok] at hset
    obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c' hset
    exact ⟨hk.retry_since, hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes, hk.limited, hk.probe_at, hk.iw⟩
  | HopLimit hl =>
    unfold conn.Conn.apply_setting conn.Conn.set_hop_limit at hset
    cases hl with
    | Default =>
      obtain ⟨⟨_, c1⟩, h1, h2⟩ := bind_ok_inv hset
      obtain rfl := ok_inj h2
      obtain ⟨c2, hrf, h3⟩ := bind_ok_inv h1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h3)
      obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c2 hrf
      exact ⟨hk.retry_since, hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes, hk.limited, hk.probe_at, hk.iw⟩
    | Set v =>
      dsimp only at hset
      by_cases hv : v = 0#u8
      · simp only [hv, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset; exact settingRecordsKept_refl _
      · simp only [hv, ↓reduceIte] at hset
        obtain ⟨⟨_, c1⟩, h1, h2⟩ := bind_ok_inv hset
        obtain rfl := ok_inj h2
        obtain ⟨c2, hrf, h3⟩ := bind_ok_inv h1
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h3)
        obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c2 hrf
        exact ⟨hk.retry_since, hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes, hk.limited, hk.probe_at, hk.iw⟩
  | Timestamps on =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    rw [TcpLayerUser.set_timestamps_readback] at hset
    obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩
  | Ecn on =>
    rw [TcpLayerTopHandshakeRowSpecs.apply_setting_ecn_readback] at hset
    dsimp only at hset
    cases hst : c.incarnation.state with
    | Closed | Listen =>
      simp only [hst, ↓reduceIte] at hset
      obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c' hset
      exact ⟨hk.retry_since, hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes, hk.limited, hk.probe_at, hk.iw⟩
    | SynSent =>
      simp only [hst] at hset
      by_cases hm : c.incarnation.send.max = c.incarnation.send.iss
      · simp only [hm, decide_true, ↓reduceIte] at hset
        obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c' hset
        exact ⟨hk.retry_since, hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes, hk.limited, hk.probe_at, hk.iw⟩
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hset
        obtain rfl := ok_inj hset
        exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩
    | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩
  | AckDelayMs ms =>
    rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_ackDelay_readback bR bM eR eM c ms).1] at hset
    obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩
  | Cubic on =>
    rw [TcpLayerTopHandshakeRowSpecs.apply_setting_cubic_readback bR bM eR eM c on] at hset
    obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c' hset
    exact ⟨hk.retry_since, hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes, hk.limited, hk.probe_at, hk.iw⟩
  | ChallengeAckLimit limit =>
    have hf := TcpLayerTopHandshakeRowSpecs.apply_setting_challengeLimit_readback bR bM eR eM c limit
    rw [hf.1] at hset; obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, rfl, by rw [hf.2]; exact Nat.min_le_left _ _, fun h => Or.inl h, id, rfl, id⟩
  | ChallengeAckIntervalMs ms =>
    rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_challengeInterval_readback bR bM eR eM c ms).1] at hset
    obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩

/-- Carry `RowRecords` across a `STATUS` or `SET` row transition (`RowStepOk` +
`SettingRecordsKept`) appending `.user t uc` (`IsStatusOrSetting uc`). -/
theorem rowRecords_of_rowStepOk {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {uc : UserCall}
    (h : RowRecords lwE row inc)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t)
    (hkept : SettingRecordsKept row row')
    (hnow_ge : row.now.val ≤ row'.now.val)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc)
    (hagreed : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.user t uc]) :
    RowRecords lwE row' inc' := by
  have hpres := hstep.preserves
  have hnc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  have hquiet_e : TcpLayerTopRowRecovery.Quiet (Entry.user (Message := Msg) t uc) :=
    ⟨Or.inl (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl),
     fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hlog, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ hnc]
  have hsc : row'.send_cold = { row.send_cold with active_ts_offer := row'.send_cold.active_ts_offer } := by
    exact congrArg (fun cold : conn.SendCold =>
      { cold with active_ts_offer := row'.send_cold.active_ts_offer }) hpres.send_cold
  obtain ⟨rec0, reads0, path0, sack0⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rec0.append_quiet
      (advisedKept := fun _ a s => ⟨hpres.retrans_r1_adv a, hstep.r1_adv_reports a s⟩)
      (window := by rw [hpres.send]) (probeSince := hstep.retrans_probe)
      (answered := hstep.probe_ans_eq)
      (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_pre h (fun hf => hpres.state ▸ hf)
        (by rw [hpres.send]) (by rw [hpres.send])
        (fun q => by unfold textStart at q ⊢; rw [hpres.send, hpres.send_buffer] at q; exact q)
        hkept.iw (by rw [hsc]) (fun a b => by rw [hpres.congestion]; exact ⟨a, b⟩)
        (TcpLayerTopRowIwCount.IwLogKept.rfl _) (fun t => by rw [hpres.state] at t; exact t))
      (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (fun hf => hpres.state ▸ hf)
        (by rw [hsc]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) (fun t => by rw [hpres.state] at t; exact t))
      (fun hf => hpres.state ▸ hf)
      (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send])
      (by rw [hpres.congestion]) (by rw [hsc])
      hkept.retry_since hpres.retrans_count hkept.first_handoff
      hagreed hlog (fun e he => by rw [List.mem_singleton] at he; subst he; exact hquiet_e)
      (fun hst => hpres.state ▸ hst) (by rw [hpres.congestion])
      (fun old => TcpLayerTopRowRecovery.karnUnsampled_snoc old (fun hf => hpres.state ▸ hf)
        (by rw [hpres.agreed]) hstep.karn_eq (by rw [hpres.send]) (by rw [hpres.send])
        hagreed hlog (fun _ _ => nofun))
      (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old (fun hf => hpres.state ▸ hf) hpres.rtt
        (by rw [hagreed, hlog]
            exact congrArg RtoState.estimate
              (TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto inc.agreed
                (entries inc.log) (.user t uc)
                (hquiet_e.1.resolve_right (by rintro ⟨_, h0⟩; cases h0))
                (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun))))
      (fun old => TcpLayerTopRowRecovery.lastSendLe_of_same old (fun hf => hpres.state ▸ hf)
        hpres.last_send (by
          rw [hlog]
          exact TcpLayerTopRowRecovery.lastTextSendAt_append_quiet _ _
            (fun e he => by rw [List.mem_singleton] at he; subst he; exact hquiet_e)))
      (fun old => old.append_quiet hpres.state hpres.send hpres.timer_retx
        hstep.ecn_th hkept.first_handoff hstep.retrans_probe hagreed hlog
        (fun e he => by rw [List.mem_singleton] at he; subst he; exact hquiet_e))
      (fun old => old.of_same (fun hf => hpres.state ▸ hf) (by rw [hpres.send]) (by rw [hpres.send])
        hkept.first_handoff hkept.retry_since hpres.timer_retx)
      (fun old => TcpLayerTopRowRecovery.flightCover_of_same old (fun hf => hpres.state ▸ hf)
        hpres.send (by rw [hsc]) hagreed ⟨_, hlog⟩)
      (by rw [hsc])
      (fun o => TcpLayerTopRowRecovery.FastGate.append_quiet o (fun hf => hpres.state ▸ hf)
        (by rw [hpres.state]) (by rw [hpres.send]) (by rw [hpres.send])
        (by rw [hpres.congestion]) (by rw [hpres.congestion]) (by rw [hpres.congestion])
        (by rw [hpres.agreed]) hpres.resend (by rw [hsc]) (by rw [hsc]) (by rw [hsc]) (by rw [hsc])
        hagreed hlog (fun e he => by rw [List.mem_singleton] at he; subst he; exact hquiet_e)
        hkept.limited)
      (by rw [hpres.send]) (by rw [hsc]) hpres.resend
      (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [hsc]; simp)
      (by rw [hpres.congestion])
  · -- `RowReads row' inc'`
    refine TcpLayerTopRowReads.RowReads.frame reads0 settingChangedParts (setting_parts_same hstep hnow_ge)
      settingChangedX (setting_xparts_same hstep hkept)
      TcpLayerTopRowReads.RObs.all
      (TcpLayerTopRowReads.RObs.kept_of_quiet hagreed _ hlog hproto (fun e he => by
        obtain rfl := List.mem_singleton.mp he
        exact True.intro))
      TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case syn_timers_quiet =>
      -- a status or setting call keeps the delayed-ACK and persist deadlines and only lowers
      -- the probes
      intro st
      obtain ⟨a0, p0, q0⟩ := reads0.syn_timers_quiet (hpres.state ▸ st)
      refine ⟨hpres.timer_ack.trans a0, hpres.timer_persist.trans p0, ?_⟩
      have hle := hstep.probes_le
      rw [q0] at hle
      apply UScalar.eq_of_val_eq
      have h0 : (0#u8).val = 0 := rfl
      omega
    case ka_off_probes =>
      exact fun hft hka => by
        rcases hkept.ka_off_probes hka with hka0 | h0
        · have h0' := reads0.ka_off_probes (hpres.state ▸ hft) hka0
          have hle := hstep.probes_le
          rw [h0'] at hle
          exact UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero hle)
        · exact h0
    case tw_probes_zero =>
      exact fun htw => by
        have h0' := reads0.tw_probes_zero (hpres.state ▸ htw)
        have hle := hstep.probes_le
        rw [h0'] at hle
        exact UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero hle)
    case challenge_sync =>
      exact fun hft => by
        obtain ⟨hw, hc⟩ := reads0.challenge_sync (hpres.state ▸ hft)
        rw [hagreed, hlog, hkept.chal_window]
        refine ⟨Nat.le_trans hw hnow_ge, fun rb key =>
          Nat.le_trans hkept.chal_count_le (Nat.le_trans (hc rb key)
            (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ [.user t uc] _))⟩
    case syn_sent =>
      exact TcpLayerTopRowReads.synSent_of_same reads0.syn_sent
        (fun h0 => by rw [hsc]; exact h0)
        (fun h0 => by rw [hpres.send, hpres.congestion]; exact h0) hpres.state
        hpres.timer_ack (by rw [hpres.recv]) (by rw [hpres.recv_cold])
        (by rw [hpres.recv]) (by rw [hpres.recv]) (by rw [hpres.recv_cold])
        (by rw [hagreed, hproto]; exact id)
        (by rw [hsc]) (by rw [hsc]) hnow_ge (by rw [hsc])
        hstep.ecn_ece hstep.ecn_th (by rw [hproto]; exact id)
        (by rw [hpres.agreed]) hstep.retrans_probe
        (fun o => TcpLayerTopRowReads.ourSynIss_of_same o (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hproto]))
        (by rw [hpres.agreed]) hpres.opened
        (TcpLayerTopRowReads.recoverIss_of_same (by rw [hpres.congestion]) (by rw [hpres.send]))
        (TcpLayerTopRowReads.handoffSent_of_same (by rw [hpres.send]) (by rw [hpres.send])
          hkept.first_handoff)
        (fun h => by rw [hpres.congestion]; exact h)
        (fun hst old heq => by
          rw [hpres.send] at heq
          exact (hpres.unsent_ts_offer hst heq).trans (old heq))
    case awaited_fresh =>
      exact fun synRecv passive awaited stamps offered => by
        have offerKept := (hstep.syn_opts_ok ((TcpLayerUser.connSynOfferUnsettled_iff row').2
          (Or.inr ⟨synRecv, fun settled => conn.Crossing.noConfusion (awaited.symm.trans settled)⟩))).1
        exact TcpLayerTopRowReads.awaitedFresh_of_same reads0.awaited_fresh hpres.state
          (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc])
          (by rw [hpres.agreed]) offerKept hpres.last_ack_sent
          (by rw [hpres.recv]) (by rw [hpres.recv]) (by rw [hsc]) (by rw [hsc])
          hnow_ge (by rw [hproto]) (by intro t; rw [hproto]) (by rw [hagreed, hproto])
          (by rw [hproto]) synRecv passive awaited stamps offered
  · exact path0.of_append (TcpLayerTopRowPath.RowPathCong.same_state hpres.state)
      (by rw [hpres.ends]) (by rw [hsc]) (by rw [hpres.congestion]) (by rw [hpres.agreed])
      hlog (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩)
  · exact sack0.of_append (fun hf => hpres.state ▸ hf) (by rw [hpres.sacked])
      hagreed hlog
      (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.sacked])
      (TcpLayerTopRowSack.FirstOwed.frame sack0.first_owed (fun hf => hpres.state ▸ hf)
        (fun hf => hpres.resend.symm.trans hf) (by rw [hpres.congestion])
        (by rw [hpres.send]) (fun h => by rw [hpres.send] at h; exact h)
        (fun _ => by rw [hpres.send]) (by rw [hsc]) hpres.sacked (by rw [hpres.congestion])
        hagreed hlog
        (fun e he => TcpLayerTopRowSackFirst.Calm.of_quiet (by
          rw [List.mem_singleton] at he; subst he; exact hquiet_e))
        (congrArg (·.una) (TcpLayerTopRowRecovery.sndState_append_quiet _ _ _ (fun e he => by
          rw [List.mem_singleton] at he; subst he; exact hquiet_e))))

end StatusSet

#print axioms apply_setting_records_fields

#print axioms rowRecords_of_rowStepOk

end TcpLayerTopRowsInvPlusHost
