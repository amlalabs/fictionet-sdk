import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Effect.Alive.FinWait2
import RfcFormTcpUniq
import TcpLayer.Lemmas.Handshake.StatusSet.SetStamp
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.ApplySetting
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.StatusSet.StepConn
import TcpLayer.Lemmas.Handshake.StatusSet.StepLocal.StepLocalSetting
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.RowsInvPlus.Host.Setting.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeStatusSet: Phase1Handshake.call_set -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow (refresh_cold_mask_spec)

/-! ## Complete `Phase1Handshake.call_set` -/

variable {M Bf Rn Rw Ow : Type}

theorem call_set_impl {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data : Slice U8)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Set nm setting, data) := by
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    exact call_set_refused now nm setting data hRel (Or.inl ho)
  | some row =>
    by_cases hbad : ¬ TcpEffect.ownsName row nm.generation ∨ row.state = .Closed
    · exact call_set_refused now nm setting data hRel (Or.inr ⟨row, ho, hbad⟩)
    · push Not at hbad
      obtain ⟨⟨hgen, owned⟩, hne_cl⟩ := hbad
      obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
      let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
      obtain ⟨cs, reads, hrows, hnb, due⟩ := hRel.witness
      obtain ⟨n, hn, _⟩ := hrows.count_ok
      have hlt : nm.row.val < n.val := by
        by_contra hge
        have hnone := laws.rows.2.2.1 s.rows n nm.row hn (by omega)
        rw [ho] at hnone; cases ok_inj hnone
      have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
      have hwf_i := hrows.slot_wf nm.row row hslot
      have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
      have hnow_row_le : row.now.val ≤ eff.val := Nat.le_trans (hRel.clock_inv.row_now_le nm.row row hslot) hclk_le
      let i_now : U64 := if eff > row.now then eff else row.now
      have hi_now_eq : (if eff > row.now then ok eff else ok row.now) = ok i_now := by
        dsimp only [i_now]; split <;> rfl
      have hnow_ge : row.now.val ≤ i_now.val := by
        dsimp only [i_now]; split <;> scalar_tac
      have hnow_le : i_now.val ≤ eff.val := by
        dsimp only [i_now]; split <;> scalar_tac
      have heff_le_now : eff.val ≤ i_now.val := by
        dsimp only [i_now]; split <;> scalar_tac
      have ht_eq_eff : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = eff.val := by
        rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
      let row_now : conn.Conn Bf Rn := { row with now := i_now }
      obtain ⟨row1, happly, hwf1, hreads1⟩ := apply_setting_wf
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_now setting
        (hrows.cold_mask_sound nm.row row hslot)
        hwf_i.ack_delay_le
        hwf_i.challenge_le
        hwf_i.keep_alive_ms_ok
        hwf_i.user_timeout_ms_ok
        hwf_i.keep_alive_intvl_ms_ok
        hwf_i.keep_alive_probes_ok
        hwf_i.idle_off_iff
        (fun hlis => (hwf_i.listener hlis).1)
        (hnb.timers_wake_eq nm.row row hslot)
        (fun hft => by
          rcases hwf_i.connected hft with ⟨_, a2, _⟩
          exact a2)
        (fun hft => by
          rcases hwf_i.connected hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t2, _⟩
          exact Nat.le_trans t2 hnow_ge)
        (fun hft => by
          rcases hwf_i.connected hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t1, _, t2, t3, _⟩
          exact ⟨Nat.le_trans t1 hnow_ge, Nat.le_trans t2 hnow_ge, Nat.le_trans t3 hnow_ge⟩)
        (fun hft hlt hon => by
          rcases hwf_i.connected hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
          exact (hm.retrans_sync hft hlt).2.1 hon)
        (by
          obtain ⟨d1, d2, d3, d4, d5⟩ := hnb.idle_deadlines_exact nm.row row hslot
          exact ⟨d1, d2, d3, d4, KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl hnow_ge⟩)
        (hnb.user_timeout_valid nm.row row hslot)
        (fun hne =>
          let ⟨he, ta, hta, hlt'⟩ := hnb.idle_positive_and_eligible nm.row row hslot hne
          ⟨he, ta, Nat.le_trans hta hnow_ge, hlt'⟩)
      obtain ⟨row2, hstamp, stamped⟩ := setStamp_stamped key row1 setting
      have hset_res : Tcp.host_set mem s1 eff nm setting = ok (.Taken, { s1 with rows := back (some row2) }) :=
        TcpLayerHostSet.host_set_taken mem s1 eff nm setting hmut hne_cl hgen owned happly
          (by rw [show s1.key = key from hRel.clock_inv.key_eq]; exact hstamp)
      have hcall : (tcpHostApi mem).call s now (.Set nm setting, data) =
          ok ((.Taken, []), { s1 with rows := back (some row2) }) :=
        tcpHostApi_call_eq (by
          rw [TcpEffect.Tcp.host_call_eq, hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1, hset_res])
      obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s.rows nm.row row back hmut row2
      have hrow1_now : row1.now = i_now := hwf1.preserves.now
      have hrow2_now : row2.now = i_now := by
        obtain ⟨_, same⟩ := stamped.rest; rw [same]; exact hrow1_now
      have hts2 : TsOffsetSync key row2 :=
        (hrows.ts_offset_sync nm.row row hslot).setting (by simpa [row_now, hrow1_now] using hwf1) stamped
      have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [hgen]
      have hr2s_fix : row1.retrans.r2_syn_ms = row.retrans.r2_syn_ms :=
        hwf1.preserves.retrans_r2_syn
      have hkept1 := TcpLayerTopRowsInvPlusHost.apply_setting_records_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_now row1 setting
        (fun hft => by
          rcases hwf_i.connected hft with ⟨_, a2, _⟩
          exact a2)
        happly
      have hretry2 : row2.retrans.retry_since = row.retrans.retry_since := by
        obtain ⟨_, same⟩ := stamped.rest
        rw [same]
        exact hkept1.retry_since
      have hstep1 : RowStepOk row row1 ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :=
        rowStepOk_of_settingWf (by simpa [row_now, hrow1_now] using hwf1)
          (by rw [ht_eq_eff, hrow1_now]; exact heff_le_now)
      have hdispatch_rfc : ∀ (uc : UserCall),
          IsStatusOrSetting uc →
          uc ≠ .status →
          uc.toAsk = tcpSettingAsk setting →
          (∀ (tr : List (Entry Msg)),
            SettingsMatch tr row →
            SettingsMatch (tr ++ [.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc]) row1) →
          CallObl mem laws config key cookieKey deviceMtu s l h now (.Set nm setting, data) := by
        intro uc huc hne_stat htoask hsyn
        have notRelease : uc ≠ .release := by intro eq; subst uc; exact huc
        obtain ⟨hRel', hAt, hOT, _⟩ := step_same_state_user_conn
          (s' := { s1 with rows := back (some row2) })
          (xs := [.above (.call (.Set nm setting, data)), .up (.answer (.Taken, []))])
          now eff nm.row row row2 uc hRel reads hrows hnb due heff hslot hne_cl owned
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' (by simpa only [sameStateUserRow_of_ne_release _ _ notRelease] using hrow')
          (hstep1.stamp stamped) hts2
          (by rw [hrow2_now]; exact hnow_ge) (by rw [hrow2_now]; exact hnow_le)
          (Or.inl huc) (fun _ tr prior => by obtain ⟨_, same⟩ := stamped.rest; rw [same]; exact hsyn tr prior)
          (fun _ tr prior => by
            obtain ⟨_, same⟩ := stamped.rest; rw [same]
            exact settingsReads_snoc_setting hreads1 htoask prior)
          (by simp [tookBelow])
          (by simp [tookAbove, tcpReading, hnm_eq, htoask])
          (by
            have hup_uc : (HostEv.conn (Message := Msg) (slotRecordId nm.row row)
                ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc)⟩).up =
                [.user (slotRecordId nm.row row) .taken] := by
              cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc
              · exact absurd rfl hne_stat
              all_goals rfl
            rw [hup_uc]
            simp only [ups, tcpReading]
            exact .cons ⟨_, rfl⟩ .nil)
          (by simp [downs]) (fun eq => (notRelease eq).elim) hretry2
        exact ⟨(.Taken, []), { s1 with rows := back (some row2) }, _, hcall, hRel', hAt, hOT⟩
      have hdispatch_typed (uc : UserCall)
          (other : match uc with
            | .setTimestampOffer _ | .setEcnOffer _ | .setAckDelay _
            | .setChallengeLimit _ | .setChallengeInterval _ | .setFinTimeout _ => True
            | _ => False)
          (ask : uc.toAsk = tcpSettingAsk setting)
          (preserved : row1.nagle = row.nagle ∧ row1.settings.algorithm = row.settings.algorithm ∧
            row1.settings.r2_ms = row.settings.r2_ms ∧ row1.user_timeout_ms = row.user_timeout_ms ∧
            row1.keep_alive_ms = row.keep_alive_ms ∧ row1.settings.reports = row.settings.reports ∧
            row1.tos = row.tos ∧ row1.hop_limit = row.hop_limit) :
          CallObl mem laws config key cookieKey deviceMtu s l h now (.Set nm setting, data) := by
        apply hdispatch_rfc uc
        · cases uc <;> first | contradiction | trivial
        · cases uc <;> first | contradiction | exact fun eq => nomatch eq
        · exact ask
        · intro tr prior
          obtain ⟨nagle, cubic, r2, userTimeout, keepAlive, reports, tos, ttl⟩ :=
            setting_observations_snoc tcpEndpointConfig tr _ uc other
          obtain ⟨hnagle, hcubic, hr2, huserTimeout, hkeepAlive, hreports, htos, httl⟩ := preserved
          unfold SettingsMatch at prior ⊢
          rw [nagle, cubic, r2, userTimeout, keepAlive, reports, tos, ttl,
            hnagle, hcubic, hr2, huserTimeout, hkeepAlive, hreports, htos, httl]
          exact prior
      have hdispatch_local (hask : tcpSettingAsk setting = .setLocal) :
          CallObl mem laws config key cookieKey deviceMtu s l h now (.Set nm setting, data) := by
        have shape := TcpLayerTopRowsInvPlusSteps.local_setting_shape _ _ _ _ happly hask
        have kept : row2 = row1 := stamped.kept (takesOffset_of_local hask)
        obtain ⟨cs, before⟩ := hRel.witness
        obtain ⟨hRel', hAt, hOT, _⟩ := step_local_setting
          (s' := { s1 with rows := back (some row2) })
          now eff nm setting data row row2
          hRel (cs := cs) before heff hslot hgen hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' hrow' (by rw [kept]; simpa [row_now, hrow1_now] using hwf1) hts2
          (by rw [hrow2_now]; exact hnow_ge) (by rw [hrow2_now]; exact hnow_le)
          hask (by rw [kept, shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          (by rw [kept]; exact hr2s_fix)
          (by rw [kept]; exact settingReadsStep_local hreads1 hask)
          hretry2
        exact ⟨(.Taken, []), { s1 with rows := back (some row2) }, _, hcall, hRel', hAt, hOT⟩
      have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
      cases setting with
      | Nagle on =>
        exact hdispatch_rfc (.setNagle on) trivial (by simp) rfl (fun tr ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ on rfl, hwf1.nagle_eq]; cases on <;> rfl
          · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
            exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Cubic on =>
        exact hdispatch_rfc (.setCubic on) trivial (by simp) rfl (fun tr ⟨h1, _, h3, h4, h5, h6, h7, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ on rfl, hwf1.cubic_eq]; cases on <;> rfl
          · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
            exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | R2Ms ms =>
        have hr2_ms_eq : row1.settings.r2_ms = ms := hwf1.r2_eq
        exact hdispatch_rfc (.setR2 (if ms.val = U64.max then none else some (.elapsed ms.val))) trivial (by simp) rfl
          (fun tr ⟨h1, h2, _, h4, h5, h6, h7, h8, h9⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]
              rw [lastCall_snoc_some tr _ _ _ (if ms.val = U64.max then none else some (.elapsed ms.val)) rfl,
                hr2_ms_eq]
              by_cases hfar : ms = seq.FAR
              · simp [hfar, hfar_val, r2AboveR1]
              · have hne : ms.val ≠ U64.max := fun hv => hfar (UScalar.eq_of_val_eq (by rw [hv, hfar_val]))
                simp [hne, hfar, r2AboveR1, tcpEndpointConfig]
            · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
              exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | UserTimeoutMs ms =>
        obtain ⟨hut_iff, hut_fin⟩ := hwf1.ut_ms_set ms rfl
        exact hdispatch_rfc (.setUserTimeout (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val))) trivial (by simp) rfl
          (fun tr ⟨h1, h2, h3, _, h5, h6, h7, h8, h9⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
            · simp only [userTimeoutNow, settingsNow, Settings.read]
              rw [lastCall_snoc_some tr _ _ _ (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val)) rfl]
              by_cases hfar : ms = seq.FAR
              · have h1f := hut_iff.mpr hfar
                simp [h1f, hfar, hfar_val]
              · have hne : ms.val ≠ U64.max := fun hv => hfar (UScalar.eq_of_val_eq (by rw [hv, hfar_val]))
                have h1ne : row1.user_timeout_ms ≠ seq.FAR := fun hf => hfar (hut_iff.mp hf)
                simp [hne, h1ne, hut_fin hfar]
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
              exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | KeepAliveMs ms =>
        obtain ⟨hka_iff, hka_fin⟩ := hwf1.ka_ms_set ms rfl
        by_cases hmax : ms.val = U64.max
        · have hfar : ms = seq.FAR := UScalar.eq_of_val_eq (by rw [hmax, hfar_val])
          have h1f := hka_iff.mpr hfar
          exact hdispatch_rfc (.setKeepAlive false U64.max) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
              · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
              · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
              · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ (false, U64.max) rfl, h1f]; simp
              · intro hne; exact False.elim (hne h1f)
              · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
              · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
              · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
        · have hfar : ms ≠ seq.FAR := fun hf => hmax (by rw [hf, hfar_val])
          have h1ne : row1.keep_alive_ms ≠ seq.FAR := fun hf => hfar (hka_iff.mp hf)
          exact hdispatch_rfc (.setKeepAlive true (tcpClampIdleMs ms.val)) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
              · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
              · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
              · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ (true, tcpClampIdleMs ms.val) rfl]; simp [h1ne]
              · intro _; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ (true, tcpClampIdleMs ms.val) rfl]; exact (hka_fin hfar).symm
              · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
              · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
              · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Reports on =>
        exact hdispatch_rfc (.setReports on) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
            exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ on rfl, hwf1.reports_en_eq]; cases on <;> rfl
          · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Tos v =>
        exact hdispatch_rfc (.setDiffserv (v.val / 4)) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
            exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ (v.val / 4) rfl, hwf1.tos_eq]; exact (tos_mask_div4 v).symm
          · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | HopLimit hl =>
        cases hl with
        | Default =>
          exact hdispatch_rfc (.setTtl 64) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
            · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
              exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_some tr _ (.setTtl 64) _ (64 : Nat) rfl, hwf1.hop_limit_eq]; rfl)
        | Set v =>
          by_cases hv : v = 0#u8
          · exact hdispatch_local (by simp [tcpSettingAsk, hv])
          · have hv0 : v.val ≠ 0 := fun h0 => hv (UScalar.eq_of_val_eq h0)
            exact hdispatch_rfc (.setTtl v.val) trivial (by simp) (by simp [tcpSettingAsk, hv0, UserCall.toAsk])
              (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => by
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
                · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
                · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
                · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
                · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
                · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
                  exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
                · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
                · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
                · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ v.val rfl, hwf1.hop_limit_eq]; simp [hv])
      | R1Ms _ | KeepAliveIntvlMs _ | KeepAliveProbes _ => exact hdispatch_local rfl
      | FinTimeoutMs ms =>
        exact hdispatch_typed (.setFinTimeout (min ms.val 120000)) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq), hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | Timestamps on =>
        exact hdispatch_typed (.setTimestampOffer on) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq),
            hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | Ecn on =>
        exact hdispatch_typed (.setEcnOffer on) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq),
            hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | AckDelayMs ms =>
        apply hdispatch_typed (.setAckDelay (min ms.val 200)) trivial rfl
        rw [(apply_setting_ackDelay_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ChallengeAckLimit limit =>
        apply hdispatch_typed (.setChallengeLimit limit.val) trivial rfl
        rw [(apply_setting_challengeLimit_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ChallengeAckIntervalMs ms =>
        apply hdispatch_typed (.setChallengeInterval (if ms.val = 0 then 1 else ms.val)) trivial rfl
        rw [(apply_setting_challengeInterval_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TcpLayerTopHandshakeStatusSet
