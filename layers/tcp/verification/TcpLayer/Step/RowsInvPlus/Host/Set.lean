import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.StatusSet.SetStamp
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.ApplySetting
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.LocalSetting
import TcpLayer.Lemmas.RowsInvPlus.Host.Setting.Fields
import TcpLayer.Lemmas.RowsInvPlus.Host.Setting.Kept
import TcpLayer.Lemmas.RowsInvPlus.Host.StepConn
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopRowsInvPlusHost: call_set over TcpTopInvPlus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section StatusSet
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem rowStepOk_of_settingWf_local {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {t : Nat}
    (hwf : TcpLayerTopHandshakeStatusSet.SettingWf { row with now := row'.now } row' setting)
    (ht_le : t ≤ row'.now.val) :
    TcpLayerTopHandshakeStatusSet.RowStepOk row row' t where
  preserves := hwf.preserves
  reports_urg_rem := hwf.reports_urg_rem
  retrans_probe := hwf.retrans_probe
  has_rx_ack := hwf.has_rx_ack
  last_rx_ack := hwf.last_rx_ack
  ecn_ece := hwf.ecn_ece
  ecn_cwr := hwf.ecn_cwr
  ecn_red := hwf.ecn_red
  ecn_th := hwf.ecn_th
  karn_eq := hwf.karn_eq
  probe_ans_eq := hwf.probe_ans_eq
  probes_le := hwf.probes_le
  probe_clear := hwf.probe_clear
  last_heard_ok := fun hon => (hwf.last_heard_eq hon).imp (fun heq => by rw [heq]; exact ht_le) id
  ka_from_ok := fun hon => (hwf.ka_from_eq hon).imp (fun heq => by rw [heq]; exact ht_le) id
  out_sync := hwf.out_sync
  r1_adv_reports := hwf.r1_adv_reports
  cold_mask_sound := hwf.cold_mask_sound
  ack_delay_le := hwf.ack_delay_le
  challenge_le := hwf.challenge_le
  keep_alive_ms := hwf.keep_alive_ms
  user_timeout_ms := hwf.user_timeout_ms
  idle_off_iff := hwf.idle_off_iff
  listen_wake := hwf.listen_wake
  idle_times_le := hwf.idle_times_le
  idle_deadlines := hwf.idle_deadlines
  ut_valid := hwf.ut_valid
  idle_pos_elig := hwf.idle_pos_elig
  syn_opts_ok := hwf.syn_opts_ok
  retrans_r2_syn := hwf.preserves.retrans_r2_syn

private theorem tos_mask_div4_local (v : U8) : (v &&& 252#u8).val / 4 = v.val / 4 := by
  have hbv : (v.bv &&& 252#8) >>> 2 = v.bv >>> 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
    by_cases h : 2 + i < 8
    · have h252 : (252#8 : BitVec 8).getLsbD (2 + i) = true := by
        match k : 2 + i with
        | 0 | 1 => omega
        | 2 | 3 | 4 | 5 | 6 | 7 => rfl
        | _ + 8 => omega
      simp [h252]
    · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]; simp
  have hnat := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnat
  change (v.bv &&& 252#8).toNat / 2 ^ 2 = v.bv.toNat / 2 ^ 2
  exact hnat

/-- **Field 7 (`call_set`) — EXACT `RecordsPreserved.call_set` signature.**
Modular on `SettingPreserves` / `SettingWf` / `RowStepOk` / `SettingRecordsKept`
(using `TcpLayerUser.set_timestamps_readback` cleanly for `.Timestamps`). -/
theorem call_set_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data : Slice U8)
    (H : TcpTopInvPlus mem laws config key s l h) :
    CallOblPlus mem laws config key s l h now (.Set nm setting, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    have hb := laws.rows.2.2.2 s1.rows nm.row back hmut
    have hcall : (tcpHostApi mem).call s now (.Set nm setting, data) =
        ok ((.Refused .ConnectionDoesNotExist, []), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1]; simp only [Tcp.host_set, s1, hmut, bind_ok, uncurry_apply_pair, hb])
    exact callOblPlus_of_refused_rowsEquiv now eff (.Set nm setting) data
      .ConnectionDoesNotExist .connectionDoesNotExist H heff hcall
      (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
  | some row =>
    by_cases hbad : row.generation ≠ nm.generation ∨ row.state = .Closed
    · have hset : Tcp.host_set mem s1 eff nm setting =
          ok (.Refused .ConnectionDoesNotExist, { s1 with rows := back (some row) }) := by
        unfold Tcp.host_set; rw [hmut, bind_ok]; simp only [uncurry_apply_pair]
        cases hst : row.incarnation.state with
        | Closed => simp only [bind_ok, Bool.true_or, ↓reduceIte]
        | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hg : row.generation ≠ nm.generation := hbad.resolve_right (by change row.incarnation.state ≠ .Closed; rw [hst]; simp)
          simp only [bind_ok, Bool.false_or, bne_iff_ne, hg, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      have hcall : (tcpHostApi mem).call s now (.Set nm setting, data) =
          ok ((.Refused .ConnectionDoesNotExist, []), { s1 with rows := back (some row) }) :=
        TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
          unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1, hset])
      obtain ⟨hc1, hr1⟩ := laws.rows.2.1 s1.rows nm.row row back hmut row
      have heq : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem
          { s1 with rows := back (some row) } { s with clock := eff } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc1, fun j => by
          rw [hr1 j]; by_cases hj : j = nm.row <;> simp [hj, s1, ho], rfl⟩
      exact callOblPlus_of_refused_rowsEquiv now eff (.Set nm setting) data
        .ConnectionDoesNotExist .connectionDoesNotExist H heff hcall heq trivial
    · push Not at hbad
      obtain ⟨hgen, hne_cl⟩ := hbad
      obtain ⟨cs, _, hRows, hNB, _⟩ := H.witness
      obtain ⟨n, hn, _⟩ := hRows.1.count_ok
      have hlt : nm.row.val < n.val := by
        by_contra hge
        have hnone := laws.rows.2.2.1 s.rows n nm.row hn (Nat.le_of_not_lt hge)
        rw [ho] at hnone; cases ok_inj hnone
      have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
      have hwf_i := hRows.1.slot_wf nm.row row hslot
      have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
      let i_now : U64 := if eff > row.now then eff else row.now
      have hi_now_eq : (if eff > row.now then ok eff else ok row.now) = ok i_now := by
        dsimp only [i_now]; split <;> rfl
      have hnow_ge : row.now.val ≤ i_now.val := by dsimp only [i_now]; split <;> scalar_tac
      have hnow_le : i_now.val ≤ eff.val := by
        have := Nat.le_trans (H.clock_inv.row_now_le nm.row row hslot) hclk_le
        dsimp only [i_now]; split <;> scalar_tac
      have heff_le_now : eff.val ≤ i_now.val := by dsimp only [i_now]; split <;> scalar_tac
      have ht_eq_eff : (tcpHostForm config.receive_bytes key).clock l now = eff.val := by
        rw [heff, H.clock_inv.clock_eq]; exact Nat.max_comm _ _
      let row_now : conn.Conn Bf Rn := { row with now := i_now }
      have hiss_row : HasFourTuple row_now.state → row_now.send.iss.val ≤ row_now.send.una.val :=
        fun hft => (hwf_i.connected hft).iss_le_una
      obtain ⟨row1, happly, hwf1, hreads1⟩ := TcpLayerTopHandshakeStatusSet.apply_setting_wf
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_now setting
        (hRows.1.cold_mask_sound nm.row row hslot)
        hwf_i.ack_delay_le hwf_i.challenge_le hwf_i.keep_alive_ms_ok
        hwf_i.user_timeout_ms_ok hwf_i.idle_off_iff
        (fun hlis => (hwf_i.listener hlis).1)
        (hNB.timers_wake_eq nm.row row hslot) hiss_row
        (fun hft => Nat.le_trans ((hRows.1.connected hslot hft)).una_since hnow_ge)
        (fun hft => by
          have clocks := (hRows.1.connected hslot hft)
          exact ⟨Nat.le_trans clocks.keep_alive_from hnow_ge,
            Nat.le_trans clocks.outstanding_since hnow_ge, Nat.le_trans clocks.last_heard hnow_ge⟩)
        (fun hft hlt0 hon => by
          rcases hwf_i.connected hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
          exact (hm.retrans_sync hft hlt0).2.1 hon)
        (by
          obtain ⟨e1, e2, e3, e4, e5⟩ := hNB.idle_deadlines_exact nm.row row hslot
          exact ⟨e1, e2, e3, e4, KaOwedDue.frame (row' := row_now) e5 rfl rfl rfl rfl rfl rfl rfl hnow_ge⟩)
        (hNB.user_timeout_valid nm.row row hslot)
        (fun hne => let ⟨he0, ta, hta, hlt'⟩ := hNB.idle_positive_and_eligible nm.row row hslot hne
          ⟨he0, ta, Nat.le_trans hta hnow_ge, hlt'⟩)
      have hkept1 : SettingRecordsKept row row1 := by
        obtain ⟨retrySince, f1, f2, f3, f4, f5, f6, f7, f8⟩ := apply_setting_records_fields
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row_now row1 setting hiss_row happly
        exact ⟨retrySince, f1, f2, f3, f4, f5, f6, f7, f8⟩
      obtain ⟨row2, hstamp, stamped⟩ := TcpLayerTopHandshakeStatusSet.setStamp_stamped key row1 setting
      have hset_res : Tcp.host_set mem s1 eff nm setting = ok (.Taken, { s1 with rows := back (some row2) }) :=
        TcpLayerHostSet.host_set_taken mem s1 eff nm setting hmut hne_cl hgen happly
          (by rw [show s1.key = key from H.clock_inv.key_eq]; exact hstamp)
      have hcall : (tcpHostApi mem).call s now (.Set nm setting, data) =
          ok ((.Taken, []), { s1 with rows := back (some row2) }) :=
        TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
          unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1, hset_res])
      obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s.rows nm.row row back hmut row2
      have hrow1_now : row1.now = i_now := hwf1.preserves.now
      have hrow2_now : row2.now = i_now := by
        obtain ⟨_, same⟩ := stamped.rest; rw [same]; exact hrow1_now
      have hts2 : TsOffsetSync key row2 :=
        (hRows.1.ts_offset_sync nm.row row hslot).setting (by simpa [row_now, hrow1_now] using hwf1)
          stamped
      have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [hgen]
      have hstep1 : TcpLayerTopHandshakeStatusSet.RowStepOk row row1
          ((tcpHostForm config.receive_bytes key).clock l now) :=
        rowStepOk_of_settingWf_local (by simpa [row_now, hrow1_now] using hwf1)
          (by rw [ht_eq_eff, hrow1_now]; exact heff_le_now)
      have hdispatch_rfc : ∀ (uc : UserCall),
          TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc → uc ≠ .status →
          uc.toAsk = tcpSettingAsk setting →
          (∀ tr, TcpLayerTopHandshakeStatusSet.SettingsMatch tr row →
            TcpLayerTopHandshakeStatusSet.SettingsMatch
              (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row1) →
          CallOblPlus mem laws config key s l h now (.Set nm setting, data) := by
        intro uc huc hne_stat htoask hsyn
        obtain ⟨hPlus', hAt, hOT⟩ := step_status_or_setting_conn_plus
          (s' := { s1 with rows := back (some row2) })
          (xs := [.above (.call (.Set nm setting, data)), .up (.answer (.Taken, []))])
          now eff nm.row row row2 uc H heff hslot hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' hrow' (hstep1.stamp stamped) hts2
          (by obtain ⟨_, same⟩ := stamped.rest; rw [same]; exact { hkept1 with })
          (by rw [hrow2_now]; exact hnow_ge) (by rw [hrow2_now]; exact hnow_le)
          huc (fun tr prior => by obtain ⟨_, same⟩ := stamped.rest; rw [same]; exact hsyn tr prior)
          (fun tr prior => by
            obtain ⟨_, same⟩ := stamped.rest; rw [same]
            exact TcpLayerTopHandshakeStatusSet.settingsReads_snoc_setting hreads1 htoask prior)
          (by simp [tookBelow]) (by simp [tookAbove, tcpReading, hnm_eq, htoask])
          (by
            have hup_uc : (HostEv.conn (Message := Msg) (slotRecordId nm.row row)
                ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up =
                [.user (slotRecordId nm.row row) .taken] := by
              cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc
              · exact absurd rfl hne_stat
              all_goals rfl
            rw [hup_uc]; simp only [ups, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
          (by simp [downs])
        exact ⟨(.Taken, []), { s1 with rows := back (some row2) }, _, hcall, hPlus', hAt, hOT⟩
      have hdispatch_typed (uc : UserCall)
          (other : match uc with
            | .setTimestampOffer _ | .setEcnOffer _ | .setAckDelay _
            | .setChallengeLimit _ | .setChallengeInterval _ => True | _ => False)
          (ask : uc.toAsk = tcpSettingAsk setting)
          (preserved : row1.nagle = row.nagle ∧ row1.settings.algorithm = row.settings.algorithm ∧
            row1.settings.r2_ms = row.settings.r2_ms ∧ row1.user_timeout_ms = row.user_timeout_ms ∧
            row1.keep_alive_ms = row.keep_alive_ms ∧ row1.settings.reports = row.settings.reports ∧
            row1.tos = row.tos ∧ row1.hop_limit = row.hop_limit) :
          CallOblPlus mem laws config key s l h now (.Set nm setting, data) := by
        apply hdispatch_rfc uc
        · cases uc <;> first | contradiction | trivial
        · cases uc <;> first | contradiction | exact fun eq => nomatch eq
        · exact ask
        · intro tr prior
          obtain ⟨hnagle, hcubic, hr2, huserTimeout, hkeepAlive, hreports, htos, httl⟩ := preserved
          unfold TcpLayerTopHandshakeStatusSet.SettingsMatch at prior ⊢
          cases uc <;> try contradiction
          all_goals
            simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
              ttlNow, settingsNow, Settings.read, lastCall, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.filterMap_cons] at prior ⊢
            rw [hnagle, hcubic, hr2, huserTimeout, hkeepAlive, hreports, htos, httl]
            exact prior
      have hdispatch_local_bump (hask : tcpSettingAsk setting = .setLocal) (hrow1_eq : row1 = row_now) :
          CallOblPlus mem laws config key s l h now (.Set nm setting, data) := by
        have kept : row2 = row1 := stamped.kept (TcpLayerTopHandshakeStatusSet.takesOffset_of_local hask)
        obtain ⟨hPlus', hAt, hOT⟩ := step_local_setting_bump_plus
          (s' := { s1 with rows := back (some row2) })
          now eff nm setting data row i_now H heff hslot hgen hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' (by simpa [kept, hrow1_eq] using hrow') (by simpa [row_now, hrow1_eq] using hwf1)
          hnow_ge hnow_le hask
        exact ⟨(.Taken, []), { s1 with rows := back (some row2) }, _, hcall, hPlus', hAt, hOT⟩
      have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
      cases setting with
      | Nagle on =>
        exact hdispatch_rfc (.setNagle on) trivial (by simp) rfl (fun tr ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ on rfl, hwf1.nagle_eq]; cases on <;> rfl
          · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
            exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Cubic on =>
        exact hdispatch_rfc (.setCubic on) trivial (by simp) rfl (fun tr ⟨h1, _, h3, h4, h5, h6, h7, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ on rfl, hwf1.cubic_eq]; cases on <;> rfl
          · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
            exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | R2Ms ms =>
        have hr2_ms_eq : row1.settings.r2_ms = ms := hwf1.r2_eq
        exact hdispatch_rfc (.setR2 (if ms.val = U64.max then none else some (.elapsed ms.val))) trivial (by simp) rfl
          (fun tr ⟨h1, h2, _, h4, h5, h6, h7, h8, h9⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]
              rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some tr _ _ _ (if ms.val = U64.max then none else some (.elapsed ms.val)) rfl, hr2_ms_eq]
              by_cases hfar : ms = seq.FAR
              · simp [hfar, hfar_val, r2AboveR1]
              · have hne : ms.val ≠ U64.max := fun hv => hfar (UScalar.eq_of_val_eq (by rw [hv, hfar_val]))
                simp [hne, hfar, r2AboveR1, tcpEndpointConfig]
            · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
              exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | UserTimeoutMs ms =>
        obtain ⟨hut_iff, hut_fin⟩ := hwf1.ut_ms_set ms rfl
        exact hdispatch_rfc (.setUserTimeout (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val))) trivial (by simp) rfl
          (fun tr ⟨h1, h2, h3, _, h5, h6, h7, h8, h9⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
            · simp only [userTimeoutNow, settingsNow, Settings.read]
              rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some tr _ _ _ (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val)) rfl]
              by_cases hfar : ms = seq.FAR
              · simp [hut_iff.mpr hfar, hfar, hfar_val]
              · have hne : ms.val ≠ U64.max := fun hv => hfar (UScalar.eq_of_val_eq (by rw [hv, hfar_val]))
                have h1ne : row1.user_timeout_ms ≠ seq.FAR := fun hf => hfar (hut_iff.mp hf)
                simp [hne, h1ne, hut_fin hfar]
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
              exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | KeepAliveMs ms =>
        obtain ⟨hka_iff, hka_fin⟩ := hwf1.ka_ms_set ms rfl
        by_cases hmax : ms.val = U64.max
        · have hfar : ms = seq.FAR := UScalar.eq_of_val_eq (by rw [hmax, hfar_val])
          have h1f := hka_iff.mpr hfar
          exact hdispatch_rfc (.setKeepAlive false U64.max) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
              · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
              · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
              · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ (false, U64.max) rfl, h1f]; simp
              · intro hne; exact False.elim (hne h1f)
              · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
              · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
              · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
        · have hfar : ms ≠ seq.FAR := fun hf => hmax (by rw [hf, hfar_val])
          have h1ne : row1.keep_alive_ms ≠ seq.FAR := fun hf => hfar (hka_iff.mp hf)
          exact hdispatch_rfc (.setKeepAlive true (tcpClampIdleMs ms.val)) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
              · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
              · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
              · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ (true, tcpClampIdleMs ms.val) rfl]; simp [h1ne]
              · intro _; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ (true, tcpClampIdleMs ms.val) rfl]; exact (hka_fin hfar).symm
              · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
              · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
              · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Reports on =>
        exact hdispatch_rfc (.setReports on) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
            exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ on rfl, hwf1.reports_en_eq]; cases on <;> rfl
          · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Tos v =>
        exact hdispatch_rfc (.setDiffserv (v.val / 4)) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
            exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ (v.val / 4) rfl, hwf1.tos_eq]; exact (tos_mask_div4_local v).symm
          · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | HopLimit hl =>
        cases hl with
        | Default =>
          exact hdispatch_rfc (.setTtl 64) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
            · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
              exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some tr _ (.setTtl 64) _ (64 : Nat) rfl, hwf1.hop_limit_eq]; rfl)
        | Set v =>
          by_cases hv : v = 0#u8
          · have hrow1_eq : row1 = row_now := by
              unfold conn.Conn.apply_setting conn.Conn.set_hop_limit at happly
              simp only [hv, ↓reduceIte, bind_ok] at happly; exact (ok_inj happly).symm
            exact hdispatch_local_bump (by simp [tcpSettingAsk, hv]) hrow1_eq
          · have hv0 : v.val ≠ 0 := fun h0 => hv (UScalar.eq_of_val_eq h0)
            exact hdispatch_rfc (.setTtl v.val) trivial (by simp) (by simp [tcpSettingAsk, hv0, UserCall.toAsk])
              (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => by
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
                · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
                · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
                · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
                · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
                · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
                  exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
                · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
                · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
                · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ v.val rfl, hwf1.hop_limit_eq]; simp [hv])
      | R1Ms _ =>
        have hrow1_eq : row1 = row_now := by unfold conn.Conn.apply_setting at happly; exact (ok_inj happly).symm
        exact hdispatch_local_bump rfl hrow1_eq
      | Timestamps on =>
        exact hdispatch_typed (.setTimestampOffer on) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq), hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | Ecn on =>
        exact hdispatch_typed (.setEcnOffer on) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq), hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | AckDelayMs ms =>
        apply hdispatch_typed (.setAckDelay (min ms.val 200)) trivial rfl
        rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_ackDelay_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ChallengeAckLimit limit =>
        apply hdispatch_typed (.setChallengeLimit limit.val) trivial rfl
        rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_challengeLimit_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ChallengeAckIntervalMs ms =>
        apply hdispatch_typed (.setChallengeInterval (if ms.val = 0 then 1 else ms.val)) trivial rfl
        rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_challengeInterval_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end StatusSet

#print axioms call_set_plus

end TcpLayerTopRowsInvPlusHost
