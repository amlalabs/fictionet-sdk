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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.FinWait2
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.StartKeeping
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopHandshakeStatusSet: SettingWf, the setting reads and the per-setting steps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! ## Full invariant-preservation spec for `conn.Conn.apply_setting` -/

structure SettingWf {B E : Type} (c c' : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting) : Prop where
  preserves       : SettingPreserves c c'
  reports_urg_rem : c'.reports.urgent_remaining = c.reports.urgent_remaining
  retrans_probe   : c'.retrans.probe_since = c.retrans.probe_since
  has_rx_ack      : c'.has_rx_ack_window = c.has_rx_ack_window
  last_rx_ack     : c'.last_rx_ack_window = c.last_rx_ack_window
  ecn_ece         : c'.ecn.ece_owed = c.ecn.ece_owed
  ecn_cwr         : c'.ecn.cwr_owed = c.ecn.cwr_owed
  ecn_red         : c'.ecn.reduced_until = c.ecn.reduced_until
  ecn_th          : c'.ecn.timer_hold = c.ecn.timer_hold
  karn_eq         : c'.karn = c.karn
  probe_ans_eq    : c'.probe_answered = c.probe_answered
  probes_le       : c'.probes_unanswered.val ≤ c.probes_unanswered.val
  probe_clear     : c.keep_alive_owed = .No → c'.keep_alive_owed = .No
  ka_owed_eq      : c'.keep_alive_owed = conn.KeepAlive.Owed → c'.keep_alive_ms = c.keep_alive_ms
  last_heard_eq   : c'.idle = conn.Idle.On → c'.last_heard = c.now ∨ (c.idle = conn.Idle.On ∧ c'.last_heard = c.last_heard)
  ka_from_eq      : c'.idle = conn.Idle.On → c'.keep_alive_from = c.now ∨ (c.idle = conn.Idle.On ∧ c'.keep_alive_from = c.keep_alive_from)
  out_sync        : HasFourTuple c'.state → c'.send.una.val < c'.send.max.val → c'.idle = conn.Idle.On →
    c'.outstanding_since = c'.retrans.una_since
  r1_adv_reports  : c'.retrans.r1_advised = true → c'.settings.reports = conn.ReportSwitch.On →
    c.settings.reports = conn.ReportSwitch.On
  cold_mask_sound : ColdMaskSound c'
  ack_delay_le    : c'.ack_delay_ms.val ≤ 200
  challenge_le    : c'.challenge.count.val ≤ c'.settings.challenge_limit.val
  keep_alive_ms   : c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms : c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)
  keep_alive_intvl_ms : 1 ≤ c'.settings.keep_alive_intvl_ms.val ∧ c'.settings.keep_alive_intvl_ms.val ≤ seq.FAR.val / 4
  keep_alive_probes : 2 ≤ c'.settings.keep_alive_probes.val ∧ c'.settings.keep_alive_probes.val ≤ 127
  idle_off_iff    : c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)
  listen_wake     : c'.state = .Listen → c'.timers.wake = seq.FAR
  idle_times_le   : HasFourTuple c'.state →
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val
  idle_deadlines  :
    c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
    (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
    (c'.idle = conn.Idle.Off →
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧ c'.keep_alive_owed = conn.KeepAlive.No) ∧
    (c'.idle = conn.Idle.On →
      c'.keep_alive_at.val = keepAliveDeadline c' ∧ c'.user_timeout_at.val = userTimeoutDeadline c') ∧
    KaOwedDue c'
  ut_valid        : c'.user_timeout_at ≠ seq.FAR →
    c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
    (c'.send.una.val < c'.send.max.val ∨ (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))
  idle_pos_elig   : c'.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive c' ∧ ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val
  nagle_eq        : c'.nagle = match setting with | .Nagle on => (if on then .On else .Off) | _ => c.nagle
  cubic_eq        : c'.settings.algorithm = match setting with | .Cubic on => (if on then .Cubic else .Reno) | _ => c.settings.algorithm
  r2_eq           : c'.settings.r2_ms = match setting with
    | .R2Ms ms => ms
    | _ => c.settings.r2_ms
  ut_ms_set       : ∀ ms, setting = .UserTimeoutMs ms →
    (c'.user_timeout_ms = seq.FAR ↔ ms = seq.FAR) ∧
    (ms ≠ seq.FAR → c'.user_timeout_ms.val = tcpClampIdleMs ms.val)
  ut_ms_other     : (∀ ms, setting ≠ .UserTimeoutMs ms) → c'.user_timeout_ms = c.user_timeout_ms
  ka_ms_set       : ∀ ms, setting = .KeepAliveMs ms →
    (c'.keep_alive_ms = seq.FAR ↔ ms = seq.FAR) ∧
    (ms ≠ seq.FAR → c'.keep_alive_ms.val = tcpClampIdleMs ms.val)
  ka_ms_other     : (∀ ms, setting ≠ .KeepAliveMs ms) → c'.keep_alive_ms = c.keep_alive_ms
  reports_en_eq   : c'.settings.reports = match setting with | .Reports on => (if on then .On else .Off) | _ => c.settings.reports
  tos_eq          : c'.tos = match setting with | .Tos v => v &&& 252#u8 | _ => c.tos
  hop_limit_eq    : c'.hop_limit = match setting with
    | .HopLimit .Default => none
    | .HopLimit (.Set v) => if v = 0#u8 then c.hop_limit else some v
    | _ => c.hop_limit
  syn_opts_ok     : TcpLayerUser.connSynOfferUnsettled c' = true →
    TcpLayerUser.connSynTimestampOffer c' = TcpLayerUser.connSynTimestampOffer c ∧ c'.ecn.enabled = c.ecn.enabled
  /-- Only a SET turning the Timestamps offer on can turn the SYN's offer on. -/
  syn_offer_le    : setting ≠ .Timestamps true →
    TcpLayerUser.connSynTimestampOffer c' = true → TcpLayerUser.connSynTimestampOffer c = true
  /-- `apply_setting` keeps the timestamp offset; `host_set` seats it after (`setStamp`). -/
  ts_offset_eq    : c'.send_cold.ts_offset = c.send_cold.ts_offset

theorem start_keeping_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hcms : ColdMaskSound c)
    (hka_ow : c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No)
    (huna_le : HasFourTuple c.state → c.retrans.una_since.val ≤ c.now.val)
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val)
    (hout_sync : HasFourTuple c.state → c.send.una.val < c.send.max.val → c.idle = conn.Idle.On →
      c.outstanding_since = c.retrans.una_since) :
    ∃ c' : conn.Conn B E,
      alive.Conn.start_keeping bR bM eR eM c = ok c' ∧
      c'.state = c.state ∧ c'.now = c.now ∧ c'.send = c.send ∧ c'.retrans = c.retrans ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.challenge = c.challenge ∧
      c'.nagle = c.nagle ∧ c'.cc = c.cc ∧ c'.reports = c.reports ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.ecn = c.ecn ∧
      c'.offer_timestamps = c.offer_timestamps ∧
      c'.has_rx_ack_window = c.has_rx_ack_window ∧ c'.last_rx_ack_window = c.last_rx_ack_window ∧
      c'.karn = c.karn ∧ c'.probe_answered = c.probe_answered ∧
      c'.timers = c.timers ∧ ColdMaskSound c' ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      c'.probes_unanswered.val ≤ c.probes_unanswered.val ∧
      (c.keep_alive_owed = .No → c'.keep_alive_owed = .No) ∧
      (c'.last_heard = c.now ∨ (c.idle = conn.Idle.On ∧ c'.last_heard = c.last_heard)) ∧
      (c'.keep_alive_from = c.now ∨ (c.idle = conn.Idle.On ∧ c'.keep_alive_from = c.keep_alive_from)) ∧
      (HasFourTuple c'.state → c'.send.una.val < c'.send.max.val → c'.outstanding_since = c'.retrans.una_since) ∧
      (HasFourTuple c'.state →
        c'.keep_alive_from.val ≤ c'.now.val ∧ c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val) ∧
      c'.settings = c.settings ∧ c'.send_cold = c.send_cold ∧
      (KaOwedDue c → KaOwedDue c') := by
  rw [TcpEffect.start_keeping_eq]
  unfold TcpEffect.startKeepingRow
  cases hid : c.incarnation.idle with
  | On =>
    exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hcms, hka_ow, Nat.le_refl _, id, Or.inr ⟨hid, rfl⟩, Or.inr ⟨hid, rfl⟩,
      fun hft hlt => hout_sync hft hlt hid, htimes, rfl, rfl, id⟩
  | Off =>
    by_cases hgt : c.incarnation.send.max > c.incarnation.send.una
    · simp only [hgt, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hcms, fun _ => rfl, Nat.zero_le _, (fun _ => rfl), Or.inl rfl, Or.inl rfl,
        fun _ _ => rfl, fun hft => ⟨Nat.le_refl _, huna_le hft, Nat.le_refl _⟩, rfl, rfl,
        fun _ => KaOwedDue.of_no rfl⟩
    · simp only [hgt, ↓reduceIte]
      have hle_um : ¬ c.send.una.val < c.send.max.val := by
        intro hlt; exact hgt (show c.send.max.val > c.send.una.val by omega)
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hcms, fun _ => rfl, Nat.zero_le _, (fun _ => rfl), Or.inl rfl, Or.inl rfl,
        fun _ hlt => False.elim (hle_um hlt), fun _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, rfl,
        fun _ => KaOwedDue.of_no rfl⟩

theorem settle_idle_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ idl : conn.Idle,
      alive.Conn.settle_idle bR bM eR eM c = ok { c with incarnation.idle := idl } ∧
      (idl = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR)) := by
  have hand_far : (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR ↔
      c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR := by
    have hfar_all : ∀ k, k < 64 → seq.FAR.bv.getLsbD k = true := by
      intro k hk
      have h1 : (seq.FAR.bv : BitVec 64) = BitVec.allOnes 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_allOnes]
        change seq.FAR.val = 2 ^ 64 - 1
        simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
      change (seq.FAR.bv : BitVec 64).getLsbD k = true
      rw [h1, BitVec.getLsbD_allOnes]
      exact decide_eq_true hk
    constructor
    · intro heq
      have hbv : c.keep_alive_ms.bv &&& c.user_timeout_ms.bv = seq.FAR.bv := by
        simpa only [UScalar.bv_and] using congrArg UScalar.bv heq
      refine ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat ?_),
              UScalar.eq_of_val_eq (congrArg BitVec.toNat ?_)⟩
      · apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbi := congrArg (fun v => v.getLsbD k) hbv
        rw [BitVec.getLsbD_and, hfar_all k hk, Bool.and_eq_true] at hbi
        rw [hfar_all k hk]; exact hbi.1
      · apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbi := congrArg (fun v => v.getLsbD k) hbv
        rw [BitVec.getLsbD_and, hfar_all k hk, Bool.and_eq_true] at hbi
        rw [hfar_all k hk]; exact hbi.2
    · rintro ⟨h1, h2⟩; rw [h1, h2]
      apply UScalar.eq_of_val_eq
      apply congrArg BitVec.toNat
      rw [UScalar.bv_and]
      exact BitVec.and_self
  simp only [TcpLayerSettleIdle.settle_idle_eq, TcpLayerSettleIdle.idleOf]
  by_cases h : (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR
  · exact ⟨.Off, by simp only [h, ↓reduceIte], by simp [hand_far.mp h]⟩
  · refine ⟨.On, by simp only [h, ↓reduceIte], ?_⟩
    exact ⟨(fun hc => by cases hc), (fun hp => False.elim (h (hand_far.mpr hp)))⟩

theorem tos_mask_div4 (v : U8) : (v &&& 252#u8).val / 4 = v.val / 4 := by
  have hv : v.val < 2 ^ 8 := by scalar_tac
  have h252 : (252#u8 : U8).val = 252 := rfl
  rw [UScalar.val_and, h252]
  rw [← Nat.shiftRight_eq_div_pow _ 2, ← Nat.shiftRight_eq_div_pow _ 2]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hi : i < 6
  · have hbit : (252 : Nat).testBit (2 + i) = true := by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    rw [hbit, Bool.and_true]
  · have h0 : v.val.testBit (2 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ 2 + i)))
    rw [h0, Bool.false_and]

/-- What a SET leaves of the future Timestamps offer and the challenge ACK
limit and interval. -/
def SettingReadsStep {B E : Type} (c c' : conn.Conn B E)
    (setting : fictionet_interface_streams.tcp.TcpSetting) : Prop :=
  c'.settings.offer_timestamps = (match setting with
    | .Timestamps on => on
    | _ => c.settings.offer_timestamps) ∧
  c'.settings.challenge_limit = (match setting with
    | .ChallengeAckLimit limit => limit
    | _ => c.settings.challenge_limit) ∧
  c'.settings.challenge_interval_ms = (match setting with
    | .ChallengeAckIntervalMs ms => if ms = 0#u64 then 1#u64 else ms
    | _ => c.settings.challenge_interval_ms) ∧
  c'.settings.fin_timeout_ms = (match setting with
    | .FinTimeoutMs ms => TcpEffect.lesser ms conn.TCP_FIN_TIMEOUT_MAX_MS
    | _ => c.settings.fin_timeout_ms)

/-- A SET with no RFC-visible call keeps the three reads. -/
theorem settingReadsStep_local {B E : Type} {c c' : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (step : SettingReadsStep c c' setting) (local_ : tcpSettingAsk setting = .setLocal) :
    c'.settings.offer_timestamps = c.settings.offer_timestamps ∧
    c'.settings.challenge_limit = c.settings.challenge_limit ∧
    c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms ∧
    c'.settings.fin_timeout_ms = c.settings.fin_timeout_ms := by
  obtain ⟨offer, limit, interval, fin⟩ := step
  cases setting <;> simp_all [tcpSettingAsk]

/-- The Timestamps offer, challenge ACK settings and FIN-WAIT-2 interval read from a log. -/
abbrev SettingsReads {Bf Rn : Type} (tr : List (Entry Msg)) (row : conn.Conn Bf Rn) : Prop :=
  RowSettingsRead row tr

private theorem lastCall_snoc_of_ask {α : Type} {tr : List (Entry Msg)} {uc : UserCall}
    {t : Nat} {ask : UserAsk} (typed : uc.toAsk = ask)
    (read : UserCall → Option α) (asked : UserAsk → Option α) (defaultValue : α)
    (agrees : ∀ c, read c = asked c.toAsk) :
    (lastCall (tr ++ [.user t uc]) read).getD defaultValue =
      (asked ask).getD ((lastCall tr read).getD defaultValue) := by
  rw [lastCall_append, ← typed, ← agrees]
  cases observation : read uc <;> simp [lastCall, observation]

/-- The FIN-WAIT-2 setting in the log agrees with the value stored by a SET. -/
theorem settingsReads_snoc_fin_timeout {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {tr : List (Entry Msg)} {t : Nat}
    {uc : UserCall} (step : SettingReadsStep row row' setting)
    (typed : uc.toAsk = tcpSettingAsk setting)
    (prior : row.settings.fin_timeout_ms.val = (settingsNow tcpEndpointConfig tr).finTimeoutMs) :
    row'.settings.fin_timeout_ms.val = (settingsNow tcpEndpointConfig (tr ++ [.user t uc])).finTimeoutMs := by
  change row'.settings.fin_timeout_ms.val = (lastCall (tr ++ [.user t uc])
    (fun | .setFinTimeout ms => some ms | _ => none)).getD 60000
  rw [lastCall_snoc_of_ask typed _ (fun | .setFinTimeout ms => some ms | _ => none) _
    (by intro c; cases c <;> rfl), step.2.2.2]
  cases setting
  case FinTimeoutMs ms =>
    simp [tcpSettingAsk, TcpEffect.lesser_val, conn.TCP_FIN_TIMEOUT_MAX_MS]
  case HopLimit limit =>
    cases limit <;> simp only [tcpSettingAsk] <;> (try split_ifs) <;> exact prior
  all_goals
    simp only [tcpSettingAsk]
    try split_ifs
    all_goals exact prior

/-- A call without a SET effect keeps the reads of a row whose settings it keeps. -/
theorem settingsReads_snoc_other {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {tr : List (Entry Msg)} {e : Entry Msg} (same : row'.settings = row.settings)
    (other : e.setting = false) (prior : SettingsReads tr row) :
    SettingsReads (tr ++ [e]) row' := by
  have unchanged : ∀ x ∈ [e], x.setting = false := by simpa using other
  exact RowSettingsRead.of_log_reads prior same
    (by rw [Settings.read_append, Settings.read_of_noSettings _ _ unchanged])
    (settingsNow_append_noSettings tr [e] unchanged)

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- A STATUS or SET call moves the setting reads exactly as the native SET does. -/
theorem settingsReads_snoc_setting {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {tr : List (Entry Msg)} {t : Nat}
    {uc : UserCall} (step : SettingReadsStep row row' setting)
    (ask : uc.toAsk = tcpSettingAsk setting) (prior : SettingsReads tr row) :
    SettingsReads (tr ++ [.user t uc]) row' := by
  obtain ⟨offer0, limit0, interval0, fin0⟩ := prior
  have finRead := settingsReads_snoc_fin_timeout (t := t) step ask fin0
  obtain ⟨offer, limit, interval, fin⟩ := step
  clear fin
  have offer1 : row.settings.offer_timestamps =
      (lastCall tr fun | .setTimestampOffer on => some on | _ => none).getD false := offer0
  have limit1 : row.settings.challenge_limit.val =
      (lastCall tr fun | .setChallengeLimit n => some n | _ => none).getD 100 := limit0
  have interval1 : row.settings.challenge_interval_ms.val =
      (lastCall tr fun | .setChallengeInterval ms => some (max 1 ms) | _ => none).getD 1000 := interval0
  clear offer0 limit0 interval0
  have logged2 {α : Type} (f : UserCall → Option α) (g : UserAsk → Option α) (d : α)
      (hfg : ∀ c, f c = g c.toAsk) := lastCall_snoc_of_ask (tr := tr) (t := t) ask f g d hfg
  refine ⟨?_, ?_, ?_, finRead⟩
  · show _ = (lastCall (tr ++ [.user t uc]) _).getD _
    rw [logged2 (g := fun | .setTimestampOffer on => some on | _ => none), offer]
    · cases setting
      case HopLimit hl => cases hl <;> simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact offer1
      all_goals simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact offer1
    · intro c; cases c <;> rfl
  · show _ = (lastCall (tr ++ [.user t uc]) _).getD _
    rw [logged2 (g := fun | .setChallengeLimit n => some n | _ => none), limit]
    · cases setting
      case HopLimit hl => cases hl <;> simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact limit1
      all_goals simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact limit1
    · intro c; cases c <;> rfl
  · show _ = (lastCall (tr ++ [.user t uc]) _).getD _
    rw [logged2 (g := fun | .setChallengeInterval ms => some (max 1 ms) | _ => none), interval]
    · cases setting
      case ChallengeAckIntervalMs ms =>
        simp only [tcpSettingAsk, Option.getD_some]
        by_cases zero : ms = 0#u64
        · subst zero; rfl
        · have nz : ms.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
          simp only [zero, nz, ↓reduceIte]; omega
      case HopLimit hl => cases hl <;> simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact interval1
      all_goals simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact interval1
    · intro c; cases c <;> rfl


end TcpLayerTopHandshakeStatusSet
