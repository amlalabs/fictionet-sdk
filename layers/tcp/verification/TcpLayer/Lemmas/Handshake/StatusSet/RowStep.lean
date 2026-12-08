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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopHandshakeStatusSet: SettingsMatch, RowStepOk and the observations of a setting -/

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

/-! ## Shared `TcpTopRel` stepper for updating one live slot with `SettingPreserves` -/

/-- The 9 mutable per-connection settings conjuncts of `RowMatchesInc.settings_sync`. -/
def SettingsMatch {Bf Rn : Type} (tr : List (Entry Msg)) (row : conn.Conn Bf Rn) : Prop :=
  nagleOn tcpEndpointConfig tr = (match row.nagle with | .On => true | .Off => false) ∧
  cubicOn tr = (match row.settings.algorithm with | .Cubic => true | .Reno => false) ∧
  r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) =
    (if row.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val)) ∧
  userTimeoutNow tr = (if row.user_timeout_ms = seq.FAR then none else some row.user_timeout_ms.val) ∧
  (keepAliveNow tcpEndpointConfig tr).1 = (row.keep_alive_ms != seq.FAR) ∧
  (row.keep_alive_ms ≠ seq.FAR → (keepAliveNow tcpEndpointConfig tr).2 = row.keep_alive_ms.val) ∧
  reportsOn tcpEndpointConfig tr = (match row.settings.reports with | .On => true | .Off => false) ∧
  diffservNow tcpEndpointConfig tr = row.tos.val / 4 ∧
  ttlNow tcpEndpointConfig tr = (match row.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val)

theorem reopenBody_latest_settings {Bf Rn : Type}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {inc inc' prev : Inc Msg} {saved : conn.Incarnation} {settings : conn.Settings}
    {prevMax : U64} {ends : conn.Ends} {stored now : Nat} {row' : conn.Conn Bf Rn}
    (body : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev
      saved settings prevMax ends stored now)
    (pair : inc'.pair = inc.pair)
    (matched : SettingsMatch (entries inc'.log) row')
    (keepAlive : row'.keep_alive_ms = seq.FAR ∨
      (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (userTimeout : row'.user_timeout_ms = seq.FAR ∨
      (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) :
    TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev
      saved row'.settings prevMax ends stored now := by
  unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
  dsimp only at body ⊢
  rw [pair]
  repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
  obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩ := matched
  refine ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, ?_⟩
  replace body := body.2.2.2.2.2.2.2.2.2
  repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
  exact ⟨keepAlive, userTimeout, body.2.2⟩

theorem setting_observations_snoc {M : Type} (cfg : EndpointConfig)
    (tr : List (Entry M)) (t : Nat) (call : UserCall)
    (other : match call with
      | .setTimestampOffer _ | .setEcnOffer _ | .setAckDelay _
      | .setChallengeLimit _ | .setChallengeInterval _ | .setFinTimeout _ => True
      | _ => False) :
    let next := tr ++ [.user t call]
    nagleOn cfg next = nagleOn cfg tr ∧ cubicOn next = cubicOn tr ∧
    r2Now cfg next = r2Now cfg tr ∧ userTimeoutNow next = userTimeoutNow tr ∧
    keepAliveNow cfg next = keepAliveNow cfg tr ∧ reportsOn cfg next = reportsOn cfg tr ∧
    diffservNow cfg next = diffservNow cfg tr ∧ ttlNow cfg next = ttlNow cfg tr := by
  cases call <;> try contradiction
  all_goals
    simp [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
      ttlNow, lastCall]

/-- Shared per-row invariant preservation bundle for `STATUS` and `Set`. -/
structure RowStepOk {Bf Rn : Type} (row row' : conn.Conn Bf Rn) (t : Nat) : Prop where
  preserves       : SettingPreserves { row with now := row'.now } row'
  reports_urg_rem : row'.reports.urgent_remaining = row.reports.urgent_remaining
  retrans_probe   : row'.retrans.probe_since = row.retrans.probe_since
  has_rx_ack      : row'.has_rx_ack_window = row.has_rx_ack_window
  last_rx_ack     : row'.last_rx_ack_window = row.last_rx_ack_window
  ecn_ece         : row'.ecn.ece_owed = row.ecn.ece_owed
  ecn_cwr         : row'.ecn.cwr_owed = row.ecn.cwr_owed
  ecn_red         : row'.ecn.reduced_until = row.ecn.reduced_until
  ecn_th          : row'.ecn.timer_hold = row.ecn.timer_hold
  karn_eq         : row'.karn = row.karn
  probe_ans_eq    : row'.probe_answered = row.probe_answered
  probes_le       : row'.probes_unanswered.val ≤ row.probes_unanswered.val
  probe_clear     : row.keep_alive_owed = .No → row'.keep_alive_owed = .No
  ka_owed_eq      : row'.keep_alive_owed = conn.KeepAlive.Owed → row'.keep_alive_ms = row.keep_alive_ms
  last_heard_ok   : row'.idle = conn.Idle.On → t ≤ row'.last_heard.val ∨ (row.idle = conn.Idle.On ∧ row'.last_heard = row.last_heard)
  ka_from_ok      : row'.idle = conn.Idle.On → t ≤ row'.keep_alive_from.val ∨ (row.idle = conn.Idle.On ∧ row'.keep_alive_from = row.keep_alive_from)
  out_sync        : HasFourTuple row'.state → row'.send.una.val < row'.send.max.val → row'.idle = conn.Idle.On →
    row'.outstanding_since = row'.retrans.una_since
  r1_adv_reports  : row'.retrans.r1_advised = true → row'.settings.reports = conn.ReportSwitch.On →
    row.settings.reports = conn.ReportSwitch.On
  cold_mask_sound : ColdMaskSound row'
  ack_delay_le    : row'.ack_delay_ms.val ≤ 200
  challenge_le    : row'.challenge.count.val ≤ row'.settings.challenge_limit.val
  keep_alive_ms   : row'.keep_alive_ms = seq.FAR ∨ (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms : row'.user_timeout_ms = seq.FAR ∨ (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)
  keep_alive_intvl_ms : 1 ≤ row'.settings.keep_alive_intvl_ms.val ∧ row'.settings.keep_alive_intvl_ms.val ≤ seq.FAR.val / 4
  keep_alive_probes : 2 ≤ row'.settings.keep_alive_probes.val ∧ row'.settings.keep_alive_probes.val ≤ 127
  idle_off_iff    : row'.idle = conn.Idle.Off ↔ (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR)
  listen_wake     : row'.state = .Listen → row'.timers.wake = seq.FAR
  idle_times_le   : HasFourTuple row'.state →
    row'.keep_alive_from.val ≤ row'.now.val ∧ row'.outstanding_since.val ≤ row'.now.val ∧ row'.last_heard.val ≤ row'.now.val
  idle_deadlines  :
    row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val ∧
    (row'.keep_alive_ms = seq.FAR → row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.Off →
      row'.keep_alive_at = seq.FAR ∧ row'.user_timeout_at = seq.FAR ∧ row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.On →
      row'.keep_alive_at.val = keepAliveDeadline row' ∧ row'.user_timeout_at.val = userTimeoutDeadline row') ∧
    KaOwedDue row'
  ut_valid        : row'.user_timeout_at ≠ seq.FAR →
    row'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row'.state ∧
    (row'.send.una.val < row'.send.max.val ∨ (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))
  idle_pos_elig   : row'.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row' ∧ ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.timers.idle.val
  syn_opts_ok     : TcpLayerUser.connSynOfferUnsettled row' = true →
    TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row ∧ row'.ecn.enabled = row.ecn.enabled
  retrans_r2_syn  : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms

theorem rowStepOk_of_settingWf {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {t : Nat}
    (hwf : SettingWf { row with now := row'.now } row' setting)
    (ht_le : t ≤ row'.now.val) :
    RowStepOk row row' t where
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
  ka_owed_eq := hwf.ka_owed_eq
  last_heard_ok := fun hon => (hwf.last_heard_eq hon).imp (fun heq => by rw [heq]; exact ht_le) id
  ka_from_ok := fun hon => (hwf.ka_from_eq hon).imp (fun heq => by rw [heq]; exact ht_le) id
  out_sync := hwf.out_sync
  r1_adv_reports := hwf.r1_adv_reports
  cold_mask_sound := hwf.cold_mask_sound
  ack_delay_le := hwf.ack_delay_le
  challenge_le := hwf.challenge_le
  keep_alive_ms := hwf.keep_alive_ms
  user_timeout_ms := hwf.user_timeout_ms
  keep_alive_intvl_ms := hwf.keep_alive_intvl_ms
  keep_alive_probes := hwf.keep_alive_probes
  idle_off_iff := hwf.idle_off_iff
  listen_wake := hwf.listen_wake
  idle_times_le := hwf.idle_times_le
  idle_deadlines := hwf.idle_deadlines
  ut_valid := hwf.ut_valid
  idle_pos_elig := hwf.idle_pos_elig
  syn_opts_ok := hwf.syn_opts_ok
  retrans_r2_syn := hwf.preserves.retrans_r2_syn

end TcpLayerTopHandshakeStatusSet
