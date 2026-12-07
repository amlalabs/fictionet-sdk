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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.SettingsDefault

/-! # TcpLayerTopHandshakeStatusSet: the challenge-ACK policy settings -/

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

theorem challenge_policy_default :
    conn.Settings.DEFAULT.challenge_limit.val =
        challengeLimitNow tcpEndpointConfig ([] : List (Entry Msg)) ∧
      conn.Settings.DEFAULT.challenge_interval_ms.val =
        challengeIntervalNow tcpEndpointConfig ([] : List (Entry Msg)) := by
  rewrite [conn.Settings.DEFAULT_eq]; unfold challengeLimitNow challengeIntervalNow
    conn.DEFAULT_CHALLENGE_LIMIT conn.DEFAULT_CHALLENGE_INTERVAL_MS
  exact ⟨rfl, rfl⟩

/-- Setting a challenge limit preserves the live count bound after native clamping. -/
theorem set_challenge_limit_sync {B E M : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} (cfg : EndpointConfig) (localCfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (limit : U32)
    (run : conn.Conn.apply_setting bR bM eR eM row (.ChallengeAckLimit limit) = ok row')
    (interval : row.settings.challenge_interval_ms.val = challengeIntervalNow cfg tr)
    (used : row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince localCfg a tr
      row.incarnation.challenge.window_ms.val) :
    let tr' := tr ++ [.user t (.setChallengeLimit limit.val)]
    row'.settings.challenge_limit.val = challengeLimitNow cfg tr' ∧
      row'.settings.challenge_interval_ms.val = challengeIntervalNow cfg tr' ∧
      row'.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince localCfg a tr'
        row'.incarnation.challenge.window_ms.val := by
  have facts := apply_setting_challengeLimit_readback bR bM eR eM row limit
  rw [facts.1] at run
  obtain rfl := ok_inj run
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold challengeLimitNow settingsNow
    rw [Settings.read_append]
    rfl
  · unfold challengeIntervalNow settingsNow at interval ⊢
    rw [Settings.read_append]
    exact interval
  · rw [facts.2, TcpLayerTopDataRfcRx.challengeCountSince_snoc]
    exact (Nat.min_le_left _ _).trans used

/-- Setting a challenge interval preserves the count and changes the effective interval. -/
theorem set_challenge_interval_sync {B E M : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} (cfg : EndpointConfig) (localCfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ms : U64)
    (run : conn.Conn.apply_setting bR bM eR eM row (.ChallengeAckIntervalMs ms) = ok row')
    (limit : row.settings.challenge_limit.val = challengeLimitNow cfg tr)
    (used : row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince localCfg a tr
      row.incarnation.challenge.window_ms.val) :
    let tr' := tr ++ [.user t (.setChallengeInterval (if ms.val = 0 then 1 else ms.val))]
    row'.settings.challenge_limit.val = challengeLimitNow cfg tr' ∧
      row'.settings.challenge_interval_ms.val = challengeIntervalNow cfg tr' ∧
      row'.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince localCfg a tr'
        row'.incarnation.challenge.window_ms.val := by
  have facts := apply_setting_challengeInterval_readback bR bM eR eM row ms
  rw [facts.1] at run
  obtain rfl := ok_inj run
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold challengeLimitNow settingsNow at limit ⊢
    rw [Settings.read_append]
    exact limit
  · rw [facts.2]
    unfold challengeIntervalNow settingsNow
    rw [Settings.read_append]
    change max 1 ms.val = max 1 (if ms.val = 0 then 1 else ms.val)
    split <;> simp_all
  · rw [TcpLayerTopDataRfcRx.challengeCountSince_snoc]
    exact used

end TcpLayerTopHandshakeStatusSet
