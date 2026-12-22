module

public import FictionetLayerTcp.Groups.conn_Conn_syn_offer_unsettled
import Library
public import FictionetLayerTcp.Groups.conn_Conn_apply_setting
public import FictionetLayerTcp.Groups.conn_Conn_set_timestamps
import all FictionetLayerTcp.Groups.conn_Conn_apply_setting

/-! # `Conn::apply_setting`, the one place proofs read it

Applies one per-connection
[`TcpSetting`](fictionet_interface_streams::tcp::TcpSetting).

`apply_setting_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.apply_setting`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::apply_setting`. -/
theorem conn.Conn.apply_setting_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
  (setting : fictionet_interface_streams.tcp.TcpSetting) :
  conn.Conn.apply_setting coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self setting = (do
  match setting with
  | fictionet_interface_streams.tcp.TcpSetting.Nagle on =>
    user.Conn.set_nagle coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self on
  | fictionet_interface_streams.tcp.TcpSetting.R2Ms ms =>
    conn.Conn.set_r2 coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ms
  | fictionet_interface_streams.tcp.TcpSetting.R1Ms _ => ok self
  | fictionet_interface_streams.tcp.TcpSetting.UserTimeoutMs ms =>
    alive.Conn.set_user_timeout coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self ms
  | fictionet_interface_streams.tcp.TcpSetting.KeepAliveMs ms =>
    alive.Conn.set_keep_alive coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self ms
  | fictionet_interface_streams.tcp.TcpSetting.KeepAliveIntvlMs ms =>
    alive.Conn.set_keep_alive_intvl coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self ms
  | fictionet_interface_streams.tcp.TcpSetting.KeepAliveProbes n =>
    alive.Conn.set_keep_alive_probes coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self n
  | fictionet_interface_streams.tcp.TcpSetting.FinTimeoutMs ms =>
    alive.Conn.set_fin_timeout coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self ms
  | fictionet_interface_streams.tcp.TcpSetting.Reports on =>
    conn.Conn.set_reports coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self on
  | fictionet_interface_streams.tcp.TcpSetting.Tos tos =>
    conn.Conn.set_tos coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self tos
  | fictionet_interface_streams.tcp.TcpSetting.HopLimit hl =>
    match hl with
    | fictionet_interface_streams.tcp.TcpHopLimit.Default =>
      let (_, self1) ←
        conn.Conn.set_hop_limit coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst self none
      ok self1
    | fictionet_interface_streams.tcp.TcpHopLimit.Set v =>
      let (_, self1) ←
        conn.Conn.set_hop_limit coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst self (some v)
      ok self1
  | fictionet_interface_streams.tcp.TcpSetting.Timestamps on =>
    conn.Conn.set_timestamps coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self on
  | fictionet_interface_streams.tcp.TcpSetting.Ecn on =>
    conn.Conn.set_ecn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self on
  | fictionet_interface_streams.tcp.TcpSetting.AckDelayMs ms =>
    if ms > 200#u64
    then
      ok
        { self with settings := { self.settings with ack_delay_ms := 200#u64 }
        }
    else ok { self with settings := { self.settings with ack_delay_ms := ms } }
  | fictionet_interface_streams.tcp.TcpSetting.Cubic on =>
    if on
    then
      conn.Conn.set_congestion_control coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst self congestion.Algorithm.Cubic
    else
      conn.Conn.set_congestion_control coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst self congestion.Algorithm.Reno
  | fictionet_interface_streams.tcp.TcpSetting.ChallengeAckLimit limit =>
    conn.Conn.set_challenge_ack_limit coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self limit
  | fictionet_interface_streams.tcp.TcpSetting.ChallengeAckIntervalMs ms =>
    conn.Conn.set_challenge_ack_interval coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self ms) := by
  unfold conn.Conn.apply_setting; rfl

/-- The dispatch selected by a connection setting, including its returned row. -/
inductive ApplySettingRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    fictionet_interface_streams.tcp.TcpSetting → conn.Conn B E → Prop
  | nagle {on : Bool} {after : conn.Conn B E}
      (settingRun : user.Conn.set_nagle bR bM eR eM row on = ok after) :
      ApplySettingRun bR bM eR eM row (.Nagle on) after
  | r2 {ms : U64} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_r2 bR bM eR eM row ms = ok after) :
      ApplySettingRun bR bM eR eM row (.R2Ms ms) after
  | userTimeout {ms : U64} {after : conn.Conn B E}
      (settingRun : alive.Conn.set_user_timeout bR bM eR eM row ms = ok after) :
      ApplySettingRun bR bM eR eM row (.UserTimeoutMs ms) after
  | keepAlive {ms : U64} {after : conn.Conn B E}
      (settingRun : alive.Conn.set_keep_alive bR bM eR eM row ms = ok after) :
      ApplySettingRun bR bM eR eM row (.KeepAliveMs ms) after
  | keepAliveIntvl {ms : U64} {after : conn.Conn B E}
      (settingRun : alive.Conn.set_keep_alive_intvl bR bM eR eM row ms = ok after) :
      ApplySettingRun bR bM eR eM row (.KeepAliveIntvlMs ms) after
  | keepAliveProbes {n : U8} {after : conn.Conn B E}
      (settingRun : alive.Conn.set_keep_alive_probes bR bM eR eM row n = ok after) :
      ApplySettingRun bR bM eR eM row (.KeepAliveProbes n) after
  | finTimeout {ms : U64} {after : conn.Conn B E}
      (settingRun : alive.Conn.set_fin_timeout bR bM eR eM row ms = ok after) :
      ApplySettingRun bR bM eR eM row (.FinTimeoutMs ms) after
  | reports {on : Bool} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_reports bR bM eR eM row on = ok after) :
      ApplySettingRun bR bM eR eM row (.Reports on) after
  | tos {tos : U8} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_tos bR bM eR eM row tos = ok after) :
      ApplySettingRun bR bM eR eM row (.Tos tos) after
  | timestamps {on : Bool} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_timestamps bR bM eR eM row on = ok after) :
      ApplySettingRun bR bM eR eM row (.Timestamps on) after
  | ecn {on : Bool} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_ecn bR bM eR eM row on = ok after) :
      ApplySettingRun bR bM eR eM row (.Ecn on) after
  | cubic {on : Bool} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_congestion_control bR bM eR eM row (if on then .Cubic else .Reno) = ok after) :
      ApplySettingRun bR bM eR eM row (.Cubic on) after
  | challengeLimit {limit : U32} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_challenge_ack_limit bR bM eR eM row limit = ok after) :
      ApplySettingRun bR bM eR eM row (.ChallengeAckLimit limit) after
  | challengeInterval {ms : U64} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_challenge_ack_interval bR bM eR eM row ms = ok after) :
      ApplySettingRun bR bM eR eM row (.ChallengeAckIntervalMs ms) after
  | r1 (ms : U64) : ApplySettingRun bR bM eR eM row (.R1Ms ms) row
  | hopDefault {accepted : Bool} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_hop_limit bR bM eR eM row none = ok (accepted, after)) :
      ApplySettingRun bR bM eR eM row (.HopLimit .Default) after
  | hopSet {limit : U8} {accepted : Bool} {after : conn.Conn B E}
      (settingRun : conn.Conn.set_hop_limit bR bM eR eM row (some limit) = ok (accepted, after)) :
      ApplySettingRun bR bM eR eM row (.HopLimit (.Set limit)) after
  | ackDelay (ms : U64) :
      ApplySettingRun bR bM eR eM row (.AckDelayMs ms)
        { row with settings.ack_delay_ms := if ms > 200#u64 then 200#u64 else ms }

theorem conn.Conn.apply_setting_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting) (after : conn.Conn B E) :
    conn.Conn.apply_setting bR bM eR eM row setting = ok after ↔
      ApplySettingRun bR bM eR eM row setting after := by
  rw [conn.Conn.apply_setting_eq]
  constructor
  · intro run
    cases setting with
    | Nagle on =>
      exact .nagle (settingRun := run)
    | R2Ms ms =>
      exact .r2 (settingRun := run)
    | UserTimeoutMs ms =>
      exact .userTimeout (settingRun := run)
    | KeepAliveMs ms =>
      exact .keepAlive (settingRun := run)
    | KeepAliveIntvlMs ms =>
      exact .keepAliveIntvl (settingRun := run)
    | KeepAliveProbes n =>
      exact .keepAliveProbes (settingRun := run)
    | FinTimeoutMs ms =>
      exact .finTimeout (settingRun := run)
    | Reports on =>
      exact .reports (settingRun := run)
    | Tos tos =>
      exact .tos (settingRun := run)
    | Timestamps on =>
      exact .timestamps (settingRun := run)
    | Ecn on =>
      exact .ecn (settingRun := run)
    | Cubic on =>
      cases on <;> exact .cubic (settingRun := run)
    | ChallengeAckLimit limit =>
      exact .challengeLimit (settingRun := run)
    | ChallengeAckIntervalMs ms =>
      exact .challengeInterval (settingRun := run)
    | R1Ms ms =>
      obtain rfl := Library.ok_inj run
      exact .r1 (ms := ms)
    | HopLimit limit =>
      cases limit with
      | Default =>
        obtain ⟨accepted, next, settingRun, answer⟩ := Library.bind_pair_ok_inv run
        obtain rfl := Library.ok_inj answer
        exact .hopDefault (settingRun := settingRun)
      | Set value =>
        obtain ⟨accepted, next, settingRun, answer⟩ := Library.bind_pair_ok_inv run
        obtain rfl := Library.ok_inj answer
        exact .hopSet (settingRun := settingRun)
    | AckDelayMs ms =>
      by_cases capped : ms > 200#u64
      · simp only [capped, ↓reduceIte, Result.ok.injEq] at run
        rw [← run]
        simpa only [capped, ↓reduceIte] using
          (ApplySettingRun.ackDelay (bR := bR) (bM := bM) (eR := eR) (eM := eM) (row := row) ms)
      · simp only [capped, ↓reduceIte, Result.ok.injEq] at run
        rw [← run]
        simpa only [capped, ↓reduceIte] using
          (ApplySettingRun.ackDelay (bR := bR) (bM := bM) (eR := eR) (eM := eM) (row := row) ms)
  · intro run
    match run with
    | .nagle (settingRun := settingRun) => exact settingRun
    | .r2 (settingRun := settingRun) => exact settingRun
    | .userTimeout (settingRun := settingRun) => exact settingRun
    | .keepAlive (settingRun := settingRun) => exact settingRun
    | .keepAliveIntvl (settingRun := settingRun) => exact settingRun
    | .keepAliveProbes (settingRun := settingRun) => exact settingRun
    | .finTimeout (settingRun := settingRun) => exact settingRun
    | .reports (settingRun := settingRun) => exact settingRun
    | .tos (settingRun := settingRun) => exact settingRun
    | .timestamps (settingRun := settingRun) => exact settingRun
    | .ecn (settingRun := settingRun) => exact settingRun
    | .cubic (on := on) (settingRun := settingRun) => cases on <;> exact settingRun
    | .challengeLimit (settingRun := settingRun) => exact settingRun
    | .challengeInterval (settingRun := settingRun) => exact settingRun
    | .r1 .. => rfl
    | .hopDefault (settingRun := settingRun) => simp only [settingRun, bind_ok, uncurry_apply_pair]
    | .hopSet (settingRun := settingRun) => simp only [settingRun, bind_ok, uncurry_apply_pair]
    | .ackDelay (ms := ms) => by_cases capped : ms > 200#u64 <;> simp only [capped, ↓reduceIte]

end fictionet_layer_tcp

end
