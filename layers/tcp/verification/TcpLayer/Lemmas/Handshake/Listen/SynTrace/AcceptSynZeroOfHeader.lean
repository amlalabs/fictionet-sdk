import TcpSegment
import TcpLayer.Effect.Ring.Clear
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.RecvColdEmpty
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFinNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeConnOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeListenSynTrace

open TcpLayerScoreboard (ok_inj bind_ok_inv)

theorem start_sending_listen_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c s1 : conn.Conn B E)
    (hlis : c.state = .Listen)
    (hs1 : user.Conn.start_sending bR bM eR eM c = ok s1) :
    ((c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → (RttProofs.config s1.rtt_config).Valid) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → (RttProofs.tcp s1.rtt).Bounded) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → 1000 ≤ s1.rtt.rto.val) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → s1.rtt.rto.val ≤ 60000) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → 1000 ≤ s1.rtt_config.minimum.val) ∧
    s1.send.iss = seq.CYCLE ∧ s1.ends = c.ends ∧ s1.now = c.now ∧
    s1.agreed.receive_shift.val ≤ 14 ∧
    s1.recv_buffer.storage = c.recv_buffer.storage ∧ s1.recv_buffer.len = 0#usize ∧
    s1.keep_alive_from = c.now ∧ s1.retrans.una_since = c.now ∧
    s1.outstanding_since = c.now ∧ s1.last_heard = c.now ∧
    s1.timers.idle = seq.FAR ∧ s1.keep_alive_at = seq.FAR ∧ s1.user_timeout_at = seq.FAR ∧
    s1.keep_alive_owed = conn.KeepAlive.No ∧ s1.probes_unanswered = 0#u8 ∧
    s1.opened = c.opened ∧ s1.reopen = c.reopen ∧ s1.nagle = c.nagle ∧
    s1.idle = (if (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR then .Off else .On) ∧ s1.ack_delay_ms = c.ack_delay_ms ∧
    s1.keep_alive_ms = c.keep_alive_ms ∧ s1.user_timeout_ms = c.user_timeout_ms ∧
    s1.settings.r2_ms = c.settings.r2_ms ∧ s1.tos = c.tos ∧ s1.hop_limit = c.hop_limit ∧
    s1.challenge = c.challenge ∧ s1.settings.algorithm = c.settings.algorithm ∧
    s1.ecn.ece_owed = false ∧ s1.ecn.cwr_owed = false ∧ s1.ecn.timer_hold = false ∧
    s1.ecn.reduced_until = 0#u64 ∧ s1.karn.active = false ∧
    s1.recv_cold.urgent_signaled = false ∧
    s1.retrans.probe_since = seq.FAR ∧
    s1.retrans.negative_advice_owed = false ∧
    s1.probe_answered = conn.Answered.No ∧
    s1.has_rx_ack_window = false ∧
    s1.recv.unacknowledged = 0#u8 ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
      s1.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → s1.rtt.rto.val = 1000) ∧
    s1.rtt.short_syn_timeout = false ∧
    s1.send_cold.ts_bytes = 0#u32 ∧
    s1.send_cold.ts_bytes_at = 0#u64 ∧
    s1.send_cold.urgent_active = false ∧
    s1.retrans.retransmissions = 0#u8 ∧ s1.agreed.ecn = conn.Ecn.Off ∧
    s1.retrans.r2_syn_ms = c.retrans.r2_syn_ms) ∧ s1.settings = c.settings ∧
    s1.incarnation.tw_at_far = c.incarnation.tw_at_far ∧ s1.send_cold.active_ts_offer = .Current ∧
    s1.recv_cold.early_fin = seq.FAR ∧ s1.retrans.probe_seen = false ∧
    s1.retrans.first_handoff = c.retrans.first_handoff ∧
    s1.cc.cubic.epoch_active = false ∧ s1.retrans.probe_at = seq.FAR := by
  simp only [TcpEffect.start_sending_eq, TcpEffect.initializedSendRow] at hs1
  obtain ⟨start, urg, hseat, hstartv, -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
  have hstart_eq : start = seq.CYCLE :=
    UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
  rw [hseat, bind_ok] at hs1
  simp only [TcpEffect.runs_clear_eq, TcpEffect.ring_clear_eq, bind_ok, TcpEffect.capacity_lawful lw] at hs1
  obtain ⟨sh, hsh, hsh_le, -⟩ := shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
  rw [hsh, bind_ok] at hs1
  have hrtt_ex : ∃ rt, fictionet_core.rtt.Tcp.new c.next_rtt_config = ok rt ∧
      rt.short_syn_timeout = false := by
    unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; exact ⟨_, rfl, rfl⟩
  obtain ⟨rt, hrt, hrt_sst⟩ := hrtt_ex
  rw [hrt, bind_ok] at hs1
  obtain ⟨cg0, hcg0, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
    (by simp [conn.DEFAULT_MSS_V4_eq])
  rw [hcg0, bind_ok] at hs1
  simp only [lift, bind_ok] at hs1
  have settle (row : conn.Conn B E) :
      alive.Conn.settle_idle bR bM eR eM row =
        ok { row with incarnation.idle :=
          if (row.keep_alive_ms &&& row.user_timeout_ms) = seq.FAR then .Off else .On } := by
    rw [TcpLayerSettleIdle.settle_idle_eq]; rfl
  rw [settle, bind_ok] at hs1
  rw [TcpEffect.start_idle_arm] at hs1
  obtain ⟨_, _, _, _, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
  rw [harm, bind_ok] at hs1
  obtain ⟨hka, hut, hidle⟩ := hcl_far (Or.inr hlis)
  obtain ⟨m1, hm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm1] at hs1
  have hdef_facts : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
      (RttProofs.config c.next_rtt_config).Valid ∧
      (RttProofs.tcp rt).Bounded ∧
      1000 ≤ rt.rto.val ∧ rt.rto.val ≤ 60000 ∧
      1000 ≤ c.next_rtt_config.minimum.val ∧
      c.next_rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
      rt.rto.val = 1000 := by
    intro hnext
    have htc_eq : c.next_rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := by
      rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT; rfl
    have htc_cfg : RttProofs.config c.next_rtt_config = RttSpec.Tcp.Config.defaults.val := by
      rw [htc_eq]; rfl
    have htc_val : (RttProofs.config c.next_rtt_config).Valid := by
      rw [htc_cfg]; exact RttSpec.Tcp.Config.defaults.property
    have htc_min : 1000 ≤ c.next_rtt_config.minimum.val := by
      have : (RttProofs.config c.next_rtt_config).minimum = 1000 := by rw [htc_cfg]; rfl
      simpa [RttProofs.config] using this.ge
    obtain ⟨rt', hrt', hrt_eq⟩ := ok_of_spec (RttProofs.tcp_new_spec c.next_rtt_config htc_val)
    have hrt_same : rt' = rt := ok_inj (hrt'.symm.trans hrt)
    subst hrt_same
    have hrto_val : rt'.rto.val = 1000 := by
      have hr : (RttProofs.tcp rt').rto = (RttProofs.config c.next_rtt_config).initialRto := by rw [hrt_eq]; rfl
      have hinit : (RttProofs.config c.next_rtt_config).initialRto = 1000 := by rw [htc_cfg]; rfl
      exact hr.trans hinit
    have htc_repr : (RttProofs.config c.next_rtt_config).Representable := by
      rw [htc_cfg]; refine ⟨by decide, by decide, by decide, fun mx hmx => ?_⟩
      simp [RttSpec.Tcp.Config.defaults] at hmx; subst mx; decide
    have hrbnd : (RttProofs.tcp rt').Bounded := by
      rw [hrt_eq]; exact RttSpec.FiniteTcp.initial_bounded ⟨RttProofs.config c.next_rtt_config, htc_val⟩ htc_repr
    exact ⟨htc_val, hrbnd, by omega, by omega, htc_min, htc_eq, hrto_val⟩
  obtain rfl := ok_inj hs1
  refine ⟨⟨fun hnext => (hdef_facts hnext).1,
    fun hnext => (hdef_facts hnext).2.1,
    fun hnext => (hdef_facts hnext).2.2.1,
    fun hnext => (hdef_facts hnext).2.2.2.1,
    fun hnext => (hdef_facts hnext).2.2.2.2.1,
    hstart_eq, rfl, rfl, hsh_le, rfl, rfl,
    rfl, rfl, rfl, rfl, hidle, hka, hut, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, (by simp [conn.EcnState.OFF_eq]), (by simp [conn.EcnState.OFF_eq]),
    (by simp [conn.EcnState.OFF_eq]), (by simp [conn.EcnState.OFF_eq]), rfl,
    (by simp [conn.RecvCold.EMPTY_eq]), rfl, rfl, rfl, rfl, rfl,
    fun hnext => (hdef_facts hnext).2.2.2.2.2.1,
    fun hnext => (hdef_facts hnext).2.2.2.2.2.2,
    hrt_sst,
    (by simp [conn.SendCold.EMPTY_eq]), (by simp [conn.SendCold.EMPTY_eq]), (by simp [conn.SendCold.EMPTY_eq]), rfl, rfl, rfl⟩, rfl, rfl, by simp [conn.SendCold.EMPTY_eq],
    by simp [conn.RecvCold.EMPTY_eq], rfl, rfl, by
      change congestion.Cubic.INITIAL.epoch_active = false
      rw [congestion.Cubic.INITIAL_eq], rfl⟩

/-- `accept_syn` does not modify `next_rtt_config`. -/
theorem accept_syn_next_rtt_config {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c c' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends}
    {now : U64}
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.next_rtt_config = c.next_rtt_config := by
  simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRow, TcpEffect.synReceivedRow] at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  have hinit : initial.next_rtt_config = c.next_rtt_config := by
    cases (TcpEffect.start_sending_effect bR bM eR eM _ initial).mp initialRun with
    | @started seated _ _ _ _ _ _ _ _ settled idled _ hseat _ _ _ _ _ _ _ _ hsettle hidle hrcm =>
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ _ hrcm
      rw [TcpEffect.start_idle_arm] at hidle
      obtain ⟨_, _, _, _, harm, -⟩ := arm_idle_spec bR bM eR eM (TcpEffect.startedRow settled)
      rw [harm] at hidle
      obtain rfl := ok_inj hidle
      rw [TcpLayerSettleIdle.settle_idle_eq] at hsettle
      obtain rfl := ok_inj hsettle
      obtain ⟨_, _, hseat', -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
      rw [hseat'] at hseat
      obtain rfl := ok_inj hseat
      rfl
  iterate 5 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  have hagree : agreed.next_rtt_config = initial.next_rtt_config := by
    unfold arrive.Conn.agree at agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨⟨_, _, _⟩, -, agreeRun⟩ := bind_ok_inv agreeRun
    simp only [uncurry_apply_pair] at agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨⟨_, _, _, _⟩, -, agreeRun⟩ := bind_ok_inv agreeRun
    simp only [uncurry_apply_pair] at agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨⟨_, _⟩, -, agreeRun⟩ := bind_ok_inv agreeRun
    simp only [uncurry_apply_pair] at agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨_, -, agreeRun⟩ := bind_ok_inv agreeRun
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ _ agreeRun
    rfl
  iterate 5 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨armed, armRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ armed armRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offerRun
  exact hagree.trans hinit

/-- The native accepted row has zero send MSS when its incoming MSS cannot
cover the header and the listener's negotiated Timestamp options. -/
theorem accept_syn_zero_of_header {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (small : mss.val + 20 ≤ synHdrSize (c.settings.offer_timestamps && seg.stamps.isSome))
    (run : user.Conn.accept_syn bR bM eR eM c (some mss) ws sack seg ends now = ok c') :
    c'.agreed.send_mss = 0#u64 := by
  simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRow, TcpEffect.synReceivedRow] at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  obtain ⟨_, settings, _, current, _, _, _⟩ := start_sending_listen_readback bR bM eR eM lw _ initial (by exact listen) initialRun
  have offer : TcpLayerUser.connSynTimestampOffer initial = c.settings.offer_timestamps := by
    unfold TcpLayerUser.connSynTimestampOffer
    rw [current]
    exact congrArg conn.Settings.offer_timestamps settings
  iterate 5 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  have readMss := (TcpLayerTier1.agree_parts bR bM eR eM _ _ _ _ _ _ agreed agreeRun).1
  have exactMss := TcpLayerTier1.send_mss_for_val bR bM eR eM _ _ _ _ readMss
  change agreed.agreed.send_mss.val = min (min mss.val _) initial.send_cold.path_mss.val -
    (if TcpLayerUser.connSynTimestampOffer initial && seg.stamps.isSome then 12 else 0) at exactMss
  rw [offer] at exactMss
  have noMss : agreed.agreed.send_mss = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [exactMss]
    have cap (limit path : Nat) : min (min mss.val limit) path ≤ mss.val :=
      (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
    have capped := cap (TcpLayerTier1.ownMss initial.ends.network) initial.send_cold.path_mss.val
    cases stamp : c.settings.offer_timestamps && seg.stamps.isSome <;>
      simp only [stamp, synHdrSize, fixedHeaderLen, Bool.false_eq_true, ↓reduceIte] at small ⊢
    all_goals exact Nat.sub_eq_zero_of_le (by clear * - capped small; omega)
  iterate 4 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  rename_i finalAgreement finalAgreementRun
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨armed, armRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ armed armRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offerRun
  change finalAgreement.send_mss = 0#u64
  split at finalAgreementRun <;> obtain rfl := ok_inj finalAgreementRun <;> exact noMss

/-- A rejected MSS on an ordinary passive SYN returns the provisional
connection to the listener and uses the segment's native reset reply. -/
theorem listen_zero_mss_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row accepted : conn.Conn B E) (key : Array U8 32#usize)
    (mss : Option U16) (ws : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (offset : U32) (reply : arrive.Reply)
    (rst : (seg.flags &&& arrive.RST) = 0#u8)
    (ack : (seg.flags &&& arrive.ACK) = 0#u8)
    (syn : (seg.flags &&& arrive.SYN) != 0#u8)
    (fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (timestampOffset : ts_offset key ends = ok offset)
    (acceptedRun : user.Conn.accept_syn bR bM eR eM row mss ws sack seg ends now = ok accepted)
    (state : accepted.incarnation.state = .SynReceived)
    (passive : accepted.incarnation.opened = .Passive)
    (ordinary : accepted.reopen.from_tw = false)
    (zero : accepted.agreed.send_mss = 0#u64)
    (emptySend : accepted.send_buffer.len = 0#usize)
    (replyRun : arrive.reset_for seg = ok reply) :
    ∃ final : conn.Conn B E,
      listen bR bM eR eM row key mss ws sack seg ends now = ok (reply, final) ∧
      final.incarnation.state = .Listen ∧ final.settings = accepted.settings ∧
      final.now = accepted.now ∧ final.generation = accepted.generation ∧
      final.bound = accepted.bound ∧ final.reports = accepted.reports ∧
      final.incarnation.ends = accepted.incarnation.ends ∧ final.changed = true ∧
      final.incarnation.timers.wake = seq.FAR ∧ ColdMaskSound final ∧
      final.reopen.from_tw = false ∧ final.reopen.saved = none ∧
      ∃ restored : conn.Conn B E, ∃ mask : U8,
        arrive.Conn.listen_again bR bM eR eM
          { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored ∧
        final = { restored with incarnation.cold_mask := mask, changed := true } ∧
        (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  let stamped : conn.Conn B E :=
    { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
  have stampedState : stamped.incarnation.state = .SynReceived := state
  have stampedPassive : stamped.incarnation.opened = .Passive := passive
  have stampedOrdinary : stamped.reopen.from_tw = false := ordinary
  obtain ⟨rs, listener, _, returned, shape, clearDeferred, wake, ordinaryAfter, noSaved⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM stamped
  obtain ⟨mask, refreshed, sameDeferred⟩ :=
    TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM listener
  let final : conn.Conn B E := { listener with incarnation.cold_mask := mask, changed := true }
  have runReset : arrive.Conn.reset bR bM eR eM stamped = ok final := by
    have noFin : accepted.incarnation.send.fin = .None :=
      TcpLayerTopHandshakeConnOps.accept_syn_send_fin_none acceptedRun
    have back : arrive.Conn.returns_to_listen bR bM eR eM stamped = ok true := by
      rw [TcpLayerReturnsToListen.returns_to_listen_eq,
        (TcpLayerReturnsToListen.returnsToListen_iff stamped).mpr ⟨stampedPassive, noFin⟩]
    have stampedEmpty : stamped.send_buffer.len = 0#usize := emptySend
    have noQueue : ¬ (UScalar.cast .U64 stamped.send_buffer.len > 0#u64) := by
      have hv : (UScalar.cast .U64 stamped.send_buffer.len).val = 0 := by
        rw [UScalar.cast_val_eq, stampedEmpty]; simp
      intro hgt
      scalar_tac
    have backToListen : arrive.Conn.passive_back_to_listen bR bM eR eM stamped = ok listener := by
      have kept : TcpLayerPassiveBackToListen.abandon listener
          (UScalar.cast .U64 stamped.send_buffer.len) = listener := by
        unfold TcpLayerPassiveBackToListen.abandon
        exact ite_eq_right_iff.mpr (fun queued => absurd queued noQueue)
      have run := (TcpLayerPassiveBackToListen.passive_back_to_listen_effect bR bM eR eM stamped
        (TcpLayerPassiveBackToListen.abandon listener
          (UScalar.cast .U64 stamped.send_buffer.len))).mpr (.mk returned)
      simpa only [kept] using run
    refine (TcpLayerReset.reset_effect bR bM eR eM stamped final).mpr
      (.listen (l := listener) (r := { listener with incarnation.cold_mask := mask }) stampedState (TcpLayerTier1.reopen_has_saved_eq _) ?_ back backToListen refreshed)
    simp [stampedOrdinary]
  have native : listen bR bM eR eM row key mss ws sack seg ends now = ok (reply, final) := by
    rw [(listen_spec bR bM eR eM row key mss ws sack seg ends now).2.2.1 _ timestampOffset rst ack syn fin,
      acceptedRun, bind_ok]
    simp only [zero, ↓reduceIte]
    change (do let updated ← arrive.Conn.reset bR bM eR eM stamped
               let response ← arrive.reset_for seg
               ok (response, updated)) = ok (reply, final)
    rw [runReset, bind_ok, replyRun, bind_ok]
  have sound := refresh_cold_mask_sound bR bM eR eM listener mask refreshed
  have noDeferred : (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    simpa only [UScalar.val_and, clearDeferred] using congrArg UScalar.val sameDeferred
  refine ⟨final, native, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, wake, sound, ?_, ?_,
    listener, mask, returned, rfl, noDeferred⟩ <;> dsimp only [final]
  all_goals rw [shape]
  all_goals first | exact ordinaryAfter | exact noSaved

#print axioms accept_syn_zero_of_header
#print axioms listen_zero_mss_readback

end TcpLayerTopHandshakeListenSynTrace
