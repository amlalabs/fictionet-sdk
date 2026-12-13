import TcpLayer.Effect.Arrive.SendMssFor
import TcpSegment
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynZeroOfHeader
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ReceiveMss
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.User.AcceptSyn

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeListenSynTrace

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## `agree_full_spec` and `accept_syn_full_spec` -/

private def optPeerMss (net : fictionet_proto_tcp.segment.Network) (mss : Option U16) : Nat :=
  match mss with
  | none => match net with | .V4 _ _ => 536 | .V6 _ _ => 1220
  | some m => max m.val 48

private def netMaxMss (net : fictionet_proto_tcp.segment.Network) : Nat :=
  match net with | .V4 _ _ => 1460 | .V6 _ _ => 1220

private def stampsOptLen (st : conn.Stamps) : Nat :=
  match st with | .On => 12 | .Off => 0

private theorem agree_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (receive_shift : U8)
    (hiss : c.send.iss = seq.CYCLE)
    (hsh : receive_shift.val ≤ 14)
    (hkarn : c.karn.active = false)
    (hurg : c.recv_cold.urgent_signaled = false)
    (hrm : c.agreed.receive_mss = TcpEffect.deviceMss c.ends.network deviceMtu)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack_perm receive_shift = ok c') :
    c'.rtt_config = c.rtt_config ∧ c'.rtt = c.rtt ∧
    c'.send = c.send ∧ c'.recv = c.recv ∧ c'.last_ack_sent = c.last_ack_sent ∧
    c'.keep_alive_from = c.keep_alive_from ∧ c'.retrans = c.retrans ∧
    c'.outstanding_since = c.outstanding_since ∧ c'.last_heard = c.last_heard ∧
    c'.timers = c.timers ∧ c'.keep_alive_at = c.keep_alive_at ∧
    c'.user_timeout_at = c.user_timeout_at ∧ c'.keep_alive_owed = c.keep_alive_owed ∧
    c'.probes_unanswered = c.probes_unanswered ∧
    c'.opened = c.opened ∧ c'.reopen = c.reopen ∧ c'.nagle = c.nagle ∧
    c'.idle = c.idle ∧ c'.ack_delay_ms = c.ack_delay_ms ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
    c'.cc = c.cc ∧ c'.ecn = c.ecn ∧ c'.karn.active = false ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.agreed.receive_shift.val ≤ 14 ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.agreed.send_mss.val ≤
      min (optPeerMss c.ends.network mss) (netMaxMss c.ends.network) - stampsOptLen c'.agreed.stamps ∧
    (c'.agreed.stamps = .On →
      ∃ v e, stamps = some (v, e) ∧ c'.ts_recent = v ∧ c'.recv_cold.ts_recent_at = c.now) ∧
    c'.send_cold = c.send_cold ∧
    c'.probe_answered = c.probe_answered ∧
    c'.has_rx_ack_window = c.has_rx_ack_window ∧
    (c'.agreed.scaling = conn.Scaling.On ↔ ws.isSome = true) ∧
    c'.agreed.receive_mss.val = netMaxMss c.ends.network ∧
    c'.agreed.ecn = c.agreed.ecn ∧
    c'.agreed.receive_shift =
      conn.Scaling.casesOn (motive := fun _ => U8) c'.agreed.scaling 0#u8 receive_shift ∧
    c'.settings = c.settings ∧ c'.recv_buffer = c.recv_buffer ∧
    c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    c'.recv_cold.early_fin = c.recv_cold.early_fin ∧
    c'.agreed.sack =
      (match (generalizing := false) sack_perm with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off) := by
  unfold arrive.Conn.agree at h
  obtain ⟨ours, receiveMss, h⟩ := bind_ok_inv h
  rw [TcpEffect.receive_mss_eq] at receiveMss
  obtain rfl := Result.ok_injective receiveMss
  have oursVal : c.incarnation.agreed.receive_mss.val = netMaxMss c.ends.network := by
    change c.agreed.receive_mss.val = netMaxMss c.ends.network
    rw [hrm, TcpEffect.deviceMss_zero]
    cases c.ends.network <;> simp [netMaxMss, conn.MSS_V4_val, conn.MSS_V6_val]
  obtain ⟨⟨ss, rs, sc⟩, hws, h⟩ := bind_ok_inv h
  have hrs_le : rs.val ≤ 14 ∧ (sc = conn.Scaling.On ↔ ws.isSome = true) ∧
      rs = conn.Scaling.casesOn (motive := fun _ => U8) sc 0#u8 receive_shift := by
    cases ws with
    | none =>
      obtain ⟨firstEq, restEq⟩ := Prod.mk.inj (ok_inj hws)
      obtain ⟨shiftEq, scalingEq⟩ := Prod.mk.inj restEq
      cases firstEq
      cases shiftEq
      cases scalingEq
      exact ⟨by decide, by simp, rfl⟩
    | some sh =>
      obtain ⟨i2', _, hws2⟩ := bind_ok_inv hws
      obtain ⟨firstEq, restEq⟩ := Prod.mk.inj (ok_inj hws2)
      obtain ⟨shiftEq, scalingEq⟩ := Prod.mk.inj restEq
      cases firstEq
      cases shiftEq
      cases scalingEq
      exact ⟨hsh, by simp, rfl⟩
  simp only [uncurry_apply_pair] at h
  have offer : conn.Conn.syn_timestamp_offer bR bM eR eM
      { c with incarnation.agreed := { c.incarnation.agreed with
          receive_mss := c.incarnation.agreed.receive_mss
          send_shift := ss
          receive_shift := rs
          scaling := sc } } = ok (TcpLayerUser.connSynTimestampOffer c) :=
    TcpLayerUser.syn_timestamp_offer_readback bR bM eR eM _
  rw [offer, bind_ok] at h
  obtain ⟨⟨tsRecent, stampsOn, receive, stampsRead⟩, stampsResult, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have stampsFacts : receive.urgent_signaled = false ∧
      (if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0) =
        stampsOptLen stampsOn ∧
      (stampsOn = .On → ∃ v e, stamps = some (v, e) ∧ tsRecent = v ∧ receive.ts_recent_at = c.now) ∧
      core.option.Option.is_some stampsRead = stamps.isSome ∧
      receive.early_fin = c.recv_cold.early_fin := by
    by_cases offered : TcpLayerUser.connSynTimestampOffer c = true
    · rw [offered] at stampsResult
      simp only [↓reduceIte] at stampsResult
      cases stamp : stamps with
      | none =>
        rw [stamp] at stampsResult
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stampsResult)
        refine ⟨hurg, by simp [offered, stampsOptLen], ?_, rfl, rfl⟩
        intro on
        cases on
      | some pair =>
        rw [stamp] at stampsResult
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stampsResult)
        exact ⟨hurg, by simp [offered, stampsOptLen], (fun _ => ⟨pair.1, pair.2, rfl, rfl, rfl⟩), rfl, rfl⟩
    · have disabled := Bool.eq_false_of_not_eq_true offered
      rw [disabled] at stampsResult
      simp only [Bool.false_eq_true, ↓reduceIte] at stampsResult
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stampsResult)
      refine ⟨hurg, by simp [disabled, stampsOptLen], ?_, rfl, rfl⟩
      intro on
      cases on
  obtain ⟨sackOn, sackRead, h⟩ := bind_ok_inv h
  obtain ⟨sackMode, sackSet, h⟩ := bind_ok_inv h
  have sackFact : sackMode =
      (match (generalizing := false) sack_perm with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off) := by
    cases sack_perm
    · have e1 := ok_inj sackRead
      subst e1
      exact (ok_inj sackSet).symm
    · have e1 := ok_inj sackRead
      subst e1
      exact (ok_inj sackSet).symm
  obtain ⟨sendMss, readMss, h⟩ := bind_ok_inv h
  rw [stampsFacts.2.2.2.1] at readMss
  have mssRead : arrive.Conn.send_mss_for bR bM eR eM c mss stamps.isSome = ok sendMss := by
    rw [TcpEffect.send_mss_for_eq] at readMss ⊢
    exact readMss
  have mssVal := TcpLayerTier1.send_mss_for_val bR bM eR eM c mss stamps.isSome sendMss mssRead
  have rawMss : sendMss.val ≤
      min (optPeerMss c.ends.network mss) (netMaxMss c.ends.network) - stampsOptLen stampsOn := by
    rw [mssVal, stampsFacts.2.1]
    apply Nat.sub_le_sub_right
    have peer : TcpLayerTier1.peerSendMss c.ends.network mss = optPeerMss c.ends.network mss := by
      cases c.ends.network <;> cases mss <;>
        simp [TcpLayerTier1.peerSendMss, optPeerMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]
    rw [← peer, ← oursVal]
    exact Nat.min_le_left _ _
  have mssBound : sendMss.val ≤ 1460 := by
    have networkBound : netMaxMss c.ends.network ≤ 1460 := by
      cases c.ends.network <;> simp [netMaxMss]
    exact rawMss.trans ((Nat.sub_le ..).trans ((Nat.min_le_right ..).trans networkBound))
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨repair, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, hcg_mss, _, _, hcg_rec, _, _, _⟩ :=
    congestion_opened_spec sendMss c.send.iss repair (by omega)
  rw [hcg, bind_ok] at h
  obtain ⟨cg1, hcg1, h⟩ := bind_ok_inv h
  have hcg1_eq : cg1.mss = cg.mss ∧ cg1.recover = cg.recover := by
    split at hcg1 <;> (obtain rfl := ok_inj hcg1; exact ⟨rfl, rfl⟩)
  obtain ⟨_, hm2, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm2] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hkarn, stampsFacts.1, hrs_le.1, ?_,
    rawMss, stampsFacts.2.2.1, rfl, rfl, rfl, hrs_le.2.1, oursVal, rfl, hrs_le.2.2,
    rfl, rfl, rfl, stampsFacts.2.2.2.2, sackFact⟩
  refine ⟨by rw [hcg1_eq.1, hcg_mss]; omega, by rw [hcg1_eq.2, hcg_rec, hiss],
    by rw [hcg1_eq.2, hcg_rec, hiss]; simp [seq.CYCLE_eq, seq.LIMIT_eq]⟩

theorem accept_syn_with_estimator_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (hlis : c.state = .Listen)
    (h : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    (ColdMaskSound c' ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → (RttProofs.config c'.rtt_config).Valid) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → (RttProofs.tcp c'.rtt).Bounded) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → 1000 ≤ c'.rtt.rto.val) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → c'.rtt.rto.val ≤ 60000) ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.send.max_window.val ≤ 1073725440 ∧
    c'.send.window.val ≤ 1073741824 ∧
    c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
    c'.recv.edge.val < seq.LIMIT.val - 1 ∧
    c'.keep_alive_from = now ∧
    c'.retrans.una_since = now ∧
    c'.outstanding_since = now ∧
    c'.last_heard = now ∧
    c'.timers.idle = seq.FAR ∧
    c'.keep_alive_at = seq.FAR ∧
    c'.user_timeout_at = seq.FAR ∧
    c'.keep_alive_owed = conn.KeepAlive.No ∧
    c'.probes_unanswered = 0#u8 ∧
    c'.opened = c.opened ∧
    c'.reopen = c.reopen ∧
    c'.nagle = c.nagle ∧
    c'.idle = (if (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR then .Off else .On) ∧
    c'.ack_delay_ms = c.ack_delay_ms ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧
    c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.settings.r2_ms = c.settings.r2_ms ∧
    c'.tos = c.tos ∧
    c'.hop_limit = c.hop_limit ∧
    c'.challenge = conn.ChallengeLimit.DEFAULT ∧
    c'.settings.algorithm = c.settings.algorithm ∧
    c'.ecn.ece_owed = false ∧
    c'.ecn.cwr_owed = false ∧
    c'.ecn.timer_hold = false ∧
    c'.ecn.reduced_until = 0#u64 ∧
    c'.karn.active = false ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.last_ack_sent = c'.recv.next ∧
    c'.agreed.send_mss.val ≤
      min (match mss with | none => (match ends.network with | .V4 _ _ => 536 | .V6 _ _ => 1220) | some m => max m.val 48)
          (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match c'.agreed.stamps with | .On => 12 | .Off => 0) ∧
    (c'.agreed.stamps = .On →
      ∃ v e, seg.stamps = some (v, e) ∧ c'.ts_recent = v ∧ c'.recv_cold.ts_recent_at = now) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → 1000 ≤ c'.rtt_config.minimum.val) ∧
    c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
    c'.recv.edge.val - c'.recv.next.val ≤ (lw.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
    c'.retrans.probe_since = seq.FAR ∧
    c'.retrans.negative_advice_owed = false ∧
    c'.probe_answered = conn.Answered.No ∧
    c'.has_rx_ack_window = false ∧
    c'.recv.unacknowledged = 0#u8 ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
      c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → c'.rtt.rto.val = 1000) ∧
    c'.rtt.short_syn_timeout = false ∧
    c'.send_cold.ts_bytes = 0#u32 ∧
    c'.send_cold.ts_bytes_at = 0#u64 ∧
    c'.send_cold.urgent_active = false ∧
    c'.recv.urgent = c'.recv.next ∧
    (c'.agreed.scaling = conn.Scaling.On ↔ ws.isSome = true) ∧
    c'.retrans.retransmissions = 0#u8 ∧
    c'.agreed.receive_mss.val + 20 ≤ 1480 ∧
    (c'.agreed.ecn = conn.Ecn.On →
      arrive.has seg.flags arrive.ECE = ok true ∧ arrive.has seg.flags arrive.CWR = ok true) ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
    c'.agreed.receive_shift.val =
      (match c'.agreed.scaling with
       | .On => tcpShiftFor (lw.view c'.recv_buffer.storage).length
       | .Off => 0) ∧
    c'.agreed.sack =
      (match (generalizing := false) sack_perm with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off)) ∧ c'.rtt.estimate = none ∧
    c'.settings = c.settings ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    c'.recv_cold.early_fin = seq.FAR ∧
    (c'.agreed.scaling = .Off → c'.agreed.send_shift.val = 0) ∧
    -- RFC 5681 section 3.1: the window the accepted row opens with is the initial window of
    -- its SMSS, which is the send MSS, with no recovery
    (c'.congestion.mss = c'.agreed.send_mss ∧ c'.congestion.recovery = .None ∧
      c'.congestion.cwnd.val = TcpProtoSpec.initialWindow c'.congestion.mss.val ∧
      c'.congestion.ssthresh.val = 65535 * 2 ^ 14) ∧
    c'.cc.cubic.epoch_active = false := by
  simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRowMtu, TcpEffect.synReceivedRow] at h
  obtain ⟨pc, hpc, -⟩ := pseudo_const_spec ends.network
  rw [hpc, bind_ok] at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨ml, hml, -⟩ := max_segment_len_spec ends.network
  rw [hml, bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  let prepared : conn.Conn B E :=
    { c with owes := true, now := now, incarnation.ends := ends, incarnation.tx_base_sum := i4, incarnation.tx_max_len := ml }
  have initialEmpty : s1.rtt.estimate = none := by
    obtain ⟨actual, ⟨run, _⟩, empty⟩ := start_sending_full_spec bR bM eR eM lw
      prepared
    rw [hs1] at run
    have same := ok_inj run
    subst actual
    exact empty
  obtain ⟨hs1_facts, s1_settings, s1_far, _, initialMarker, _, _, initialEpoch, _⟩ :=
    start_sending_listen_readback bR bM eR eM lw prepared s1 hlis hs1
  obtain ⟨s1_rv, s1_rb, s1_rlo, s1_rhi, s1_rmin, s1_iss, s1_ends, s1_now, _,
      s1_rbs, s1_rbl, s1_kaf, s1_unas, s1_outs, s1_lh, s1_idl, s1_kaa, s1_uta, s1_kao, s1_prb,
      s1_op, s1_ro, s1_nag, s1_id, s1_ad, s1_kam, s1_utm, s1_r2m, s1_tos, s1_hl, s1_ch, s1_alg,
      s1_ece, s1_cwr, s1_th, s1_red, s1_karn, s1_urg, s1_ps, s1_nega, s1_pa, s1_hraw, s1_unack,
      s1_rcfg, s1_rto, s1_sst, s1_tsb, s1_tsba, s1_urga, s1_r1m, s1_ecn_off, s1_r2syn⟩ := hs1_facts
  obtain ⟨capacity, capacityRead, h⟩ := bind_ok_inv h
  have capacityEq : capacity = Slice.len (lw.view s1.recv_buffer.storage) := by
    rw [TcpEffect.capacity_lawful lw] at capacityRead
    exact (ok_inj capacityRead).symm
  obtain ⟨shift, shiftOk, shiftBound, shiftValue⟩ := shift_for_spec capacity
  rw [shiftOk, bind_ok] at h
  have hsq := fromU64U32_val seg.seq
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  rw [hi7, bind_ok] at h
  obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (UScalar.add_spec (x := i7) (y := 1#u64) (by scalar_tac))
  rw [hi8, bind_ok] at h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  -- Unpack `agree` on `s1_pre` via `agree_full_spec`
  let s1_pre : conn.Conn B E :=
    { s1 with
      incarnation.last_ack_sent := i8,
      incarnation.agreed := { s1.agreed with receive_mss := TcpEffect.deviceMss ends.network deviceMtu },
      incarnation.retrans := { s1.retrans with first_handoff := .None },
      incarnation.challenge := conn.ChallengeLimit.DEFAULT,
      incarnation.recv := { s1.recv with next := i8, edge := i8, irs := i7, urgent := i8 },
      incarnation.recv_cold := { s1.recv_cold with consumed := i8 } }
  have hs2_facts := agree_full_spec bR bM eR eM s1_pre s2 mss ws seg.stamps sack_perm shift
    s1_iss shiftBound s1_karn s1_urg (by show TcpEffect.deviceMss ends.network deviceMtu = _; rw [s1_ends]) hs2
  have hends1 : s1_pre.ends = ends := s1_ends
  have hnow1 : s1_pre.now = now := s1_now
  rw [hends1, hnow1] at hs2_facts
  obtain ⟨s2_rcfg, s2_rtt, s2_snd, s2_rcv, s2_las, s2_kaf, s2_ret, s2_outs, s2_lh,
      s2_tm, s2_kaa, s2_uta, s2_kao, s2_prb, s2_op, s2_ro, s2_nag, s2_id, s2_ad, s2_kam, s2_utm,
      s2_tos, s2_hl, s2_ch, s2_cc, s2_ecn, s2_karn, s2_urg, s2_rs, s2_cgwf, s2_smss, s2_stamps,
      s2_sc, s2_pa, s2_hraw, s2_scaling, s2_receive_mss, s2_agreed_ecn, s2_receive_shift, s2_settings, s2_buffer, s2_far, agreedMarker,
      s2_sack⟩ := hs2_facts
  -- Unpack ECN + `refresh_cold_mask` + `offer_window`!
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1⟩ : ∃ b1 : Bool, arrive.has seg.flags arrive.ECE = ok b1 :=
    ⟨_, TcpLayerHas.has_eq _ _⟩
  obtain ⟨b2, hb2⟩ : ∃ b2 : Bool, arrive.has seg.flags arrive.CWR = ok b2 :=
    ⟨_, TcpLayerHas.has_eq _ _⟩
  rw [hb1, bind_ok, hb2, bind_ok] at h
  let a : conn.Agreed := if (b && b1) && b2 then { s2.agreed with ecn := .On } else s2.agreed
  have ha_step : (if (b && b1) && b2 then ok { s2.agreed with ecn := .On } else ok s2.agreed) = ok a := by
    dsimp only [a]; split <;> rfl
  rw [ha_step, bind_ok] at h
  have ha_mss : a.send_mss = s2.agreed.send_mss := by dsimp only [a]; split <;> rfl
  have ha_rs : a.receive_shift = s2.agreed.receive_shift := by dsimp only [a]; split <;> rfl
  have shiftBoundA : a.receive_shift.val ≤ 14 := by rw [ha_rs]; exact s2_rs
  have ha_st : a.stamps = s2.agreed.stamps := by dsimp only [a]; split <;> rfl
  have ha_sc : a.scaling = s2.agreed.scaling := by dsimp only [a]; split <;> rfl
  have ha_sk : a.sack = s2.agreed.sack := by dsimp only [a]; split <;> rfl
  have receiveMss : a.receive_mss = s2.agreed.receive_mss := by
    dsimp only [a]
    split <;> rfl
  have negotiated (enabled : a.ecn = conn.Ecn.On) : b1 = true ∧ b2 = true := by
    dsimp only [a] at enabled
    split at enabled
    · rename_i flags
      simp only [Bool.and_eq_true] at flags
      exact ⟨flags.1.2, flags.2⟩
    · have ecnOff : s2.agreed.ecn = conn.Ecn.Off := s2_agreed_ecn.trans s1_ecn_off
      rw [ecnOff] at enabled
      cases enabled
  let i9 := core.convert.num.FromU64U16.from seg.window
  have hi9 : i9.val = seg.window.val := fromU64U16_val seg.window
  let accepted : conn.Conn B E :=
    { s2 with
      incarnation.agreed := a, incarnation.state := .SynReceived,
      incarnation.send := { s2.send with window := i9, wl1 := s2.recv.irs, max_window := i9 } }
  obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM accepted
  have hcms_m := refresh_cold_mask_sound bR bM eR eM accepted m hm
  rw [hm, bind_ok] at h
  have hbuf0 : s2.recv_buffer.len.val ≤ (lw.view s2.recv_buffer.storage).length := by
    rw [s2_buffer]
    change s1.recv_buffer.len.val ≤ _
    rw [s1_rbl]
    exact Nat.zero_le _
  have nextBound : i8.val ≤ 8589934592 := by
    have one : (1#u64 : U64).val = 1 := rfl
    have seqBound : seg.seq.val < 2 ^ 32 := seg.seq.hBounds
    clear * - hi8v hi7v hsq hcyc seqBound one
    omega
  have hnxt0 : s2.recv.next.val + 65535 ≤ U64.max := by
    rw [s2_rcv]
    change i8.val + 65535 ≤ U64.max
    rw [U64.max_eq]
    omega
  let s3 : conn.Conn B E := { accepted with incarnation.cold_mask := m }
  obtain ⟨edge', hoff, _, hedge, room⟩ := offer_syn_window_bounds bR bM eR eM lw s3 hbuf0 hnxt0
  have hed_room : edge'.val - i8.val ≤ (lw.view s1.recv_buffer.storage).length := by
    change edge'.val - s2.recv.next.val ≤
      (lw.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val at room
    rw [s2_rcv, s2_buffer] at room
    exact room.trans (Nat.sub_le _ _)
  have edgeBound : edge'.val ≤ i8.val + 65535 := by
    change edge'.val ≤ s2.recv.next.val + 65535 at hedge
    rw [s2_rcv] at hedge
    exact hedge
  have hedge_diff_raw : edge'.val - i8.val ≤ 65535 := by
    clear * - edgeBound
    omega
  have hedge_diff_sh : edge'.val - i8.val ≤ 65535 * 2 ^ a.receive_shift.val := by
    have positive : 1 ≤ 2 ^ a.receive_shift.val := Nat.pow_pos (by decide)
    have bound := Nat.mul_le_mul_left 65535 positive
    rw [Nat.mul_one] at bound
    exact hedge_diff_raw.trans bound
  have hedge_diff : edge'.val - i8.val ≤ 1073741824 := by
    omega
  have hedge_lim : edge'.val < seq.LIMIT.val - 1 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    clear * - edgeBound nextBound hlim
    omega
  rw [hoff, bind_ok] at h
  obtain rfl := ok_inj h
  have hwnd_le : seg.window.val < 65536 := seg.window.hBounds
  refine ⟨⟨hcms_m,
    by rw [s2_rcfg]; exact s1_rv,
    by rw [s2_rtt]; exact s1_rb,
    by rw [s2_rtt]; exact s1_rlo,
    by rw [s2_rtt]; exact s1_rhi,
    s2_cgwf,
    by show i9.val ≤ 1073725440; omega,
    by show i9.val ≤ 1073741824; omega,
    by show edge'.val - s2.recv.next.val ≤ 1073741824; rw [s2_rcv]; exact hedge_diff,
    hedge_lim,
    by rw [s2_kaf]; exact s1_kaf,
    by rw [s2_ret]; exact s1_unas,
    by rw [s2_outs]; exact s1_outs,
    by rw [s2_lh]; exact s1_lh,
    by rw [s2_tm]; exact s1_idl,
    by rw [s2_kaa]; exact s1_kaa,
    by rw [s2_uta]; exact s1_uta,
    by rw [s2_kao]; exact s1_kao,
    by rw [s2_prb]; exact s1_prb,
    by rw [s2_op]; exact s1_op,
    by rw [s2_ro]; exact s1_ro,
    by rw [s2_nag]; exact s1_nag,
    by rw [s2_id]; exact s1_id,
    by rw [s2_ad]; exact s1_ad,
    by rw [s2_kam]; exact s1_kam,
    by rw [s2_utm]; exact s1_utm,
    by rw [s2_settings]; exact s1_r2m,
    by rw [s2_tos]; exact s1_tos,
    by rw [s2_hl]; exact s1_hl,
    s2_ch,
    by rw [s2_settings]; exact s1_alg,
    by rw [s2_ecn]; exact s1_ece,
    by rw [s2_ecn]; exact s1_cwr,
    by rw [s2_ecn]; exact s1_th,
    by rw [s2_ecn]; exact s1_red,
    s2_karn,
    s2_urg,
    by show s2.last_ack_sent = s2.recv.next; rw [s2_las, s2_rcv],
    by
      show a.send_mss.val ≤ _
      rw [ha_mss, ha_st]
      clear *- s2_smss
      cases mss <;> cases hn : ends.network <;> cases hs : s2.agreed.stamps <;>
        simpa [hn, hs, optPeerMss, netMaxMss, stampsOptLen] using s2_smss,
    fun hon => s2_stamps (by rwa [← ha_st]),
    by rw [s2_rcfg]; exact s1_rmin,
    by show edge'.val - s2.recv.next.val ≤ 65535 * 2 ^ a.receive_shift.val; rw [s2_rcv]; exact hedge_diff_sh,
    by show edge'.val - s2.recv.next.val ≤ (lw.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val
       rw [s2_rcv, s2_buffer]; dsimp only [s1_pre]; rw [s1_rbl]
       have hz : (0#usize : Usize).val = 0 := rfl
       rw [hz, Nat.sub_zero]; exact hed_room,
    by rw [s2_ret]; exact s1_ps,
    by rw [s2_ret]; exact s1_nega,
    by rw [s2_pa]; exact s1_pa,
    by rw [s2_hraw]; exact s1_hraw,
    by show s2.recv.unacknowledged = 0#u8; rw [s2_rcv]; exact s1_unack,
    by rw [s2_rcfg]; exact s1_rcfg,
    by rw [s2_rtt]; exact s1_rto,
    by rw [s2_rtt]; exact s1_sst,
    by rw [s2_sc]; exact s1_tsb,
    by rw [s2_sc]; exact s1_tsba,
    by rw [s2_sc]; exact s1_urga,
    by show s2.recv.urgent = s2.recv.next; rw [s2_rcv],
    by show a.scaling = conn.Scaling.On ↔ ws.isSome = true; rw [ha_sc]; exact s2_scaling,
    by rw [s2_ret]; exact s1_r1m,
    by
      change a.receive_mss.val + 20 ≤ 1480
      rw [receiveMss, s2_receive_mss]
      have bound (net : fictionet_proto_tcp.segment.Network) : netMaxMss net + 20 ≤ 1480 := by
        cases net <;> simp [netMaxMss]
      exact bound ends.network,
    fun enabled => by
      obtain ⟨ece, cwr⟩ := negotiated enabled
      refine ⟨?_, ?_⟩
      · rwa [ece] at hb1
      · rwa [cwr] at hb2,
    by rw [s2_ret]; exact s1_r2syn,
    by
      change a.receive_shift.val =
        (match a.scaling with
         | .On => tcpShiftFor (lw.view s2.recv_buffer.storage).length
         | .Off => 0)
      rw [ha_rs, ha_sc, s2_receive_shift, s2_buffer]
      dsimp only [s1_pre]
      cases scaling : s2.agreed.scaling <;>
        simp [scaling, shiftValue, capacityEq, Slice.len_val],
    by show a.sack = _; rw [ha_sk]; exact s2_sack⟩, ?_⟩
  have ha_ss : a.send_shift = s2.agreed.send_shift := by dsimp only [a]; split <;> rfl
  refine ⟨?_, s2_settings.trans s1_settings, s2_far.trans s1_far, agreedMarker.trans initialMarker,
    fun off => ?_, ?_, ?_⟩
  · change s2.rtt.estimate = none
    rw [s2_rtt]
    exact initialEmpty
  · change a.scaling = .Off at off
    change a.send_shift.val = 0
    rw [ha_ss]
    rw [ha_sc] at off
    exact agree_shift_off bR bM eR eM s1_pre s2 mss ws seg.stamps sack_perm shift hs2 off
  · -- `agree` opens the congestion state with the send MSS and the initial window; the
    -- writes after it touch neither the congestion state nor the send MSS
    obtain ⟨s2', ⟨agreeRun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        congMss, -, congRecovery, -, -, -, -⟩, -, ⟨-, -, congWindow⟩, -, congSs, -⟩ :=
      TcpLayerTopHandshakeConnOps.agree_full_spec bR bM eR eM s1_pre mss ws seg.stamps sack_perm
        shift shiftBound
    have same : s2' = s2 := ok_inj (agreeRun.symm.trans hs2)
    rw [same] at congMss congRecovery congWindow congSs
    -- `agree` runs before the row leaves LISTEN (user.rs `accept_syn`), so not on a SYN-SENT
    -- row whose SYN was resent: the window opens at the initial window
    obtain ⟨s1', s1Run, s1State, -⟩ :=
      TcpLayerTopHandshakeConnOps.start_sending_spec bR bM eR eM lw prepared
    obtain rfl := ok_inj (s1Run.symm.trans hs1)
    have notResent : ¬ (s1_pre.incarnation.state = .SynSent ∧
        s1_pre.incarnation.congestion.recovery = .Timeout) := by
      intro h0
      have st : s1'.state = .SynSent := h0.1
      rw [s1State] at st
      change c.state = .SynSent at st
      rw [hlis] at st
      cases st
    show s2.congestion.mss = a.send_mss ∧ s2.congestion.recovery = .None ∧
      s2.congestion.cwnd.val = TcpProtoSpec.initialWindow s2.congestion.mss.val ∧
      s2.congestion.ssthresh.val = 65535 * 2 ^ 14
    exact ⟨congMss.trans ha_mss.symm, congRecovery, congWindow notResent, congSs⟩
  · change s2.cc.cubic.epoch_active = false
    rw [s2_cc]
    exact initialEpoch

theorem accept_syn_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (hlis : c.state = .Listen)
    (h : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    ColdMaskSound c' ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → (RttProofs.config c'.rtt_config).Valid) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → (RttProofs.tcp c'.rtt).Bounded) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → 1000 ≤ c'.rtt.rto.val) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → c'.rtt.rto.val ≤ 60000) ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.send.max_window.val ≤ 1073725440 ∧
    c'.send.window.val ≤ 1073741824 ∧
    c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
    c'.recv.edge.val < seq.LIMIT.val - 1 ∧
    c'.keep_alive_from = now ∧
    c'.retrans.una_since = now ∧
    c'.outstanding_since = now ∧
    c'.last_heard = now ∧
    c'.timers.idle = seq.FAR ∧
    c'.keep_alive_at = seq.FAR ∧
    c'.user_timeout_at = seq.FAR ∧
    c'.keep_alive_owed = conn.KeepAlive.No ∧
    c'.probes_unanswered = 0#u8 ∧
    c'.opened = c.opened ∧
    c'.reopen = c.reopen ∧
    c'.nagle = c.nagle ∧
    c'.idle = (if (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR then .Off else .On) ∧
    c'.ack_delay_ms = c.ack_delay_ms ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧
    c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.settings.r2_ms = c.settings.r2_ms ∧
    c'.tos = c.tos ∧
    c'.hop_limit = c.hop_limit ∧
    c'.challenge = conn.ChallengeLimit.DEFAULT ∧
    c'.settings.algorithm = c.settings.algorithm ∧
    c'.ecn.ece_owed = false ∧
    c'.ecn.cwr_owed = false ∧
    c'.ecn.timer_hold = false ∧
    c'.ecn.reduced_until = 0#u64 ∧
    c'.karn.active = false ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.last_ack_sent = c'.recv.next ∧
    c'.agreed.send_mss.val ≤
      min (match mss with | none => (match ends.network with | .V4 _ _ => 536 | .V6 _ _ => 1220) | some m => max m.val 48)
          (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match c'.agreed.stamps with | .On => 12 | .Off => 0) ∧
    (c'.agreed.stamps = .On →
      ∃ v e, seg.stamps = some (v, e) ∧ c'.ts_recent = v ∧ c'.recv_cold.ts_recent_at = now) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → 1000 ≤ c'.rtt_config.minimum.val) ∧
    c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
    c'.recv.edge.val - c'.recv.next.val ≤ (lw.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
    c'.retrans.probe_since = seq.FAR ∧
    c'.retrans.negative_advice_owed = false ∧
    c'.probe_answered = conn.Answered.No ∧
    c'.has_rx_ack_window = false ∧
    c'.recv.unacknowledged = 0#u8 ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
      c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    (c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → c'.rtt.rto.val = 1000) ∧
    c'.rtt.short_syn_timeout = false ∧
    c'.send_cold.ts_bytes = 0#u32 ∧
    c'.send_cold.ts_bytes_at = 0#u64 ∧
    c'.send_cold.urgent_active = false ∧
    c'.recv.urgent = c'.recv.next ∧
    (c'.agreed.scaling = conn.Scaling.On ↔ ws.isSome = true) ∧
    c'.retrans.retransmissions = 0#u8 ∧
    c'.agreed.receive_mss.val + 20 ≤ 1480 ∧
    (c'.agreed.ecn = conn.Ecn.On →
      arrive.has seg.flags arrive.ECE = ok true ∧ arrive.has seg.flags arrive.CWR = ok true) ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
    c'.agreed.receive_shift.val =
      (match c'.agreed.scaling with
       | .On => tcpShiftFor (lw.view c'.recv_buffer.storage).length
       | .Off => 0) ∧
    c'.agreed.sack =
      (match (generalizing := false) sack_perm with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off) := by
  exact (accept_syn_with_estimator_spec bR bM eR eM lw c c' mss ws sack_perm seg ends now hlis h).1

/-- An accepted SYN starts without a probe mark or first handoff and uses
SACK repair only when SACK was negotiated. -/
theorem accept_syn_retrans_and_repair {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.retrans.probe_seen = false ∧ c'.retrans.probe_at = seq.FAR ∧ c'.retrans.first_handoff = .None ∧
    (c'.congestion.repair = .Sack → c'.agreed.sack = .On) := by
  simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRowMtu, TcpEffect.synReceivedRow] at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  obtain ⟨facts, _, _, _, _, cleared, handoff, _, probeAt⟩ :=
    start_sending_listen_readback bR bM eR eM lw _ initial (by exact listen) initialRun
  obtain ⟨_, _, _, _, _, iss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, karn, urgent, _⟩ := facts
  obtain ⟨capacity, _, run⟩ := bind_ok_inv run
  obtain ⟨shift, shiftRead, shiftBound, _⟩ := shift_for_spec capacity
  rw [shiftRead, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨irs, _, run⟩ := bind_ok_inv run
  obtain ⟨next, _, run⟩ := bind_ok_inv run
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  let beforeAgree : conn.Conn B E :=
    { initial with
      incarnation.last_ack_sent := next,
      incarnation.agreed := { initial.agreed with receive_mss := TcpEffect.deviceMss ends.network deviceMtu },
      incarnation.retrans := { initial.retrans with first_handoff := .None },
      incarnation.challenge := conn.ChallengeLimit.DEFAULT,
      incarnation.recv := { initial.recv with next, edge := next, irs, urgent := next },
      incarnation.recv_cold := { initial.recv_cold with consumed := next } }
  obtain ⟨_, _, _, _, _, _, retrans, _⟩ :=
    agree_full_spec bR bM eR eM beforeAgree agreed mss ws seg.stamps sack shift iss shiftBound karn urgent
      (by
        show TcpEffect.deviceMss ends.network deviceMtu = TcpEffect.deviceMss initial.ends.network deviceMtu
        obtain ⟨initial', initialSpec, _, _, hInitEnds, _⟩ :=
          TcpLayerTopHandshakeConnOps.start_sending_spec bR bM eR eM lw _
        obtain rfl := ok_inj (initialSpec.symm.trans initialRun)
        rw [hInitEnds])
      agreeRun
  have repair := TcpLayerTopHandshakeConnOps.agree_repair_sack_sync bR bM eR eM shiftBound agreeRun
  obtain ⟨ecn, _, run⟩ := bind_ok_inv run
  obtain ⟨ece, _, run⟩ := bind_ok_inv run
  obtain ⟨cwr, _, run⟩ := bind_ok_inv run
  let negotiated : conn.Agreed :=
    if (ecn && ece) && cwr then { agreed.agreed with ecn := .On } else agreed.agreed
  have hnegotiated :
      (if (ecn && ece) && cwr then ok { agreed.agreed with ecn := .On } else ok agreed.agreed) =
        ok negotiated := by
    dsimp only [negotiated]; split <;> rfl
  rw [hnegotiated, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨masked, maskRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ masked maskRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ offered offerRun
  change agreed.retrans.probe_seen = false ∧ agreed.retrans.probe_at = seq.FAR ∧
    agreed.retrans.first_handoff = .None ∧
    (agreed.congestion.repair = .Sack → negotiated.sack = .On)
  have sackKept : negotiated.sack = agreed.agreed.sack := by
    dsimp only [negotiated]; split <;> rfl
  rw [sackKept]
  exact ⟨by rw [retrans]; exact cleared, by rw [retrans]; exact probeAt, by rw [retrans], repair⟩

/-- At any device MTU `mtu`: An accepted SYN agrees Timestamps exactly when the listener's setting offers them and the
SYN carried the option (RFC 7323 section 3.2; `agree` reads `syn_timestamp_offer`, the
setting, since `start_sending` leaves the offer `Current`). -/
theorem accept_syn_with_mtu_stamps {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (mtu : U32) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack seg ends now mtu = ok c') :
    (match c'.agreed.stamps with | .On => true | .Off => false) =
      (c.settings.offer_timestamps && seg.stamps.isSome) := by
  simp only [TcpEffect.accept_syn_with_mtu_eq, TcpEffect.synRow, TcpEffect.irsRowMtu, TcpEffect.synReceivedRow] at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  obtain ⟨_, settings, _, current, _, _, _⟩ := start_sending_listen_readback bR bM eR eM lw _ initial (by exact listen) initialRun
  have offer : TcpLayerUser.connSynTimestampOffer initial = c.settings.offer_timestamps := by
    unfold TcpLayerUser.connSynTimestampOffer
    rw [current]
    exact congrArg conn.Settings.offer_timestamps settings
  iterate 5 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  obtain ⟨-, hoff, hon⟩ := TcpLayerTier1.agree_parts bR bM eR eM _ _ _ _ _ _ agreed agreeRun
  have hst : (match agreed.agreed.stamps with | .On => true | .Off => false) =
      (c.settings.offer_timestamps && seg.stamps.isSome) := by
    cases ho : c.settings.offer_timestamps
    · have h := (hoff (by
        change TcpLayerUser.connSynTimestampOffer initial = false
        rw [offer, ho])).1
      change agreed.incarnation.agreed.stamps = .Off at h
      change (match agreed.incarnation.agreed.stamps with | .On => true | .Off => false) = _
      rw [h]; rfl
    · obtain ⟨hn, hs⟩ := hon (by
        change TcpLayerUser.connSynTimestampOffer initial = true
        rw [offer, ho])
      change (match agreed.incarnation.agreed.stamps with | .On => true | .Off => false) = _
      cases hss : seg.stamps with
      | none => rw [hn hss]; rfl
      | some p => rw [(hs p.1 p.2 hss).1]; rfl
  iterate 4 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  rename_i finalAgreement finalAgreementRun
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨armed, armRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ armed armRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offerRun
  change (match finalAgreement.stamps with | .On => true | .Off => false) = _
  split at finalAgreementRun <;> obtain rfl := ok_inj finalAgreementRun <;> exact hst


/-- An accepted SYN agrees Timestamps exactly when the listener's setting offers them and the
SYN carried the option (RFC 7323 section 3.2; `agree` reads `syn_timestamp_offer`, the
setting, since `start_sending` leaves the offer `Current`). -/
theorem accept_syn_stamps {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    (match c'.agreed.stamps with | .On => true | .Off => false) =
      (c.settings.offer_timestamps && seg.stamps.isSome) :=
  accept_syn_with_mtu_stamps bR bM eR eM lw c c' mss ws sack seg ends now 0#u32 listen run

theorem accept_syn_invalid_ack_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.incarnation.recv_cold.invalid_ack_at = seq.FAR := by
  match (TcpEffect.accept_syn_effect bR bM eR eM c mss ws sack seg ends now c').mp run with
  | .accepted (startSending := sending) (agree := agree) (refreshColdMask := refresh)
      (offerSynWindow := offer) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offer
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ _ refresh
    have initial := TcpEffect.start_sending_invalid_ack_at bR bM eR eM sending
    have kept := TcpEffect.agree_invalid_ack_at bR bM eR eM agree
    exact kept.trans initial

#print axioms accept_syn_with_estimator_spec
#print axioms accept_syn_retrans_and_repair
end TcpLayerTopHandshakeListenSynTrace
