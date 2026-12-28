import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStampsMtu

/-! # An accepted SYN at the standalone MTU 0

The statements of `AcceptSynStampsMtu` at `mtu = 0`, with the standalone
receive MSS (1460 on IPv4, 1220 on IPv6). -/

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

/-! ## At the standalone MTU 0 -/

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
    c'.retrans.retry_since = now ∧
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
  have hz : (TcpEffect.deviceMss ends.network 0#u32).val =
      (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) := by
    rw [TcpEffect.deviceMss_val]; cases ends.network <;> rfl
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61⟩ :=
    accept_syn_with_mtu_listen_spec bR bM eR eM lw c c' mss ws sack_perm seg ends now 0#u32 hlis h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, (by rw [← hz]; revert x38; cases mss <;> exact id), x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, (by rw [x57]; exact TcpEffect.deviceMss_zero_le_1460 ends.network), x58, x59, x60, x61⟩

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
    c'.retrans.retry_since = now ∧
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
    c'.cc.cubic.epoch_active = false :=
  ⟨accept_syn_full_spec bR bM eR eM lw c c' mss ws sack_perm seg ends now hlis h,
    (accept_syn_with_mtu_estimator_spec bR bM eR eM lw c c' mss ws sack_perm seg ends now 0#u32 hlis h).2⟩

theorem accept_syn_retrans_and_repair {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.retrans.probe_seen = false ∧ c'.retrans.probe_ms = 0#u64 ∧ c'.retrans.first_handoff = .None ∧
    (c'.congestion.repair = .Sack → c'.agreed.sack = .On) ∧ c'.retrans.probe_owed = .No :=
  accept_syn_with_mtu_retrans_and_repair bR bM eR eM lw c c' mss ws sack seg ends now 0#u32 listen run

theorem accept_syn_invalid_ack_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.incarnation.recv_cold.invalid_ack_at = seq.FAR :=
  accept_syn_with_mtu_invalid_ack_at bR bM eR eM c c' mss ws sack seg ends now 0#u32 run

#print axioms accept_syn_with_estimator_spec
#print axioms accept_syn_retrans_and_repair
end TcpLayerTopHandshakeListenSynTrace
