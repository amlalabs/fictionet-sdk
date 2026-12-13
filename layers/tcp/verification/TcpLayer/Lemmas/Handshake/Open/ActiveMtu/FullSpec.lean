import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Frame
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingFlight
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Frame.Outer.UserConnOpenActive
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.RowsInvPlus.Host.ActiveFields

/-! # What a taken active OPEN at a device MTU leaves in the row

Each lemma is the standalone OPEN's (`mtu = 0`) read through
`open_active_with_mtu_frame`: the parts the device MTU does not touch are the
standalone row's, and only the receive MSS, the send MSS and the congestion
state are read again. The device MSS must be positive (`Tcp::host_open_active`
refuses the OPEN when it is zero).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpenMtu

open TcpEffect
open TcpLayerScoreboard (ok_inj)

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The send MSS of the active OPEN fits a `u16` and is positive when the device MSS is. -/
theorem activeSendMss_bounds (network : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (hpos : 0 < (deviceMss network mtu).val) :
    (activeSendMss network mtu).val ≤ 65535 ∧ 0 < (activeSendMss network mtu).val := by
  simp only [activeSendMss, lesser_val]
  cases network <;>
    simp only [TcpEffect.defaultSendMss, conn.DEFAULT_MSS_V4_val, conn.DEFAULT_MSS_V6_val] <;> omega

/-- The standalone OPEN taken, its row `mtuRow`-framed is the OPEN taken at `mtu`. -/
theorem open_active_with_mtu_of_frame {c c0 : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32} {cg : congestion.Congestion}
    (h0 : user.Conn.open_active iR iM eR eM c ends now generation = ok (.Ok (), c0))
    (hcg : congestion.Congestion.opened (activeSendMss ends.network mtu) c0.incarnation.send.iss
      congestion.Repair.Partial = ok cg) :
    user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu =
      ok (.Ok (), mtuRow c0 (deviceMss ends.network mtu) (activeSendMss ends.network mtu) cg) := by
  rw [open_active_eq_mtu_zero] at h0
  cases open_active_with_mtu_to_run iR iM eR eM h0 with
  | @opened reset started refreshed pseudo withLocal baseSum maxLen cg0 refusal resetSettings
      pseudoConst addLocal addRemote maxSegmentLen startSending congestionOpened refreshColdMask =>
    obtain ⟨mask, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      (synSentRow started (TcpEffect.deviceMss ends.network 0#u32)
        (lesser (TcpEffect.defaultSendMss ends.network) (TcpEffect.deviceMss ends.network 0#u32)) cg0)
    rw [hmask] at refreshColdMask
    obtain rfl := Result.ok_injective refreshColdMask
    have hrec : cg.recovery = cg0.recovery := by
      rw [opened_recovery hcg, opened_recovery congestionOpened]
    exact open_active_with_mtu_of_run iR iM eR eM
      (OpenActiveMtuRun.opened refusal resetSettings pseudoConst addLocal addRemote maxSegmentLen
        startSending hcg
        (refresh_cold_mask_mtuRow iR iM eR eM _ _ (deviceMss ends.network mtu)
          (activeSendMss ends.network mtu) cg hrec hmask))

/-- `open_active_full_spec` at device MTU `mtu`. -/
theorem open_active_mtu_full_spec (lw : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (ends : conn.Ends) (now generation : U64) (mtu : U32)
    (hpos : 0 < (deviceMss ends.network mtu).val)
    (href : user.Conn.open_active_refusal c ends = ok none) :
    ∃ c' : conn.Conn B E,
      (user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c') ∧
      c'.state = .SynSent ∧
      c'.generation = generation ∧
      c'.ends = ends ∧
      c'.opened = .Active ∧
      c'.now = now ∧
      c'.owes = true ∧
      c'.changed = true ∧
      TxChecksumAndMtuOk c' ∧
      c'.ack_owed = false ∧
      c'.isn = .Due ∧
      c'.reset = c.reset ∧
      c'.reports.pending = false ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window = 0#u64 ∧
      c'.send.max_window = 0#u64 ∧
      c'.send.fin = .None ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.send_buffer.start = 0#usize ∧
      c'.send_buffer.len = 0#usize ∧
      c'.recv.irs = seq.CYCLE ∧
      c'.recv.next = seq.CYCLE ∧
      c'.recv.edge = seq.CYCLE ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = 0#usize ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.early.rows = c.early.rows ∧
      c'.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.nagle = conn.Nagle.On ∧
      c'.idle = conn.Idle.Off ∧
      c'.ack_delay_ms = 0#u64 ∧
      c'.keep_alive_ms = seq.FAR ∧
      c'.user_timeout_ms = seq.FAR ∧
      c'.keep_alive_at = seq.FAR ∧
      c'.user_timeout_at = seq.FAR ∧
      c'.retrans.retransmissions = 0#u8 ∧
      c'.settings.r2_ms = conn.Settings.DEFAULT.r2_ms ∧
      c'.retrans.r2_syn_ms = conn.RetransLimits.DEFAULT.r2_syn_ms ∧
      c'.retrans.una_since = now ∧
      c'.retrans.r1_advised = false ∧
      c'.retrans.negative_advice_owed = false ∧
      c'.tos = 0#u8 ∧
      c'.hop_limit = none ∧
      c'.settings.reports = conn.ReportSwitch.On ∧
      c'.challenge = conn.ChallengeLimit.DEFAULT ∧
      c'.ecn = conn.EcnState.OFF ∧
      c'.cc = conn.Cc.DEFAULT ∧
      c'.offer_timestamps = false ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv_buffer.storage).length ∧
      0 < c'.congestion.mss.val ∧
      0 < c'.congestion.cwnd.val ∧
      c'.timers.retransmit = seq.FAR ∧
      c'.timers.persist = seq.FAR ∧
      c'.timers.time_wait = seq.FAR ∧
      c'.timers.ack = seq.FAR ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      c'.rtt.estimate = none := by
  obtain ⟨c0, ⟨h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, -, -, f58, f59, f60, f61, f62, f63⟩, empty⟩ :=
    TcpLayerTopHandshakeConnOps.open_active_full_spec iR iM eR eM lw c ends now generation href
  obtain ⟨hle, hspos⟩ := activeSendMss_bounds ends.network mtu hpos
  obtain ⟨cg, hcg, hcg_mss, hcg_cw, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec
    (activeSendMss ends.network mtu) c0.incarnation.send.iss .Partial hle
  have hmpos : 0 < cg.mss.val := by rw [hcg_mss]; exact hspos
  have hcwpos : 0 < cg.cwnd.val := hcg_cw hspos
  exact ⟨_, ⟨open_active_with_mtu_of_frame iR iM eR eM h0 hcg, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, hmpos, hcwpos, f58, f59, f60, f61, f62, f63⟩, empty⟩

end TcpLayerTopHandshakeOpenMtu
