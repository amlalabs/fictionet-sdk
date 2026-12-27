import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.FullSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingCount

/-! # The standalone OPEN's row facts, read at a device MTU

`open_active_extra_spec`, `open_active_records_fields` and the one-field
readbacks of the standalone OPEN, for `open_active_with_mtu` at `mtu`, read
through `open_active_with_mtu_frame`. Only the facts about the receive MSS and
the congestion state are proved again.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpenMtu

open TcpEffect
open TcpLayerScoreboard (ok_inj)

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `open_active_records_fields` at device MTU `mtu`. -/
theorem open_active_mtu_records_fields (lw : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (ends : conn.Ends) (now : U64) {generation : U64} {mtu : U32}
    (hpos : 0 < (deviceMss ends.network mtu).val)
    (hcl : c.state = .Closed)
    (href : user.Conn.open_active_refusal c ends = ok none)
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.congestion.recover = c'.send.iss ∧
    c'.retrans.first_handoff = .None ∧
    c'.retrans.probe_seen = false ∧ c'.retrans.probe_at = seq.FAR ∧
    c'.send_cold.path_mss = seq.FAR ∧
    c'.send_cold.ts_bytes = 0#u32 ∧
    c'.send_cold.ts_bytes_at = 0#u64 ∧
    c'.send_cold.prev_loss_end = 0#u64 ∧
    c'.recv.unacknowledged = 0#u8 ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.recv_cold.early_fin = seq.FAR ∧
    c'.congestion.recovery = .None ∧
    c'.send_cold.active_ts_offer = .Current ∧
    c'.send_cold.timer_resent = assemble.Run.EMPTY ∧
    c'.congestion.cwnd.val ≤ 1073725440 ∧ c'.congestion.ssthresh.val ≤ 1073725440 ∧
    c'.congestion.mss.val < c'.congestion.cwnd.val ∧ 0 < c'.congestion.mss.val ∧
    c'.send_cold.limited_credit = 0#u8 ∧
    c'.congestion.mss.val ≤ c'.congestion.ssthresh.val ∧
    c'.send_cold.first_syn_ack = .Gone ∧
    c'.flight = TcpEffect.flightCleared c.flight := by
  obtain ⟨c0, cg, h0, hcg, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  obtain ⟨-, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, r13, r14, -, -, -, -, r19, -, r21, r22, -, -⟩ :=
    TcpLayerTopRowsInvPlusHost.open_active_records_fields iR iM eR eM lw c c0 ends now hcl href h0
  obtain ⟨hle, hspos⟩ := activeSendMss_bounds ends.network mtu hpos
  obtain ⟨cgo, hcgo, hcgo_mss, -, hcgo_ss, hcgo_rec, hcgo_recovery, -, -, hcgo_cw⟩ :=
    TcpLayerTopHandshakeConnOps.congestion_opened_spec
      (activeSendMss ends.network mtu) c0.incarnation.send.iss .Partial hle
  obtain rfl := ok_inj (hcg.symm.trans hcgo)
  have hiw := TcpLayerTopRowReads.initialWindow_le_four (activeSendMss ends.network mtu).val
  refine ⟨hcgo_rec, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, hcgo_recovery, r13, r14,
    ?_, ?_, ?_, ?_, r19, ?_, r21, r22⟩
  · show cg.cwnd.val ≤ 1073725440
    rw [hcgo_cw]; omega
  · show cg.ssthresh.val ≤ 1073725440
    rw [hcgo_ss]; decide
  · show cg.mss.val < cg.cwnd.val
    rw [hcgo_cw, hcgo_mss]; exact TcpLayerTopRowReads.lt_initialWindow hspos
  · show 0 < cg.mss.val
    rw [hcgo_mss]; exact hspos
  · show cg.mss.val ≤ cg.ssthresh.val
    rw [hcgo_mss, hcgo_ss]; omega

/-- `open_active_extra_spec` at device MTU `mtu`: the receive MSS is the device MSS. -/
theorem open_active_mtu_extra_spec (lw : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (ends : conn.Ends) (now : U64) {generation : U64} {mtu : U32}
    (hpos : 0 < (deviceMss ends.network mtu).val)
    (hcl : c.state = .Closed)
    (hnext : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (href : user.Conn.open_active_refusal c ends = ok none)
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    ColdMaskSound c' ∧
    rowPendingReports c' = [] ∧
    c'.reports.close = conn.CloseReport.None ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    c'.rtt.rto.val = 1000 ∧
    c'.rtt.short_syn_timeout = false ∧
    c'.keep_alive_from = now ∧
    c'.retrans.retry_since = now ∧
    c'.last_heard = now ∧
    c'.timers.idle = seq.FAR ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.agreed.send_shift = 0#u8 ∧
    c'.agreed.stamps = conn.Stamps.Off ∧
    c'.keep_alive_owed = conn.KeepAlive.No ∧
    c'.reopen.from_tw = false ∧
    c'.incarnation.tw_at_far = false ∧
    c'.retrans.probe_since = seq.FAR ∧
    c'.has_rx_ack_window = false ∧
    c'.send_cold.urgent_active = false ∧
    c'.probes_unanswered = 0#u8 ∧
    c'.probe_answered = conn.Answered.No ∧
    c'.karn.active = false ∧
    c'.agreed.receive_mss = TcpEffect.deviceMss ends.network mtu ∧
    c'.agreed.ecn = conn.Ecn.Off ∧
    c'.settings = conn.Settings.DEFAULT ∧
    c'.retrans.probe_at = seq.FAR := by
  have hrf := open_active_mtu_records_fields iR iM eR eM lw c c' ends now hpos hcl href h
  obtain ⟨c0, cg, h0, hcg, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13_old, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, -, e26, e27, e28⟩ :=
    TcpLayerTopHandshakeOpen.open_active_extra_spec iR iM eR eM lw c c0 ends now hcl hnext href h0
  obtain ⟨hrec0, -, -, -, -, -, -, -, -, -, -, hrecovery0, -⟩ :=
    TcpLayerTopRowsInvPlusHost.open_active_records_fields iR iM eR eM lw c c0 ends now hcl href h0
  obtain ⟨hwf0m, hwf0c, hwf0l⟩ := e13_old
  obtain ⟨hrec', -⟩ := hrf
  obtain ⟨hle, -⟩ := activeSendMss_bounds ends.network mtu hpos
  obtain ⟨cgo, hcgo, hcgo_mss, -, -, -, hcgo_recovery, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec
    (activeSendMss ends.network mtu) c0.incarnation.send.iss .Partial hle
  obtain rfl := ok_inj (hcg.symm.trans hcgo)
  -- the cold mask reads the congestion state only through its recovery, off in both rows
  have hcms : ColdMaskSound (mtuRow c0 (deviceMss ends.network mtu) (activeSendMss ends.network mtu) cg) := by
    obtain ⟨tx, rx⟩ := e1
    refine ⟨fun h => tx (by simpa [coldTx, conn.Conn.congestion, hcgo_recovery, hrecovery0] using h),
      fun h => rx (by simpa [coldRx, conn.Conn.congestion, hcgo_recovery, hrecovery0] using h)⟩
  have hwf : CongestionWf cg (mtuRow c0 (deviceMss ends.network mtu) (activeSendMss ends.network mtu) cg).cc.cubic := by
    have hr : cg.recover = c0.incarnation.congestion.recover := hrec'.trans hrec0.symm
    refine ⟨by rw [hcgo_mss]; exact hle, ?_, ?_⟩
    · rw [hr]; exact hwf0c
    · rw [hr]; exact hwf0l
  exact ⟨hcms, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hwf, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, rfl, e26, e27, e28⟩

theorem open_active_mtu_repair_partial {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.congestion.repair = .Partial := by
  obtain ⟨c0, cg, -, hcg, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  obtain ⟨iw, -, rfl⟩ := TcpEffect.Congestion.opened_state hcg
  rfl

theorem open_active_mtu_no_early_fin {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.incarnation.recv_cold.early_fin = seq.FAR := by
  obtain ⟨c0, cg, h0, -, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  have h1 := TcpLayerTopCloseArriveSpec.open_active_no_early_fin iR iM eR eM c c0 ends now h0
  exact h1

theorem open_active_mtu_listener_none {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.listener_port = none := by
  obtain ⟨c0, cg, h0, -, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  have h1 := TcpLayerOuter.user_Conn_open_active_listener_none iR iM eR eM c ends now generation h0
  exact h1

theorem open_active_mtu_invalid_ack_at {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.incarnation.recv_cold.invalid_ack_at = seq.FAR := by
  obtain ⟨c0, cg, h0, -, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  have h1 := TcpLayerTopHandshakeOpen.open_active_invalid_ack_at iR iM eR eM c c0 ends now h0
  exact h1

theorem open_active_mtu_next_rtt_config {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.next_rtt_config = c.next_rtt_config := by
  obtain ⟨c0, cg, h0, -, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  have h1 := TcpLayerTopHandshakeOpen.open_active_next_rtt_config iR iM eR eM h0
  exact h1

/-- An active OPEN at any device MTU leaves the flight table cleared and no segment of the initial window
counted. -/
theorem open_active_mtu_flight {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.flight = TcpEffect.flightCleared c.flight ∧ c'.send_cold.iw_sent = 0#u64 := by
  obtain ⟨c0, cg, h0, -, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  have h1 := TcpLayerTopHandshakeConnOps.open_active_flight (bR := iR) (bM := iM) (eR := eR) (eM := eM) h0
  have h2 := TcpLayerTopHandshakeConnOps.open_active_none_counted h0
  exact ⟨h1, h2⟩

end TcpLayerTopHandshakeOpenMtu
