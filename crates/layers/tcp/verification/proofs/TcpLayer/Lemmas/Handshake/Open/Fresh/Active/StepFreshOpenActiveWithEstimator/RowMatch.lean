import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingEdge
import TcpLayer.Lemmas.Row.Edge.Unsent
import TcpLayer.Lemmas.OurSynsWs
import TcpLayer.Lemmas.Handshake.Open.Unended
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.SendMssLe
import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Conn.CcDefault
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SettingsDefault
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Facts
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.CongestionMss
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.ProbeOwed

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen

variable {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

theorem step_fresh_open_active_row_match
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg}
    {eff g : U64} {la : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {ends : conn.Ends}
    {row row' : conn.Conn Bf Rn} {nm t : Nat} {inc : Inc Msg}
    (hv6 : TcpEffect.V6Device net deviceMtu)
    (hends_net : ends.network = net)
    (hpos : 0 < (TcpEffect.deviceMss ends.network deviceMtu).val)
    (hcl : row.state = .Closed)
    (hnext : row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (href : user.Conn.open_active_refusal row ends = ok none)
    (hoa : user.Conn.open_active_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row ends eff g deviceMtu = ok (.Ok (), row'))
    (hinc_agreed : inc.agreed = defaultAgreed)
    (hinc_pair : inc.pair = endsToPair ends)
    (hinc_start : inc.start.isReopened = false)
    (hinc_rebuilt : inc.own.any Ev.isRebuilt = false)
    (hinc_log : entries inc.log = [.user t (.openActive (some (tcpToAddr la)) false none)])
    (hinc_proto : inc.proto = [])
    (hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm])
    (hno_obl_new : NoPendingEndpointObligations tcpEndpointConfig defaultAgreed (entries inc.log) false) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc := by
  obtain ⟨row0, rowFacts, -⟩ := TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) row ends eff g deviceMtu hpos href
  obtain ⟨hoa0, hr'_st, _, hr'_ends, hr'_op, _, _, _, _,
      _, _, _, _, hr'_iss, hr'_una, _, hr'_max, _, hr'_mwnd,
      hr'_sfin, _, _, hr'_sbl, _, hr'_rnxt, hr'_redg, _, _, _,
      _, hr'_el, _, _, _, hr'_nag, hr'_idl, _, hr'_ka, hr'_ut, _,
      _, _, hr'_r2m, _, _, _, _, hr'_tos, hr'_hl, hr'_repen,
      _, hr'_ecn, hr'_cc, _, _, _, _, _, hr'_tr, _, _, _,
      _, _⟩ := rowFacts
  have hrow_eq : row0 = row' := (Prod.mk.inj (TcpLayerScoreboard.ok_inj (hoa0.symm.trans hoa))).2
  subst row0
  obtain ⟨_, _, _, _, _, _, hr'_rto_eq, hr'_sst,
      _, _, _, _, _, _, hr'_stamps_off, _, _, _,
      _, hr'_hrx, hr'_urg, hr'_prb, hr'_pa, hr'_karn, hr'_rmss_ok, hr'_ag_ecn, hr'_set⟩ :=
    TcpLayerTopHandshakeOpenMtu.open_active_mtu_extra_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' ends eff hpos hcl hnext href hoa
  let uc : UserCall := .openActive (some (tcpToAddr la)) false none
  refine TcpLayerTopFrame.rowMatchesInc_of_states [.SynSent] (List.mem_singleton.mpr hr'_st) ?_
  intro f off
  cases f <;> try exact absurd off (by decide)
  case orphan_release =>
    intro _ hasFin _
    exact (hasFin hr'_sfin).elim
  case in_names =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hnames_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
  case not_ended =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_proto]; rfl
  case not_awaiting_rst =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_proto]; rfl
  case not_pending_abort =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_proto]; rfl
  case no_abort_call =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_log]; rfl
  case no_owed_rst =>
    exact fun _ h => by rw [hinc_proto] at h; cases h
  case no_pending_obl =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_agreed, hinc_start, hinc_rebuilt]
    exact hno_obl_new
  case sent_le_now =>
    exact fun _ _ => by rw [hinc_proto]; rfl
  case pair_eq =>
    exact fun _ => by rw [hr'_ends, hinc_pair]
  case phase_eq =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_proto]; simp [rowPhase, hr'_st, hr'_iss, hr'_max]; rfl
  case listening_eq =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_log, hr'_st]; rfl
  case syn_sent_syns =>
    exact fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
  case agreed_scaling_sync =>
    exact fun _ hns => False.elim (hns hr'_st)
  case agreed_sack_sync =>
    exact fun _ hns => False.elim (hns hr'_st)
  case repair_sack_sync =>
    exact fun _ repair => by
        rw [TcpLayerTopHandshakeOpenMtu.open_active_mtu_repair_partial _ _ _ _ hoa] at repair
        cases repair
  case live_sync =>
    exact fun _ => ⟨by rw [hinc_log]; rfl, fun _ => by simp only [listens, hinc_log, lastCall]; rfl⟩
  case state_sync =>
    exact fun _ => by rw [hinc_proto, hr'_st]; exact ⟨rfl, rfl, rfl, rfl⟩
  case fin_called_iff =>
    exact fun _ => by rw [hinc_log]; simp [Entry.closeCall, hr'_sfin]
  case fin_sent_iff =>
    exact fun _ =>
        ⟨(fun _ h => by rw [hr'_sfin] at h; cases h),
         (fun _ => by rw [hinc_proto]; rfl)⟩
  case snd_sync =>
    exact fun _ hlt => by rw [hr'_iss, hr'_max] at hlt; omega
  case edge_sync =>
    exact fun _ _ => by
        rw [hinc_proto]
        exact .of_no_syn rfl (TcpLayerTopHandshakeConnOps.open_active_mtu_edge hoa).le
          (by rw [TcpLayerTopHandshakeConnOps.open_active_mtu_taken hoa]; decide)
          (by rw [hr'_una, hr'_iss])
  case unsent_syn_no_syns =>
    exact fun _ _ => by
        rw [hinc_proto, hr'_mwnd]; exact ⟨rfl, rfl, fun _ h _ => by cases h⟩
  case rcv_sync =>
    exact fun _ hns => False.elim (hns hr'_st)
  case window_offered =>
    exact fun _ hns => False.elim (hns hr'_st)
  case rx_ack_window_sync =>
    exact fun _ => by rw [hinc_proto, hr'_hrx]; rfl
  case rx_urgent_sync =>
    exact fun _ hns => False.elim (hns hr'_st)
  case agreed_sync =>
    exact fun _ hns => False.elim (hns hr'_st)
  case our_syns_ws => exact .none (by rw [hinc_proto]; rfl)
  case ts_sync =>
    exact fun _ hon => by rw [hr'_stamps_off] at hon; cases hon
  case settings_sync =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_log]
    simp [uc, nagleOn, cubicOn, r2Now, r2AboveR1, userTimeoutNow, keepAliveNow, reportsOn,
      diffservNow, ttlNow, openedPassively, settingsNow, Settings.read, lastCall, tcpEndpointConfig,
      hr'_nag, hr'_cc, conn.Cc.DEFAULT_eq, hr'_r2m, hr'_ut, hr'_ka,
      hr'_repen, hr'_tos, hr'_hl, hr'_op, hr'_set, conn.Settings.DEFAULT_eq, conn.DEFAULT_R2_MS_eq,
      seq.FAR_val]
  case cong_sync =>
    exact fun _ hest => by
        rw [hinc_proto] at hest; simp [established, sndState, withPrefix, withPrefixAux, SndState.init] at hest
  case cubic_sync =>
    exact fun _ _ active => by
        simp [hr'_cc, conn.Cc.DEFAULT_eq, congestion.Cubic.INITIAL_eq] at active
  case ecn_sync =>
    exact fun _ =>
        ⟨(fun h => by rw [hinc_proto] at h; simp [ectEver, txs] at h),
         (fun h => by rw [hinc_proto] at h; simp [ecnMayMark, ourSyns, txs] at h),
         (fun h => by rw [hinc_proto] at h; simp [ecnRequired, txs] at h),
         (by rw [hinc_proto, hr'_ecn]; simp [eceOn, rxs, conn.EcnState.OFF_eq]),
         (fun h => by rw [hinc_proto] at h; simp [cwrPending, withPrefix, withPrefixAux] at h),
         (fun h _ => by rw [hr'_ecn] at h; simp [conn.EcnState.OFF_eq] at h),
         (fun h => by
           rw [hr'_una, TcpLayerTier1.eceDataEnd_of_fin_none hr'_sfin, hr'_max, hr'_ecn] at h
           simp [seq.CYCLE_eq, conn.EcnState.OFF_eq] at h),
         (fun _ _ _ _ hi => by
           have received := List.mem_of_getElem? hi
           rw [hinc_log, List.mem_singleton] at received
           cases received),
         (fun h => by
           rw [hr'_una, TcpLayerTier1.eceDataEnd_of_fin_none hr'_sfin, hr'_max, hr'_ecn] at h
           simp [seq.CYCLE_eq, conn.EcnState.OFF_eq] at h),
         (by rw [hr'_ecn]; simp [conn.EcnState.OFF_eq]),
         (fun _ off hoff => by
           rw [hinc_log, ← List.nil_append [Entry.user t uc], TcpLayerTopInv.lro_snoc_user] at hoff
           cases hoff)⟩
  case owed_sync =>
    exact fun _ r hr => by rw [hinc_proto] at hr; cases hr
  case receive_mss_ok =>
    exact fun _ => by rw [hr'_ends]; exact hr'_rmss_ok
  case device_mss_sync =>
    exact TcpLayerTopFrame.device_mss_sync_of_off
      (fun _ => by rw [hr'_ends]; exact TcpLayerTopHandshakeOpenMtu.open_active_mtu_send_mss_le hoa)
      (fun _ => hr'_stamps_off)
  case v6_device =>
    exact fun _ => by rw [hr'_ends, hends_net]; exact hv6
  case smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_of_eq
      (TcpLayerTopHandshakeOpenMtu.open_active_mtu_congestion_mss hoa)
  case path_room =>
    exact fun _ he => by rw [hinc_proto] at he; cases he
  case ecn_setup_syn_ack =>
    exact fun _ hecn => by rw [hr'_ag_ecn] at hecn; cases hecn
  case urgent_sync =>
    exact fun _ => by rw [hinc_log]; simp [urgentEndOffset, prefixes, prefixesAux, uc, hr'_urg]
  case alive_sync =>
    exact fun _ =>
        ⟨by rw [hr'_prb]; exact Nat.zero_le _,
         (fun h => by rw [hr'_idl] at h; cases h),
         fun _ => by rw [hinc_proto, hr'_pa]; simp [probesAnswered, withPrefix, withPrefixAux],
         (fun _ t0 ht0 => by rw [hinc_log] at ht0; exact nomatch (show none = some t0 from ht0)),
         .of_ineligible (by rw [hr'_st]; rfl)⟩
  case ack_allowance_sync =>
    exact fun _ hns => False.elim (hns hr'_st)
  case ack_owed_read =>
    exact fun _ hns => False.elim (hns hr'_st)
  case ack_timer_unacked =>
    exact fun _ hns => False.elim (hns hr'_st)
  case syn_probe_unanswered =>
    exact fun _ _ => hr'_pa
  case settings_reads =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_log]
    simp [uc, tsOfferSetting, challengeLimitNow, challengeIntervalNow, settingsNow, Settings.read,
      lastCall, tcpEndpointConfig, hr'_set, conn.Settings.DEFAULT_eq, conn.DEFAULT_CHALLENGE_LIMIT_eq,
      conn.DEFAULT_CHALLENGE_INTERVAL_MS_eq, conn.TCP_FIN_TIMEOUT_MS_eq, listenerDiffserv, prefixes, prefixesAux,
      listenerSet]
  case retrans_sync =>
    exact fun _ hlt => by rw [hr'_una, hr'_max] at hlt; omega
  case window_probe_sync =>
    exact .of_not_synAcked (congrArg (fun p => (sndState inc.agreed p).synAcked) hinc_proto) (TcpLayerTopHandshakeOpenMtu.open_active_mtu_probe_off _ _ _ _ hoa).2.1
      (TcpLayerTopHandshakeOpenMtu.open_active_mtu_probe_off _ _ _ _ hoa).1
  case rto_sync =>
    exact fun _ => by
        rw [hinc_log, hinc_agreed]
        have hrt1 : (rtoAfter tcpEndpointConfig.rto defaultAgreed ([Entry.user t uc] : List (Entry Msg))).rto = 1000 := rfl
        have hrt2 : (rtoAfter tcpEndpointConfig.rto defaultAgreed ([Entry.user t uc] : List (Entry Msg))).shortSyn = false := rfl
        dsimp only [uc] at hrt1 hrt2 ⊢
        rw [hrt1, hrt2, hr'_rto_eq, hr'_sst]
        exact ⟨le_rfl, rfl, by
          have whole := TcpLayerRtoWhole.wholeRto_same (p := tcpEndpointConfig.rto) (a := defaultAgreed) (tr := [])
            (es := ([Entry.user t uc] : List (Entry Msg))) rfl (by simp [Entry.isRtt])
          have start : TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto defaultAgreed
            ([] : List (Entry Msg)) = 1000 := rfl
          exact le_of_eq (whole.trans start).symm⟩
  case retrans_timer_ge_lastSend =>
    exact fun _ hne => False.elim (hne hr'_tr)
  case last_send_rto =>
    exact fun _ _ y _ _ hout _ => by
        rw [hinc_proto] at hout
        simp [outstanding, sndState, withPrefix, withPrefixAux, SndState.init] at hout
  case karn_sync =>
    exact fun _ =>
        ⟨(fun h => by rw [hr'_karn] at h; cases h),
         (fun _ _ _ _ _ _ _ _ _ _ y h1 h2 _ => by rw [hr'_una] at h1; rw [hr'_max] at h2; omega)⟩
  case sent_before =>
    exact fun _ y h1 h2 => by rw [hr'_sbl] at h2; simp at h2; omega
  case written_eq =>
    exact fun _ => by
        rw [hinc_log]
        simp [uc, written, sendStream, sentNew, prefixes, prefixesAux, textStart, hr'_iss, hr'_una, hr'_max, hr'_sbl]
  case send_buf_bytes =>
    exact fun _ => by
        rw [hinc_log]
        simp [uc, sendStream, textStart, hr'_sfin, hr'_iss, hr'_una, hr'_sbl]
  case recv_buf_bytes =>
    exact fun _ hns => False.elim (hns hr'_st)
  case recv_early_bytes =>
    exact fun _ hns => False.elim (hns hr'_st)
  case early_above_next =>
    exact fun _ r hr => by rw [hr'_el] at hr; simp [TcpLayerSackInv.boardOf] at hr
  case kept_fin_backed =>
    exact fun _ queued => by
        have empty : keptPeerFin row' = none := (keptPeerFin_none_iff row').mpr (by
          rintro ⟨_, lower, upper⟩
          rw [hr'_rnxt] at lower
          rw [hr'_redg] at upper
          omega)
        rw [empty] at queued
        cases queued
  case rx_urgent_floor =>
    exact fun _ hns => False.elim (hns hr'_st)
  case crossing_offers =>
    exact fun _ _ hcr => by rw [hinc_proto] at hcr; exact absurd hcr (by decide)
  case early_fin_below_edge =>
    exact fun _ _ => Or.inl
        (TcpLayerTopHandshakeOpenMtu.open_active_mtu_no_early_fin _ _ _ _ hoa)
  case syn_unacked_syn_acks =>
    exact fun _ _ _ _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
  case syn_ack_ts_stamps =>
    exact TcpLayerTopInv.syn_ack_ts_stamps_of_nil (by rw [hinc_proto]; rfl)
  case syn_sent_edge =>
    exact fun _ => ⟨hr'_rnxt, hr'_redg.trans hr'_rnxt.symm⟩
  case syn_ack_ts_offer =>
    exact syn_ack_ts_offer_of_peer_none (by rw [hinc_proto]; rfl)
  case unacked_rx_le =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc_proto]; exact unackedRxLe_nil _ _ _ _
  case stream_closed =>
    exact StreamClosed.of_noCongEntries (by rw [hinc_log]; simp) (by rw [hinc_log]; simp)
  case passive_binding_sync =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    have hli : listens inc.log = false := by
      simp only [listens, hinc_log, lastCall]; rfl
    exact ⟨fun ht => absurd (hli.symm.trans ht) (by decide),
      fun _ => TcpLayerTopHandshakeOpenMtu.open_active_mtu_listener_none _ _ _ _ hoa⟩
  case release_orphaned =>
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    refine ⟨fun given => ?_, (TcpLayerTopHandshakeOpenMtu.open_active_mtu_unended hoa).1⟩
    rw [show releasedIn inc.log = false by simp [releasedIn, hinc_log, uc]] at given
    cases given
  case early_last_newest =>
    exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [hr'_el]; rfl)
  case ka_owed_rxs_due =>
    exact fun _ _ _ _ r hr => by
      rw [hinc_proto] at hr
      simp [rxs] at hr
  case invalid_ack_sync =>
    intro _ rb k
    rw [hinc_proto, TcpProtoSpec.invalidAckAt_nil]
    exact TcpLayerTopHandshakeOpenMtu.open_active_mtu_invalid_ack_at _ _ _ _ hoa

end TcpLayerTopHandshakeOpen
