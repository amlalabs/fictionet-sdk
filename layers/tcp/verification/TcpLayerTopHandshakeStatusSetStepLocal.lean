import TcpLayerTopHandshakeRowSpecs
import TcpLayerTopTimersTickCalmMask
import TcpLayerUser
import TcpLayerTopHandshakeUserTrace
import TcpLayerTopHandshakeHostLog
import RfcFormTcpUniq
import TcpLayerTopTimersTickSlot
import TcpLayerTopCloseLog
import TcpLayerTopDataRelOnTime
import TcpLayerTopDataUserHelpers
import TcpLayerTopHandshakeStatusSetObservers
import TcpLayerTopHandshakeStatusSetTimes
import TcpLayerTopHandshakeStatusSetRowStep

/-! # TcpLayerTopHandshakeStatusSet: the TcpTopRel step for implementation-local Set calls -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow (refresh_cold_mask_spec)

/-! ## `TcpTopRel` stepper for implementation-local `Set` calls (`CallsEv.localSetting`) -/

/-- An implementation-local setting adds no host event, moves no reset and
queues or pulls no report. -/
private theorem neutral_localSetting (t : Nat) (nm : Nat) :
    TcpLayerTopCloseLog.Neutral (.localSetting t nm) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => nomatch h⟩

theorem step_local_setting {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (row row' : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s nm.row row)
    (_hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = nm.row then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hwf : SettingWf { row with now := row'.now } row' setting)
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (hask : tcpSettingAsk setting = .setLocal)
    (hlocal_eq :
      row'.nagle = row.nagle ∧ row'.settings.algorithm = row.settings.algorithm ∧
      row'.settings.r2_ms = row.settings.r2_ms ∧ row'.user_timeout_ms = row.user_timeout_ms ∧
      row'.keep_alive_ms = row.keep_alive_ms ∧ row'.settings.reports = row.settings.reports ∧
      row'.tos = row.tos ∧ row'.hop_limit = row.hop_limit ∧
      row'.idle = row.idle ∧ row'.last_heard = row.last_heard ∧
      row'.keep_alive_from = row.keep_alive_from ∧ row'.outstanding_since = row.outstanding_since ∧
      row'.probes_unanswered = row.probes_unanswered ∧ row'.retrans.r1_advised = row.retrans.r1_advised)
    (hr2_syn : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (hreads_eq : row'.settings.offer_timestamps = row.settings.offer_timestamps ∧
      row'.settings.challenge_limit = row.settings.challenge_limit ∧
      row'.settings.challenge_interval_ms = row.settings.challenge_interval_ms) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
    let xs : List LayerEv := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))]
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
  let xs : List LayerEv := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))]
  have hpres := hwf.preserves
  have htw_far : row'.tw_at_far = row.tw_at_far := hpres.tw_at_far
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  obtain ⟨hnagle, hcubic, hr2, hut, hka, hrep_en, htos, hhl, hidle_eq, hlh_eq, hkaf_eq, hos_eq, hpr_eq, hr1_eq⟩ := hlocal_eq
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hthl : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> simp [owedFrom, HostCalls.owedStep, ev]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> simp [pendingReportsFrom, HostCalls.reportsStep, ev]
  have hAllow' : r.Allowed (l ++ [ev]) := by
    obtain ⟨h1, h2, h3, _, hicmp, _⟩ := hRel.kept.allowed
    refine ⟨by rwa [hthl], by rwa [howed_eq], by rwa [hrep_eq], hnd', ?_, ?_⟩
    · exact unmatchedIcmpOk_append hicmp (by
        intro x hx ti error
        rw [List.mem_singleton] at hx
        subst x
        exact fun eq => nomatch eq)
    · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, xs, CallsEv.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, xs, CallsEv.above, tookAbove, tcpReading, hask]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simp only [ev, xs, ups, CallsEv.up, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [ev, xs, downs, CallsEv.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (nm.row = j ∧ row' = rj) ∨ (j ≠ nm.row ∧ SlotSome mem s j rj) := by
    intro j rj
    constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hji : j = nm.row
      · subst hji; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hji, ↓reduceIte] at hr; exact Or.inr ⟨hji, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, hi, _⟩ := hslot
        exact ⟨n, hcnt_eq.trans hn, hi, by rw [hrow_eq nm.row]; simp⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_id_eq : slotRecordId nm.row row' = slotRecordId nm.row row := by
    simp [slotRecordId, hpres.generation]
  have hrow'_pend : rowPendingReports row' = rowPendingReports row := by
    simp [rowPendingReports, hpres.reports_close, hpres.reports_urgent, hwf.reports_urg_rem,
      hpres.reports_icmp, hpres.reports_r1, hpres.reports_abandoned]
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hwf_i := hrows.slot_wf nm.row row hslot
  have hrm_row'_mpr : ∀ inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId nm.row row') row' inc := by
    intro inc hm0
    rw [hslot_id_eq]
    have hst_eq : row'.state = row.state := hpres.state
    exact rowMatchesInc_of_toHostLog_eq hthl
      { hm0 with
        sent_le_now := fun t0 ht0 => by
          rw [hm0.sent_le_now t0 (Nat.le_trans hnow_ge ht0), hm0.sent_le_now row'.now.val hnow_ge]
        crossing_offers := crossingOffers_of_same hm0.crossing_offers hst_eq (by rw [hpres.agreed])
          rfl rfl rfl rfl rfl
        pair_eq := fun hft => by rw [hpres.ends]; exact hm0.pair_eq (hst_eq ▸ hft)
        phase_eq := by rw [hm0.phase_eq]; simp [rowPhase, hst_eq, hpres.send]
        listening_eq := by rw [hm0.listening_eq, hst_eq]
        listen_sync := fun hl => by
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm0.listen_sync (hst_eq ▸ hl)
          exact ⟨a1, a2, a3, by rw [hpres.bound, hpres.ends]; exact a4, by rw [hpres.bound]; exact a5, a6⟩
        syn_sent_syns := fun hss s0 hs0 => by
          by_cases hmx : row'.send.max = row'.send.iss
          · have hnil := (hm0.unsent_syn_no_syns (by rw [← hst_eq, hss]; trivial) (by rw [← hpres.send, hmx])).1
            rw [hnil] at hs0; cases hs0
          · have beforeWf := (hrows.slot_wf nm.row row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              (by simp [HasFourTuple, ← hst_eq, hss])
            have ordered : row'.send.iss.val ≤ row'.send.max.val := by
              rw [hpres.send]
              exact Nat.le_trans beforeWf.2.1 (Nat.le_trans beforeWf.2.2.1 beforeWf.2.2.2.1)
            have sent : row'.send.iss < row'.send.max := by
              change row'.send.iss.val < row'.send.max.val
              have unequal : row'.send.iss.val ≠ row'.send.max.val :=
                fun equal => hmx (UScalar.eq_of_val_eq equal.symm)
              omega
            obtain ⟨hot, hecn⟩ := hwf.syn_opts_ok
              ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inl ⟨hss, sent⟩))
            rw [hpres.agreed, hot, hecn, hpres.recv_buffer]
            exact hm0.syn_sent_syns (hst_eq ▸ hss) s0 hs0
        syn_recv_passive := fun hsr => by
          rw [hpres.opened, hpres.reopen]; exact hm0.syn_recv_passive (hst_eq ▸ hsr)
        syn_recv_reopened := fun hsr hre => by
          rw [hpres.reopen]; exact hm0.syn_recv_reopened (hst_eq ▸ hsr) hre
        syn_recv_not_resumed := fun hsr => hm0.syn_recv_not_resumed (hst_eq ▸ hsr)
        syn_recv_crossing_offer := by
          have hcross := congrArg conn.SendCold.crossing hpres.send_cold
          change row'.send_cold.crossing = row.send_cold.crossing at hcross
          intro hsr hcr
          have hoff := (hwf.syn_opts_ok
            ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inr ⟨hsr, hcr⟩))).1
          exact TcpLayerTopInv.synRecvCrossingOffer_of_same hm0.syn_recv_crossing_offer hst_eq hcross
            hoff rfl hsr hcr
        syn_recv_listen_carried := fun hsr hop hftw => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
            hm0.syn_recv_listen_carried (hst_eq ▸ hsr) (hpres.opened ▸ hop) (hpres.reopen ▸ hftw)
          exact ⟨a1, a2, a3, a4, by rw [hpres.bound, hpres.ends]; exact a5,
            fun e he => by rw [hpres.bound]; exact a6 e he,
            fun Secret cfgOf secret net0 a0 timestamps hv0 hloc =>
              a7 Secret cfgOf secret net0 a0 timestamps hv0 (fun a ha => hloc a (by rw [hpres.bound]; exact ha))⟩
        agreed_scaling_sync := fun hft hns => by
          rw [hpres.agreed]; exact hm0.agreed_scaling_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        agreed_sack_sync := fun hft hns htw => by
          rw [hpres.agreed]; exact hm0.agreed_sack_sync (hst_eq ▸ hft) (hst_eq ▸ hns) (hst_eq ▸ htw)
        repair_sack_sync := fun hft => by
          rw [hpres.congestion, hpres.agreed]
          exact hm0.repair_sack_sync (hst_eq ▸ hft)
        live_sync := fun hft => ⟨(hm0.live_sync (hst_eq ▸ hft)).1, fun hss => (hm0.live_sync (hst_eq ▸ hft)).2 (hst_eq ▸ hss)⟩
        state_sync := fun hft => by rw [hst_eq]; exact hm0.state_sync (hst_eq ▸ hft)
        fin_called_iff := fun hft => by rw [hpres.send]; exact hm0.fin_called_iff (hst_eq ▸ hft)
        fin_in_closing := fun hcl => by rw [hpres.send]; exact hm0.fin_in_closing (hst_eq ▸ hcl)
        fin_sent_iff := fun hft => by rw [hpres.send]; exact hm0.fin_sent_iff (hst_eq ▸ hft)
        snd_sync := fun hft hlt => by
          rw [hpres.send, hst_eq, hpres.recv]; exact hm0.snd_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
        unsent_syn_no_syns := fun hft heq => by
          rw [hpres.send, hpres.recv]; exact hm0.unsent_syn_no_syns (hst_eq ▸ hft) (hpres.send ▸ heq)
        rcv_sync := fun hft hns => by
          simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using
            hm0.rcv_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        rx_ack_window_sync := fun hft => by rw [hwf.has_rx_ack, hwf.last_rx_ack]; exact hm0.rx_ack_window_sync (hst_eq ▸ hft)
        rx_urgent_sync := fun hft hns hrf => by
          rw [hpres.recv, hpres.recv_cold]; exact hm0.rx_urgent_sync (hst_eq ▸ hft) (hst_eq ▸ hns) (hpres.recv ▸ hrf)
        early_above_next := fun hft => by rw [hpres.recv, hpres.early]; exact hm0.early_above_next (hst_eq ▸ hft)
        kept_fin_backed := fun hft => by
          simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using
            hm0.kept_fin_backed (hst_eq ▸ hft)
        rx_urgent_floor := fun hft hns hrf => by
          rw [hpres.recv, hpres.recv_cold]; exact hm0.rx_urgent_floor (hst_eq ▸ hft) (hst_eq ▸ hns) (hpres.recv ▸ hrf)
        agreed_sync := fun hft hns => by rw [hpres.agreed, hpres.ends]; exact hm0.agreed_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        ts_sync := fun hft hon => by
          obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hm0.ts_sync (hst_eq ▸ hft) (hpres.agreed ▸ hon)
          refine ⟨by rw [hst_eq]; exact t1, by rw [send_cold_fields hpres]; exact t2,
            by rw [send_cold_fields hpres]; exact Nat.le_trans t3 hnow_ge, t4,
            by rw [send_cold_fields hpres]; exact t5, by rw [send_cold_fields hpres]; exact t6, fun tc htc => ?_⟩
          obtain ⟨u1, u2, u3, u4, u5, u6⟩ := t7 tc htc
          exact ⟨by rw [hpres.ts_recent]; exact u1, by rw [hpres.last_ack_sent]; exact u2,
            by rw [hpres.recv_cold]; exact u3, fun hvf => by
              have preserved : row'.recv_cold = row.recv_cold := hpres.recv_cold
              rw [preserved]
              exact Nat.le_trans (u4 hvf) (Nat.sub_le_sub_right hnow_ge _),
            by rw [hpres.last_ack_sent, hpres.recv]; exact u5, by rw [hpres.last_ack_sent, hpres.recv]; exact u6⟩
        settings_sync := by
          simpa only [hnagle, hcubic, hr2, hut, hka, hrep_en, htos, hhl, hpres.opened] using hm0.settings_sync
        cubic_sync := fun four notTimeWait active => by
          obtain ⟨epoch, algorithm⟩ := hpres.active_cubic active
          rw [epoch] at active
          rw [epoch, algorithm, hpres.congestion, hpres.send]
          exact hm0.cubic_sync (hst_eq ▸ four) (hst_eq ▸ notTimeWait) active
        cong_sync := fun hft hest => by
          unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory rowRepairHistory
          rw [send_cold_fields hpres]
          simpa only [rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory, rowRepairHistory,
            hpres.congestion, hpres.agreed, hpres.ends, hpres.send, hst_eq,
            hwf.has_rx_ack, hwf.last_rx_ack] using hm0.cong_sync (hst_eq ▸ hft) hest
        ecn_sync := fun hft => by
          simpa only [hpres.agreed, hwf.ecn_ece, hwf.ecn_cwr, hpres.send, hwf.ecn_red, hst_eq,
            hwf.ecn_th, hpres.timer_retx] using hm0.ecn_sync (hst_eq ▸ hft)
        owed_sync := fun hft r hr => by
          rw [hpres.ack_owed, hpres.recv, hpres.send]; exact hm0.owed_sync (hst_eq ▸ hft) r hr
        receive_mss_ok := fun hft => by rw [hpres.agreed]; exact hm0.receive_mss_ok (hst_eq ▸ hft)
        early_fin_below_edge := fun hft hrf => by
          simpa only [hpres.recv, hpres.recv_cold, hst_eq] using
            hm0.early_fin_below_edge (hst_eq ▸ hft) (hpres.recv ▸ hrf)
        syn_sent_edge := fun hss => by
          rw [hpres.recv]; exact hm0.syn_sent_edge (hst_eq ▸ hss)
        syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_same hm0 hst_eq (by rw [hpres.agreed]) rfl
        syn_unacked_fin_sent := fun hft huna hfw => by
          rw [hpres.send]
          exact hm0.syn_unacked_fin_sent (hst_eq ▸ hft) (hpres.send ▸ huna) (hst_eq ▸ hfw)
        syn_unacked_syn_acks := fun hft huna hns hnc => by
          rw [hpres.agreed]; exact hm0.syn_unacked_syn_acks (hst_eq ▸ hft) (hpres.send ▸ huna) (hst_eq ▸ hns) hnc
        syn_ack_ts_offer := syn_ack_ts_offer_of_append hm0 hst_eq (by rw [hpres.agreed]) (by rw [hpres.send])
          (by rw [hpres.send]) rfl rfl ⟨[], by simp⟩
        stream_closed := hm0.stream_closed
        unacked_rx_le := unackedRxLe_congr hm0.unacked_rx_le hst_eq (by rw [hpres.recv]) (by rw [hpres.recv]) rfl rfl
        syn_unacked_no_text := fun hft huna hfw => by
          rw [hpres.send_buffer]
          exact hm0.syn_unacked_no_text (hst_eq ▸ hft) (hpres.send ▸ huna) (hst_eq ▸ hfw)
        syn_ack_peer_sync := fun hft hst huna => by
          rw [hpres.recv]; exact hm0.syn_ack_peer_sync (hst_eq ▸ hft) (hst_eq ▸ hst) (hpres.send ▸ huna)
        ecn_setup_syn_ack := fun hft hecn huna =>
          hm0.ecn_setup_syn_ack (hst_eq ▸ hft) (hpres.agreed ▸ hecn) (hpres.send ▸ huna)
        urgent_sync := fun hft => by
          rw [send_cold_fields hpres, hpres.send]
          exact hm0.urgent_sync (hst_eq ▸ hft)
        alive_sync := fun hft => by
          simpa only [hst_eq, hpr_eq, hidle_eq, hlh_eq, hkaf_eq, hpres.send, hwf.probe_ans_eq,
            hpres.last_keep_alive] using hm0.alive_sync (hst_eq ▸ hft)
        ack_owed_read := fun hft hns hao => by
          rw [hpres.ack_owed] at hao
          exact hm0.ack_owed_read (hst_eq ▸ hft) (hst_eq ▸ hns) hao
        ack_allowance_sync := fun hft hns => by
          dsimp only [OfferOpens]
          rw [hpres.recv, hpres.ack_owed, hpres.agreed, hpres.recv_buffer]; exact hm0.ack_allowance_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        ack_timer_unacked := fun hft hns hne => by
          have hack : row'.timers.ack = row.timers.ack := hpres.timer_ack
          have hrecv : row'.recv = row.recv := hpres.recv
          rw [hrecv]
          exact hm0.ack_timer_unacked (hst_eq ▸ hft) (hst_eq ▸ hns) (by rwa [hack] at hne)
        syn_probe_unanswered := fun hft huna => by
          rw [hwf.probe_ans_eq]
          rw [hpres.send] at huna
          exact hm0.syn_probe_unanswered (hst_eq ▸ hft) huna
        tw_una_max := fun htw => by
          rw [hpres.send]
          exact hm0.tw_una_max (by rw [← hst_eq]; exact htw)
        tw_probe_clear := fun htw => hwf.probe_clear (hm0.tw_probe_clear (hst_eq ▸ htw))
        tw_retransmit_clear := fun htw => by
          rw [hpres.timer_retx]; exact hm0.tw_retransmit_clear (hst_eq ▸ htw)
        settings_reads := by
          obtain ⟨o, li, iv⟩ := hm0.settings_reads
          rw [hreads_eq.1, hreads_eq.2.1, hreads_eq.2.2]
          exact ⟨o, li, iv⟩
        probe_at_sync := TcpLayerTopFrame.probeAt_keep hm0.probe_at_sync hst_eq hpres.retrans_probe_at
          (by rw [hpres.send]) (le_of_eq (by rw [hpres.send])) id
        retrans_sync := fun hft hlt => by
          simpa only [hpres.send, hpres.retrans_una, hidle_eq, hos_eq, hwf.retrans_probe, hr1_eq] using
            hm0.retrans_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
        rto_sync := fun hft => by rw [hpres.rtt]; exact hm0.rto_sync (hst_eq ▸ hft)
        retrans_timer_ge_lastSend := fun hft hne hlt => by
          rw [hpres.timer_retx, hpres.send]
          exact hm0.retrans_timer_ge_lastSend (hst_eq ▸ hft) (hpres.timer_retx ▸ hne) (hpres.send ▸ hlt)
        last_send_rto := fun hft => hm0.last_send_rto (hst_eq ▸ hft)
        karn_sync := fun hft => by
          simpa only [hwf.karn_eq, hpres.send, hpres.agreed] using hm0.karn_sync (hst_eq ▸ hft)
        sent_before := fun hft => by rw [textStart, hpres.send, hpres.send_buffer]; exact hm0.sent_before (hst_eq ▸ hft)
        written_eq := fun hft => by rw [textStart, hpres.send, hpres.send_buffer]; exact hm0.written_eq (hst_eq ▸ hft)
        send_buf_bytes := fun hft => by rw [textStart, hpres.send, hpres.send_buffer]; exact hm0.send_buf_bytes (hst_eq ▸ hft)
        recv_buf_bytes := fun hft hns => by
          rw [hpres.recv, hpres.recv_cold, hpres.recv_buffer]; exact hm0.recv_buf_bytes (hst_eq ▸ hft) (hst_eq ▸ hns)
        recv_early_bytes := fun hft hns => by
          rw [hpres.recv, hpres.recv_buffer, hpres.early]; exact hm0.recv_early_bytes (hst_eq ▸ hft) (hst_eq ▸ hns) }
  have hrow_inc_unique : ∀ c0, (cs (slotRecordId nm.row row)).getLast? = some c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row row) row c0 := by
    intro c0 hlast
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      obtain ⟨-, inc0, hl0, hm0, -⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
      rw [hl0] at hlast; obtain rfl := Option.some.inj hlast; exact hm0
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst]) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc0, hl0, hm0, -⟩
      rw [hl0] at hlast; obtain rfl := Option.some.inj hlast; exact hm0
  have hneu : TcpLayerTopCloseLog.Neutral ev := neutral_localSetting t (tcpNameId nm)
  have hnd : ∀ t0 nm0, ev ≠ CallsEv.deferred t0 nm0 := by
    intro t0 nm0 h
    change CallsEv.localSetting t (tcpNameId nm) = CallsEv.deferred t0 nm0 at h
    cases h
  have hlat_le : r.latest l ≤ r.latest (l ++ [ev]) := by
    rw [hlat_eq]; exact hle_lat
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := hthl.symm ▸ hRel.no_wire_close
        no_rtt_cleared := hthl.symm ▸ hRel.no_rtt_cleared
        open_first := hthl.symm ▸ hRel.open_first
        clock_inv :=
          { key_eq := hf_k.trans hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff]
            host_time_le := fun e he' ta hta => by
              rw [hthl] at he'; rw [hf_clk]
              exact Nat.le_trans (hRel.clock_inv.host_time_le e he' ta hta) hclk_le
            owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
            owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn hpos => by
              rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hpos
            deferred_clock := fun hne => by
              rw [hf_da, hf_clk]
              exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
            row_now_le := fun j rj hsj => by
              rw [hf_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hnow_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
            row_ecn_hold_clock := fun j rj hsj => by
              rw [hf_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact (hRel.clock_inv.row_ecn_hold_clock nm.row row hslot).of_frame hpres.state
                  (fun h => hpres.ecn_hold.symm.trans h) hpres.timer_retx hclk_le
              · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
            row_fresh_isn := fun j rj hsj => by
              rw [hf_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact (hRel.clock_inv.row_fresh_isn nm.row row hslot).of_frame (fun f => (congrArg conn.ReopenState.from_tw hpres.reopen).symm.trans f)
                  hpres.isn hpres.state hpres.send hpres.ends hpres.isn_chosen_at hclk_le
              · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le }
        host_queue :=
          { owed_match := by
              rw [howed_eq]
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, h1, by rw [hf_ol]; exact h2,
                fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
              · intro n entry hmem
                obtain ⟨j, rj, ends, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
                by_cases hji : j = nm.row
                · subst hji
                  obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                  rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                  exact ⟨nm.row, row', ends, sq, tos, hop, tsp, tsv, tse, (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                    by rwa [hslot_id_eq], by rw [hpres.reset]; exact hrst, hm⟩
                · exact ⟨j, rj, ends, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrst, hm⟩
              · intro j rj ends sq tos hop tsp tsv tse hsj hrst
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hslot_id_eq]; exact h6 nm.row row ends sq tos hop tsp tsv tse hslot (by rwa [← hpres.reset])
                · exact h6 j rj ends sq tos hop tsp tsv tse hsj hrst
            deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
              rw [hf_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨nm.row, row, hslot, by rwa [← hpres.state], by rwa [← hpres.cold_deferred]⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hslot_id_eq]
                exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged nm.row row hslot
                  (by rwa [← hpres.state]) (by rwa [← hpres.cold_deferred]))
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_tw_live := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact TcpLayerTopInv.DeferredTwLive.frame (hRel.host_queue.deferred_tw_live nm.row row hslot
                  (by rwa [← hpres.state]) (by rwa [← hpres.cold_deferred])) hpres.state hpres.timer_tw hpres.tw_at_far
              · deferred_tw (hRel.host_queue.deferred_tw_live j rj hsj hne hcd)
            deferred_owed_imp := fun hne => by
              rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
            deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.reports_pending]
                exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) nm.row row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.retrans_neg]
                exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) nm.row row hslot
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) j rj hsj
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, h1, hnd_p, ?_, ?_⟩
              · intro j rj hsj
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hpres.reports_pending, hrow'_pend]; exact h2 nm.row row hslot
                · exact h2 j rj hsj
              · intro n rep
                rw [h3 n rep]
                constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  by_cases hji : j = nm.row
                  · subst hji
                    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                    exact ⟨nm.row, row', (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                      by rwa [hslot_id_eq], by rwa [hrow'_pend]⟩
                  · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · rw [hslot_id_eq] at hid; rw [hrow'_pend] at hrp
                    exact ⟨nm.row, row, hslot, hid, hrp⟩
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ?_ }
    have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs (l ++ [ev]) j rj c0 →
        (nm.row = j ∧ row' = rj ∧ ActiveRowInc mem laws s cs l nm.row row c0) ∨
        (j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j rj c0) := by
      rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
      rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
      · rw [hslot_id_eq] at hlast
        exact Or.inl ⟨rfl, rfl, hslot, hpres.state ▸ hne, hlast, hrow_inc_unique c0 hlast⟩
      · exact Or.inr ⟨hji, hsj, hne, hlast,
          rowMatchesInc_of_toHostLog_eq hthl.symm hrm0⟩
    refine ⟨cs, by rw [hthl]; exact hreads, ?_, ?_, ?_⟩
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hthl] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.generation]; exact hrows.gen_mono nm.row row g hslot hmem
            · exact hrows.gen_mono j rj g hsj hmem
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.cold_mask_sound
            · exact hrows.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.reset]; exact hrows.live_no_reset nm.row row hslot (by rw [← hpres.state]; exact hne)
            · exact hrows.live_no_reset j rj hsj hne
          live_no_close_report := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.reports_close]; exact hrows.live_no_close_report nm.row row hslot (by rw [← hpres.state]; exact hne)
            · exact hrows.live_no_close_report j rj hsj hne
          est_fin_none := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.state, hpres.send]; exact hrows.est_fin_none nm.row row hslot
            · exact hrows.est_fin_none j rj hsj
          est_recv_fin := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.state, hpres.recv]; exact hrows.est_recv_fin nm.row row hslot
            · exact hrows.est_recv_fin j rj hsj
          rx_shift_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.recv_buffer]; exact hrows.rx_shift_eq nm.row row hslot
            · exact hrows.rx_shift_eq j rj hsj
          retrans_limits_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hwf_ret := hrows.retrans_limits_wf nm.row row hslot
              exact hr2_syn.trans hwf_ret
            · exact hrows.retrans_limits_wf j rj hsj
          syn_una_iss_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.state, hpres.send]; exact hrows.syn_una_iss_sync nm.row row hslot (hpres.state ▸ hft)
            · exact hrows.syn_una_iss_sync j rj hsj hft
          ts_offset_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [send_cold_fields hpres, hpres.ends]; exact hrows.ts_offset_sync nm.row row hslot (hpres.state ▸ hft)
            · exact hrows.ts_offset_sync j rj hsj hft
          receive_shift_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.agreed, hpres.state]; exact hrows.receive_shift_sync nm.row row hslot (hpres.state ▸ hft)
            · exact hrows.receive_shift_sync j rj hsj hft
          pre_sync_clean := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.state, hpres.send, hpres.recv, hpres.agreed, hpres.recv_buffer, hpres.early]; exact hrows.pre_sync_clean nm.row row hslot
            · exact hrows.pre_sync_clean j rj hsj
          send_max_le_buf := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [textStart, hpres.send, hpres.send_buffer]; exact hrows.send_max_le_buf nm.row row hslot (hpres.state ▸ hft)
            · exact hrows.send_max_le_buf j rj hsj hft
          reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
            rw [hthl] at hn
            exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
          all_syns_ws := fun n hn c0 hc0 hnc => by
            rw [hthl] at hn
            exact hrows.all_syns_ws n hn c0 hc0 hnc
          listen_start_clean := fun n hn c0 hc0 hns => by
            rw [hthl] at hn
            exact hrows.listen_start_clean n hn c0 hc0 hns
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hst_eq : row'.state = row.state := hpres.state
              exact ⟨by rw [hpres.recv_buffer]; exact hwf_i.1,
                by rw [hpres.send_buffer]; exact hwf_i.2.1,
                by rw [hpres.recv_buffer]; exact hwf_i.2.2.1,
                by rw [hpres.send_buffer]; exact hwf_i.2.2.2.1,
                by rw [hpres.early]; exact hwf_i.2.2.2.2.1,
                by rw [hpres.sacked]; exact hwf_i.2.2.2.2.2.1,
                by simp only [TcpLayerSackInv.SackBoardInv, hpres.sacked, hpres.send]; exact hwf_i.2.2.2.2.2.2.1,
                by rw [hpres.recv, hpres.recv_buffer, hpres.early]; exact hwf_i.2.2.2.2.2.2.2.1,
                hwf.ack_delay_le, hwf.challenge_le, hwf.keep_alive_ms, hwf.user_timeout_ms, hwf.idle_off_iff,
                fun hcl => absurd (hst_eq ▸ hcl) hne_cl,
                fun hlis => by
                  obtain ⟨-, c0, hlast, hm, hgp⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hst_eq ▸ hlis)
                  exact ⟨hwf.listen_wake hlis, c0, by rw [hslot_id_eq]; exact hlast,
                    hrm_row'_mpr c0 hm, by rw [hpres.generation]; exact hgp⟩,
                fun hft => by
                  rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hst_eq ▸ hft) with
                    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                     a16, a17, a18, a19, a20, _, a22, _, _, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                  have htm := hwf.idle_times_le hft
                  exact ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2,
                    by rw [hpres.send]; exact a3, by rw [hpres.send]; exact a4,
                    by rw [hpres.send]; exact a5, by rw [hpres.send, sendEnd_congr hpres.send hpres.send_buffer, isnRoom_congr hpres.isn]; exact a6,
                    by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8,
                    by rw [hpres.agreed]; exact a9, by rw [hpres.agreed]; exact a10,
                    by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
                    by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14,
                    by rw [hpres.recv, hpres.agreed]; exact a15, by rw [hpres.recv]; exact a16,
                    by rw [hpres.rtt_config]; exact a17, by rw [hpres.rtt]; exact a18,
                    by rw [hpres.rtt]; exact a19, by rw [hpres.rtt]; exact a20,
                    htm.1, by rw [hpres.retrans_una]; exact Nat.le_trans a22 hnow_ge, htm.2.1, htm.2.2,
                    by simp only [TxChecksumAndMtuOk, hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]; exact a25,
                    by simp only [CongestionWf, hpres.congestion]; exact a26,
                    by simp only [textStart, hpres.send, hpres.send_buffer]; exact a27,
                    by rw [hpres.recv, hpres.recv_buffer]; exact a28,
                    by rw [hwf.retrans_probe]; exact a29.imp id (fun hle => Nat.le_trans hle hnow_ge),
                    c0, by rw [hslot_id_eq]; exact hlast, hrm_row'_mpr c0 hm,
                    by rw [hpres.generation]; exact hgp⟩⟩
            · have hwf_j := hrows.slot_wf j rj hsj
              exact ⟨hwf_j.1, hwf_j.2.1, hwf_j.2.2.1, hwf_j.2.2.2.1, hwf_j.2.2.2.2.1, hwf_j.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                fun hlis => by
                  obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
                  exact ⟨hw, c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩,
                fun hft => by
                  rcases hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                    c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩⟩
          closed_inc_ended := fun n hn c0 hc0 hnot_own => by
            rw [hthl] at hn
            have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
              rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
              by_cases hji : j = nm.row
              · subst hji
                obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                subst hid
                exact hnot_own ⟨nm.row, row', (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                  by rw [hpres.state]; exact hne_j, hslot_id_eq, by rw [← hslot_id_eq]; exact hrm_row'_mpr c0 hm_j⟩
              · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hne_j, hid,
                  rowMatchesInc_of_toHostLog_eq hthl hm_j⟩
            obtain ⟨he, ⟨net0, hnet0, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩, hack⟩ :=
              hrows.closed_inc_ended n hn c0 hc0 hnot_own_old
            exact ⟨he, ⟨net0, hnet0, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩,
              fun hpost =>
                let ⟨had, hfa⟩ := hack (TcpLayerTopCloseLog.recoverable_drop_neutral
                  config.receive_bytes key hneu hnd hlat_le hpost)
                ⟨ackDeadlinesOkCalls_append_left had, finishedAckOkCalls_append_left hfa⟩⟩
          unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · exact absurd rfl hne
              · rw [hpres.ends]; exact hrows.unique_tcb nm.row j2 row r2 hne hslot hs2 (hpres.state ▸ hft1) hft2
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · rw [hpres.ends]; exact hrows.unique_tcb j1 nm.row r1 row hne hs1 hslot hft1 (hpres.state ▸ hft2)
              · exact hrows.unique_tcb j1 j2 r1 r2 hne hs1 hs2 hft1 hft2
          unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
            rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · exact absurd rfl hne
              · rw [hpres.bound]; exact hrows.unique_listen nm.row j2 row r2 hne hslot hs2 (hpres.state ▸ hl1) hl2 (hpres.ends ▸ hp)
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · rw [hpres.bound]; exact hrows.unique_listen j1 nm.row r1 row hne hs1 hslot hl1 (hpres.state ▸ hl2) (hpres.ends ▸ hp)
              · exact hrows.unique_listen j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp
          reopen_saved_sync := fun j rj c0 ha hftw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨h1, h2, h3, pre, prev, hSaved, hcs_eq, hrest, hrestSeat⟩ :=
                hrows.reopen_saved_sync nm.row row c0 ha0 (hpres.reopen ▸ hftw)
              refine ⟨by simpa only [hpres.state] using h1, h2, h3, pre, prev,
                by simpa only [hpres.reopen] using hSaved,
                by rw [hslot_id_eq]; exact hcs_eq, ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs hrestSeat hpres.send hpres.reopen hpres.isn⟩
              have oldBody : TcpLayerTopTimersTickSlot.ReopenBody config key c0 prev
                  h3 row.settings row.reopen.prev_max row.ends
                  ((bufLaw laws).view row.recv_buffer.storage).length row.now.val := hrest
              have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono oldBody hnow_ge
              have matched : SettingsMatch (entries c0.log) row' := by
                obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, _⟩ :=
                  (hrm_row'_mpr c0 ha0.2.2.2).settings_sync
                exact ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩
              change TcpLayerTopTimersTickSlot.ReopenBody config key c0 prev
                h3 row'.settings row'.reopen.prev_max row'.ends
                ((bufLaw laws).view row'.recv_buffer.storage).length row'.now.val
              rw [hpres.reopen, hpres.recv_buffer, hpres.ends]
              exact reopenBody_latest_settings retimed rfl matched
                hwf.keep_alive_ms hwf.user_timeout_ms
            · exact hrows.reopen_saved_sync j rj c0 ha0 hftw }
    · refine
        { rto_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.rto_floor nm.row row c0 ha0 (by rwa [← hpres.timer_retx])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_retx, hpres.rtt]; exact hfl⟩
            · exact hnb.rto_floor j rj c0 ha0 hne
          persist_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.persist_floor nm.row row c0 ha0 (by rwa [← hpres.timer_persist])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_persist]; exact hfl⟩
            · exact hnb.persist_floor j rj c0 ha0 hne
          persist_at_una := fun j rj c0 ha => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · unfold PersistWake
              rw [hpres.send, hpres.agreed, hpres.timer_persist]
              exact (hnb.persist_at_una nm.row row c0 ha0).clock_mono hclk_le
            · exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha htw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rw [hpres.timer_tw, htw_far]; exact hnb.time_wait_exact nm.row row c0 ha0 (hpres.state ▸ htw)
            · exact hnb.time_wait_exact j rj c0 ha0 htw
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.timer_tw, htw_far]; exact hnb.time_wait_only nm.row row hslot (hpres.state ▸ hne)
            · exact hnb.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.ut_valid hne
            · exact hnb.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.idle_pos_elig hne
            · exact hnb.idle_positive_and_eligible j rj hsj hne
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.idle_deadlines
            · exact hnb.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.rtt_config]; exact hnb.rtt_min_floor nm.row row hslot
            · exact hnb.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hw0 := hnb.timers_wake_eq nm.row row hslot
              have hw_set := hpres.timers_settled (by
                simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw0)
              simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw_set
            · exact hnb.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.owed_conn_replies nm.row row c0 ha0 hne with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.owed_conn_replies j rj c0 ha0 hne
          active_open_syn_due := fun j rj c0 ha hss hnx => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rw [hf_clk]
              rcases hdue.active_open_syn_due nm.row row c0 ha0 (hpres.state ▸ hss) (hpres.send ▸ hnx) with (h1 | h2) | ⟨hlt, hr | hfar⟩
              · exact Or.inl (Or.inl (hpres.owes_mono h1))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact h2))
              · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inl (by rw [hpres.timer_retx]; exact hr)⟩
              · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inr (by
                  have preserved : row'.rtt = row.rtt := hpres.rtt
                  rw [preserved]
                  omega)⟩
            · rw [hf_clk]
              exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
                (fun h => ⟨h.1, h.2.imp id (fun hfar => by omega)⟩)
          fin_queued_ready := fun j rj c0 ha hfq hum hbl hfree => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_ready nm.row row c0 ha0
                (hpres.send ▸ hfq) (hpres.send ▸ hum) (hpres.send_buffer ▸ hbl)
                (hpres.ecn_hold ▸ hfree) with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.fin_queued_ready j rj c0 ha0 hfq hum hbl hfree
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno_ack => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed nm.row row c0 idx rx ha0 hidx hna hno_ack
              refine ⟨by rw [hpres.state]; exact h1, by rw [hpres.state]; exact h2,
                by rw [hpres.state]; exact h3, ?_⟩
              rcases hdisj with ⟨ha1, ho1⟩ | ⟨ha1, hcd, hdef⟩ | ⟨hta, hlt⟩
              · exact Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, hpres.owes_mono ho1⟩
              · exact Or.inr (Or.inl ⟨by rw [hpres.ack_owed]; exact ha1,
                  by rw [hpres.cold_deferred]; exact hcd,
                  by rw [hslot_id_eq, hf_clk]
                     exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
              · exact Or.inr (Or.inr ⟨by rw [hpres.timer_ack]; exact hta, by rw [hpres.timer_ack]; exact hlt⟩)
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno_ack
              refine ⟨h1, h2, h3, ?_⟩
              rcases hdisj with h | ⟨ha1, hcd, hdef⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨ha1, hcd, by rw [hf_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
              · exact Or.inr (Or.inr h)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed nm.row row c0 t0 ha0 heo
              refine ⟨by rw [hpres.send]; exact hlt, ?_⟩
              rcases hdisj with (ho | hcd) | hr | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
              · exact Or.inr (Or.inr (hfar.of_frame
                  (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                  (fun h => hpres.ecn_hold.trans h) hclk_le))
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (hfar.clock_mono hclk_le))
          unacked_retransmit_armed := fun j rj c0 ha hlt => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.unacked_retransmit_armed nm.row row c0 ha0 (hpres.send ▸ hlt) with hr | hfar | hl
              · exact Or.inl (by rw [hpres.timer_retx]; exact hr)
              · exact Or.inr (Or.inl (hfar.of_frame
                  (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                  (fun h => hpres.ecn_hold.trans h) hclk_le))
              · exact Or.inr (Or.inr (by rw [hpres.state]; exact hl))
            · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
                (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
          zwp_armed := fun j rj c0 b ha hpw hpos => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed nm.row row c0 b ha0 hpw (hpres.send_buffer ▸ hpos)
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 (hpres.send ▸ hu) with (ho | hcd) | hp | ⟨hlt, hr⟩ | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
                · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hlt, by rw [hpres.timer_retx]; exact hr⟩))
                · exact Or.inr (Or.inr (Or.inr (hfar.of_frame
                    (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                    (fun h => hpres.ecn_hold.trans h) hclk_le)))
              · rcases h2 (hpres.send ▸ hu) with (ho | hcd) | hr | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
                · exact Or.inr (Or.inr (hfar.of_frame
                    (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                    (fun h => hpres.ecn_hold.trans h) hclk_le))
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hpos
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 hu with h | h | hrt_zwp | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                · exact Or.inr (Or.inr (Or.inr (hfar.clock_mono hclk_le)))
              · rcases h2 hu with h | h | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (hfar.clock_mono hclk_le))
          fin_queued_progress := fun j rj c0 ha hq => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_progress nm.row row c0 ha0 (hpres.send ▸ hq) with
                (ho | hcd) | hne | hp | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.send]; exact hne))
              · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold)))
              · exact Or.inr (Or.inr (Or.inr (by
                have preserved : row'.rtt = row.rtt := hpres.rtt
                rw [preserved]
                omega)))
            · rcases hdue.fin_queued_progress j rj c0 ha0 hq with h | h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (by omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.unsent_progress nm.row row c0 ha0
                (hpres.state ▸ hft) (hpres.state ▸ hns) (hpres.send_buffer ▸ hpos) (hpres.send ▸ hum) with
                (ho | hcd) | hp | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold))
              · exact Or.inr (Or.inr (by
                have preserved : row'.rtt = row.rtt := hpres.rtt
                rw [preserved]
                omega))
            · rcases hdue.unsent_progress j rj c0 ha0 hft hns hpos hum with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))
          pending_reset_tracked := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hpres.owes_mono (hdue.pending_reset_tracked nm.row row hslot (hpres.reset ▸ hne))
            · exact hdue.pending_reset_tracked j rj hsj hne
          pending_report_pullable := fun j rj c0 ha hne => by
            rw [hf_rep]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · exact False.elim (hne ha0.2.2.2.no_pending_obl)
            · exact hdue.pending_report_pullable j rj c0 ha0 hne }
  refine ⟨hRel', ?_, ?_⟩
  · intro e he' ta hta
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, tcpHostForm, HostCalls.form, ev, CallsEv.time, Option.some.injEq] at hta
    exact hta.symm
  · exact TcpLayerTopCloseLog.onTime_neutral config.receive_bytes key hneu rfl
      (hle_lat)

end TcpLayerTopHandshakeStatusSet
