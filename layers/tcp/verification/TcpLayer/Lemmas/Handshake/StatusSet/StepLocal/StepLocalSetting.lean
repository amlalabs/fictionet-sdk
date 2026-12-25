import TcpLayer.Lemmas.Handshake.RowSpecs.SettingWindowWaits
import RfcFormTcpCalls.PathAndReceive
import RfcFormTcpUniq
import TcpLayer.Lemmas.Handshake.StatusSet.RowClausesOfSetting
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.StatusSet.StepLocal.NeutralLocalSetting
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

theorem step_local_setting {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data : Slice U8)
    (row row' : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (before : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s cs l ∧ NotBeforeInv deviceMtu mem laws s cs l ∧ DueInv deviceMtu mem laws s cs l)
    (heff : eff.val = max s.clock.val (callTime now))
    (hslot : SlotSome mem s nm.row row)
    (_hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = nm.row then ok (some row') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hwf : SettingWf { row with now := row'.now } row' setting)
    (hts : TsOffsetSync key row')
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
      row'.settings.challenge_interval_ms = row.settings.challenge_interval_ms ∧
      row'.settings.fin_timeout_ms = row.settings.fin_timeout_ms)
    (hretry : row'.retrans.retry_since = row.retrans.retry_since)
    (hhost_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
    let xs : List LayerEv := [.above (.call (.Set nm setting, data)), .up (.answer (.Taken, []))]
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t ∧
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ [ev]) ∧
    NotBeforeInv deviceMtu mem laws s' cs (l ++ [ev]) ∧ DueInv deviceMtu mem laws s' cs (l ++ [ev]) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
  let xs : List LayerEv := [.above (.call (.Set nm setting, data)), .up (.answer (.Taken, []))]
  have hpres := hwf.preserves
  have htw_far : row'.tw_at_far = row.tw_at_far := hpres.tw_at_far
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  obtain ⟨hnagle, hcubic, hr2, hut, hka, hrep_en, htos, hhl, hidle_eq, hlh_eq, hkaf_eq, hos_eq, hpr_eq, hr1_eq⟩ := hlocal_eq
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right (callTime now) (r.latest l)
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
    refine ⟨by rwa [hthl], by rwa [howed_eq], by rwa [hrep_eq], hnd', ?_, ?_, ?_⟩
    · exact unmatchedIcmpOk_append hicmp (by
        intro x hx ti error
        rw [List.mem_singleton] at hx
        subst x
        exact fun eq => nomatch eq)
    · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
    · exact pathAndReceiveOk_append hRel.kept.allowed.2.2.2.2.2.2
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rfl)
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
  obtain ⟨hreads, hrows, hnb, hdue⟩ := before
  have hwf_i := hrows.slot_wf nm.row row hslot
  have hrm_row'_mpr : ∀ inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId nm.row row') row' inc := by
    intro inc hm0
    rw [hslot_id_eq]
    have hst_eq : row'.state = row.state := hpres.state
    exact rowMatchesInc_of_toHostLog_eq hthl <|
      TcpLayerTopFrame.rowMatchesInc_row_step hm0 [.offerTs, .ecnEnabled, .cubic, .keepAliveOwed]
        (fun p hp => by
          cases p
          all_goals first
            | exact absurd (by decide) hp
            | exact hnow_ge | exact hpres.state | exact hpres.ends | exact hpres.bound | exact hpres.listener_port | exact hpres.orphaned | exact hpres.ended
            | exact hpres.opened | exact congrArg conn.ReopenState.from_tw hpres.reopen
            | exact hpres.agreed | exact ⟨hwf.ecn_ece, hwf.ecn_cwr, hwf.ecn_red, hwf.ecn_th, hpres.ecn_hold_end⟩
            | exact hpres.send_buffer | exact hpres.recv_buffer | exact hpres.early
            | exact ⟨hwf.has_rx_ack, hwf.last_rx_ack⟩ | exact hpres.ts_recent
            | exact hpres.last_ack_sent | exact hpres.ack_owed | exact hnagle | exact hcubic
            | exact hr2 | exact ⟨hpres.retrans_una, hwf.retrans_probe, hr1_eq⟩ | exact hut
            | exact hka | exact hrep_en | exact htos | exact hhl | exact hpres.congestion
            | exact hpres.timer_ack | exact hpres.timer_retx | exact hpr_eq | exact hidle_eq
            | exact hlh_eq | exact ⟨hkaf_eq, hpres.last_keep_alive⟩ | exact hwf.probe_ans_eq
            | exact hos_eq | exact hpres.rtt | exact hwf.karn_eq | exact hreads_eq
            | exact hpres.retrans_probe_at | exact hpres.resend
            | (have hcross := congrArg conn.SendCold.crossing hpres.send_cold
               exact hcross)
            | (simp only [TcpLayerTopFrame.Part.Same]; rw [send_cold_fields hpres]; simp)
            | (simp only [TcpLayerTopFrame.Part.Same, hpres.send, hpres.recv, hpres.recv_cold,
                hpres.congestion, and_self]))
        (by
          frame_rest
          case syn_sent_syns =>
            intro hss s0 hs0
            by_cases hmx : row'.send.max = row'.send.iss
            · have hnil := (hm0.unsent_syn_no_syns (by rw [← hst_eq, hss]; trivial) (by rw [← hpres.send, hmx])).1
              rw [hnil] at hs0; cases hs0
            · have beforeWf := (hrows.slot_wf nm.row row hslot).connected
                (by simp [HasFourTuple, ← hst_eq, hss])
              have ordered : row'.send.iss.val ≤ row'.send.max.val := by
                rw [hpres.send]
                exact Nat.le_trans beforeWf.iss_le_una (Nat.le_trans beforeWf.una_le_next beforeWf.next_le_max)
              have sent : row'.send.iss < row'.send.max := by
                change row'.send.iss.val < row'.send.max.val
                have unequal : row'.send.iss.val ≠ row'.send.max.val :=
                  fun equal => hmx (UScalar.eq_of_val_eq equal.symm)
                omega
              obtain ⟨hot, hecn⟩ := hwf.syn_opts_ok
                ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inl ⟨hss, sent⟩))
              rw [hpres.agreed, hot, hecn, hpres.recv_buffer]
              exact hm0.syn_sent_syns (hst_eq ▸ hss) s0 hs0
          case syn_recv_crossing_offer =>
            have hcross := congrArg conn.SendCold.crossing hpres.send_cold
            change row'.send_cold.crossing = row.send_cold.crossing at hcross
            intro hsr hcr
            have hoff := (hwf.syn_opts_ok
              ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inr ⟨hsr, hcr⟩))).1
            exact TcpLayerTopInv.synRecvCrossingOffer_of_same hm0.syn_recv_crossing_offer hst_eq hcross
              hoff rfl hsr hcr
          case cubic_sync =>
            intro four notTimeWait active
            obtain ⟨epoch, algorithm⟩ := hpres.active_cubic active
            rw [epoch] at active
            rw [epoch, algorithm, hpres.congestion, hpres.send]
            exact hm0.cubic_sync (hst_eq ▸ four) (hst_eq ▸ notTimeWait) active
          case tw_una_max =>
            exact fun htw => ⟨by rw [hpres.send]; exact hm0.tw_una_max (by rw [← hst_eq]; exact htw),
              hwf.probe_clear (hm0.tw_probe_clear (hst_eq ▸ htw))⟩
          case ka_owed_rxs_due =>
            intro hft ho hmu hpu r hr
            have hko : row.keep_alive_owed = .Owed := by
              cases h0 : row.keep_alive_owed with
              | Owed => rfl
              | No => exact absurd (hwf.probe_clear h0) (by rw [ho]; exact nofun)
            have h1 := hm0.ka_owed_rxs_due (hst_eq ▸ hft) hko (hpres.send ▸ hmu)
              (hpr_eq ▸ hpu) r hr
            have hka_val : row'.keep_alive_ms.val = row.keep_alive_ms.val := congrArg UScalar.val hka
            omega)
  have hrow_inc_unique : ∀ c0, (cs (slotRecordId nm.row row)).getLast? = some c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row row) row c0 := by
    intro c0 hlast
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      obtain ⟨-, inc0, hl0, hm0, -⟩ := hwf_i.listener hst
      rw [hl0] at hlast; obtain rfl := Option.some.inj hlast; exact hm0
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      rcases hwf_i.connected (by simp [HasFourTuple, hst]) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc0, hl0, hm0, -⟩
      rw [hl0] at hlast; obtain rfl := Option.some.inj hlast; exact hm0
  have hneu : TcpLayerTopCloseLog.Neutral ev := neutral_localSetting t (tcpNameId nm)
  have hnd : ∀ t0 nm0, ev ≠ CallsEv.deferred t0 nm0 := by
    intro t0 nm0 h
    change CallsEv.localSetting t (tcpNameId nm) = CallsEv.deferred t0 nm0 at h
    cases h
  have hlat_le : r.latest l ≤ r.latest (l ++ [ev]) := by
    rw [hlat_eq]; exact hle_lat
  have relation (after : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ [ev]) ∧
      NotBeforeInv deviceMtu mem laws s' cs (l ++ [ev]) ∧ DueInv deviceMtu mem laws s' cs (l ++ [ev])) :
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        only_logged := hthl.symm ▸ hRel.only_logged
        opened := hthl.symm ▸ hRel.opened
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
          · clock_same
            case clockLe => rw [hf_clk]; exact hclk_le
          · clock_rest
            case clock_lt_far => rw [hf_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
            case non_decreasing => exact hnd'
            case clock_eq => rw [hf_clk, hlat_eq, ht_eq_eff]
            case host_time_le =>
              intro e he' ta hta
              rw [hthl] at he'; rw [hf_clk]
              exact Nat.le_trans (hRel.clock_inv.host_time_le e he' ta hta) hclk_le
            case row_now_le =>
              intro j rj hsj
              rw [hf_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hnow_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
            case row_ecn_hold_clock =>
              intro j rj hsj
              rw [hf_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact (hRel.clock_inv.row_ecn_hold_clock nm.row row hslot).of_frame hpres.state
                  (fun h => hpres.ecn_hold.symm.trans h) hpres.timer_retx hclk_le
                  (fun _ => hpres.ecn_hold_end) hnow_ge
              · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
            case row_fresh_isn =>
              intro j rj hsj
              rw [hf_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact (hRel.clock_inv.row_fresh_isn nm.row row hslot).of_frame (fun f => (congrArg conn.ReopenState.from_tw hpres.reopen).symm.trans f)
                  hpres.isn hpres.state hpres.send hpres.ends hpres.isn_chosen_at hclk_le
              · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le
        host_queue :=
          { owed_match := by
              rw [HostOwedMatch, howed_eq]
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
        witness := ⟨cs, after⟩ }
  have after : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ [ev]) ∧
      NotBeforeInv deviceMtu mem laws s' cs (l ++ [ev]) ∧ DueInv deviceMtu mem laws s' cs (l ++ [ev]) := by
    have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs (l ++ [ev]) j rj c0 →
        (nm.row = j ∧ row' = rj ∧ ActiveRowInc deviceMtu mem laws s cs l nm.row row c0) ∨
        (j ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0) := by
      rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
      rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
      · rw [hslot_id_eq] at hlast
        exact Or.inl ⟨rfl, rfl, hslot, hpres.state ▸ hne, hlast, hrow_inc_unique c0 hlast⟩
      · exact Or.inr ⟨hji, hsj, hne, hlast,
          rowMatchesInc_of_toHostLog_eq hthl.symm hrm0⟩
    refine ⟨by rw [hthl]; exact hreads, ?_, ?_, ?_⟩
    · refine
        (hrows.keep_of_host_append (suffix := []) (gen := hhost_gen) (fun n hmem => by
            rw [hthl] at hmem
            exact hmem)
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
          rows := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact (hrows.rows nm.row row hslot).of_setting hpres hr2_syn hwf.cold_mask_sound hts
            · exact hrows.rows j rj hsj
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
              exact ⟨by rw [hpres.recv_buffer]; exact hwf_i.recv_ring,
                by rw [hpres.send_buffer]; exact hwf_i.send_ring,
                by rw [hpres.recv_buffer]; exact hwf_i.recv_storage,
                by rw [hpres.send_buffer]; exact hwf_i.send_storage,
                by rw [hpres.early]; exact hwf_i.early_rows,
                by rw [hpres.sacked]; exact hwf_i.sacked_rows,
                by simp only [TcpLayerSackInv.SackBoardInv, hpres.sacked, hpres.send]; exact hwf_i.sack_board,
                by rw [hpres.recv, hpres.recv_buffer, hpres.early]; exact hwf_i.early_runs,
                hwf.ack_delay_le, hwf.challenge_le, hwf.keep_alive_ms, hwf.user_timeout_ms,
                hwf.keep_alive_intvl_ms, hwf.keep_alive_probes, hwf.idle_off_iff,
                fun hcl => absurd (hst_eq ▸ hcl) hne_cl,
                fun hlis => by
                  obtain ⟨-, c0, hlast, hm, hgp⟩ := hwf_i.listener (hst_eq ▸ hlis)
                  exact ⟨hwf.listen_wake hlis, c0, by rw [hslot_id_eq]; exact hlast,
                    hrm_row'_mpr c0 hm, by rw [hpres.generation]; exact hgp⟩,
                fun hft => by
                  rcases hwf_i.connected (hst_eq ▸ hft) with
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
                    by rw [hpres.generation]; exact hgp⟩,
                by rw [hpres.flight, hpres.send, hpres.send_buffer]; exact hwf_i.flight,
                hwf_i.initial_none.of_frame (by rw [hpres.send]) (by have same := congrArg conn.SendCold.iw_sent hpres.send_cold; exact same)
                  (by rw [hpres.send]),
                by rw [hpres.state, hpres.send_buffer]; exact hwf_i.listener_empty⟩
            · have hwf_j := hrows.slot_wf j rj hsj
              exact { hwf_j with
                  listener := fun hlis => by
                      obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf_j.listener hlis
                      exact ⟨hw, c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩
                  connected := fun hft => by
                      rcases hwf_j.connected hft with
                        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                         a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                        c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩ }
          closed_inc_ended := fun n hn c0 hc0 hnot_own => by
            rw [hthl] at hn
            have hnot_own_old : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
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
            obtain ⟨he, obligations, hack⟩ :=
              hrows.closed_inc_ended n hn c0 hc0 hnot_own_old
            exact ⟨he, obligations,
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
          reopen_saved_sync := fun j rj c0 ha hftw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨state, opened, seat⟩ :=
                hrows.reopen_saved_sync nm.row row c0 ha0 (hpres.reopen ▸ hftw)
              exact ⟨hpres.state.trans state, hpres.opened.trans opened,
                TcpLayerTopInv.ReopenSeatIss.of_eqs seat hpres.send hpres.reopen hpres.isn⟩
            · exact hrows.reopen_saved_sync j rj c0 ha0 hftw }
        (fun j rj c0 ha => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
          · exact ⟨row, ha0, hslot_id_eq, hpres.reopen⟩
          · exact ⟨rj, ha0, rfl, rfl⟩)
        (by rw [hthl, List.append_nil]) (fun _ _ _ gone => nomatch gone))
    · refine
        { rto_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := rtoFloorOf_kept
                (fun held => hpres.ecn_hold.trans held) hpres.rtt (hnb.rto_floor nm.row row c0 ha0
                  (by rwa [← hpres.timer_retx]))
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_retx]; exact hfl⟩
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
            · rw [hpres.timer_tw, htw_far]
              exact hnb.time_wait_only nm.row row hslot
                (by simpa only [ClosingTimerInactive, hpres.state, hpres.orphaned] using hne)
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
            · rcases hdue.owed_conn_replies nm.row row c0 ha0 hne with (h1 | h2) | held
              · exact Or.inl (Or.inl (hpres.owes_mono h1))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact h2))
              · exact Or.inr (held.frame_reads (by rw [hf_clk]; exact hclk_le) rfl
                  hpres.state (congrArg (·.iss) hpres.send)
                  (congrArg (·.una) hpres.send) (congrArg (·.next) hpres.send)
                  (congrArg (·.max) hpres.send) (congrArg (·.first_syn_ack) hpres.send_cold)
                  hpres.ack_owed hretry hpres.retrans_r2_syn hpres.retrans_count hpres.timer_retx
                  (congrArg (·.rto) hpres.rtt) (fun held => hpres.ecn_hold.trans held))
            · exact owedHeld_mono (hdue.owed_conn_replies j rj c0 ha0 hne)
                (by rw [hf_clk]; exact hclk_le)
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
                (hpres.ecn_hold ▸ hfree) with (h1 | h2) | shut
              · exact .inl (Or.inl (hpres.owes_mono h1))
              · exact .inl (Or.inr (by rw [hpres.cold_deferred]; exact h2))
              · exact .inr (by rw [hpres.send]; exact shut)
            · exact hdue.fin_queued_ready j rj c0 ha0 hfq hum hbl hfree
          text_kept := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · exact (hdue.text_kept nm.row row c0 ha0).of_frame
                (fun d => d.imp hpres.owes_mono (fun d => by rw [hpres.cold_deferred]; exact d))
                (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send])
                (by rw [hpres.send_buffer]) (by rw [hpres.agreed]) (by rw [hpres.agreed]) (by have same := congrArg conn.SendCold.ts_bytes hpres.send_cold; exact same)
                (by have same := congrArg conn.SendCold.ts_bytes_at hpres.send_cold; exact same) (fun h => hpres.ecn_hold.trans h) (by rw [hpres.timer_persist]) (by rw [hpres.state]; exact id)
            · exact hdue.text_kept j rj c0 ha0
          resend_kept := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · exact (hdue.resend_kept nm.row row c0 ha0).of_frame
                (fun d => d.imp hpres.owes_mono (fun d => by rw [hpres.cold_deferred]; exact d))
                (by rw [hf_clk]; exact hclk_le) (by rw [hpres.state]; exact id)
                (congrArg (·.iss) hpres.send) (congrArg (·.una) hpres.send) (congrArg (·.next) hpres.send)
                (congrArg (·.max) hpres.send) hretry hpres.retrans_r2_syn hpres.retrans_count
            · exact (hdue.resend_kept j rj c0 ha0).mono (by rw [hf_clk]; exact hclk_le)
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
          window_waits := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · exact hpres.window_waits ((hdue.window_waits nm.row row c0 ha0).of_frame id (now := hnow_ge))
            · exact hdue.window_waits j rj c0 ha0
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
  refine ⟨relation after, ?_, ?_, after⟩
  · intro e he' ta hta
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, tcpHostForm, HostCalls.form, ev, CallsEv.time, Option.some.injEq] at hta
    exact hta.symm
  · exact TcpLayerTopCloseLog.onTime_neutral config.receive_bytes key hneu rfl
      (hle_lat)

end TcpLayerTopHandshakeStatusSet
