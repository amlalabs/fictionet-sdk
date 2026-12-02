import TcpLayerTopStreamClosed
import TcpLayerTopHandshakeArriveBase
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeStatusSetTimes
import TcpLayerTopHandshakeStatusSetRowStep
import TcpLayerTopHandshakeOnTime
import TcpLayerTopHandshakeOpenListen
import TcpLayerTopDataRelOnTime
import Endpoints
import TcpLayerTopHandshakeOpenHelpers
import TcpLayerTopHandshakeOpenFlushReset

/-! # TcpLayerTopHandshakeOpen: the fresh passive OPEN on a CLOSED slot without a reset -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeOnTime
open TcpLayerTopHandshakeStatusSet
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! ## Fresh passive OPEN (`Closed` slot with `reset = None`) -/

theorem step_fresh_open_passive {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hcb : bound_of bound = ok cb)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.listen_conflicts mem s at_ lp cb = ok false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_passive
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row lp cb = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopRel mem laws config key { s_in with rows := back (some row') } (l ++ [ev])
        (h ++ [.above (.call (.OpenPassive at_ lp bound, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) ∧
      OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row⟩ := heq_in
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_in.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨res, row', hop, hop_cl, -, -⟩ := open_passive_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row lp cb
  obtain ⟨rfl, hr'_st, hr'_lp, hr'_rp, hr'_bnd, hr'_op, hr'_gen, hr'_owes, hr'_now, hr'_nag, hr'_idl,
      hr'_ad, hr'_ka, hr'_ut, hr'_kaa, hr'_uta, hr'_ret, hr'_tos, hr'_hl, hr'_ch, hr'_ecn, hr'_cc,
      hr'_ts, hr'_rst, hr'_rep, hr'_tm, hr'_ack, hr'_sfin, hr'_rfin, hr'_sbs, hr'_sbst, hr'_sbl,
      hr'_rbs, hr'_rbst, hr'_rbl, hr'_er, hr'_el, hr'_sck, hr'_cd, hr'_kow, hr'_ftw, hr'_rcfg⟩ := hop_cl hcl
  obtain ⟨hcms', hr'_suna, hr'_smax, hr'_rnxt, hr'_redg, hr'_twf, hr'_ag, hr'_set⟩ :=
    open_passive_cold_mask_sound _ _ _ _ row row' lp cb (.Ok ()) hcl hop
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row') }
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  -- Construct fresh record `nm` and singleton incarnation `inc`
  let nm : Nat := slotRecordId at_ row'
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let la : Option AddressesRoutes.Address := tcpBoundAddr bound
  let tg : Tagged Msg := ⟨none, some (.passive aw), .entry (.user t (.openPassive la))⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenPassive at_ lp bound, data, out)),
    .up (.answer (.Named { row := at_, generation := row'.generation }, out))]
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t (.openPassive la))],
      agreed := defaultAgreed, pair := passiveDummyPair lp cb }
  have hinc_log : entries inc.log = [.user t (.openPassive la)] := rfl
  have hinc_proto : inc.proto = [] := rfl
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hgen_val : row'.generation.val = row.generation.val + 1 := by
    rw [hr'_gen]; exact wrapping_add_one_of_ne_max row.generation hgen
  have hfresh : nm ∉ names (toHostLog l) := by
    intro hmem
    have hle := hrows.gen_mono at_ row row'.generation hslot hmem
    omega
  have hba_eq : boundToAddr cb = la := boundToAddr_of_bound_of hcb
  obtain ⟨net_p, hnet_p, hnet_la⟩ := passiveDummyPair_net lp cb
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net_p, hnet_p, (fun e he0 => by simp [inc] at he0; subst he0; trivial), ?_⟩
    exact endpointTraceUntimed_openPassive_singleton config.receive_bytes key net_p defaultAgreed t la
      (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs n
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    refine hostReads_snoc_fresh_conn hreads nm tg inc hfresh rfl rfl rfl
      (fun h => by rw [hinc_proto] at h; cases h)
      ⟨(fun _ h => by cases h), (fun h => by simp [tg, Ev.addressed] at h),
        ⟨(fun _ _ _ h => by simp [tg, Ev.ends] at h), (by simp [tg, OpensOk, Ev.openCall, aw, la])⟩⟩
      hinc_ok trivial hht_le
      (fun nm' p _ hp => by
        have hst_empty : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).tcbs = [] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          have hl0 : listens inc.log = true := rfl
          rw [he0, hp0, hl0]
          cases awaitsAt nm (toHostLog l ++ [he]) <;> rfl
        rw [hst_empty] at hp; cases hp)
      (fun _ aw0 _ _ haw0 haw' => by
        have hnew := TcpLayerTopHandshakeSynRecvListenRules.stateOf_listening_some [inc] 1 _ aw0 haw0
        rw [awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl] at hnew
        obtain rfl := Option.some.inj hnew
        have hno := TcpLayerTopHandshakeOpenListen.passive_open_no_overlap hreads hrows hslot hcl hconf haw'
        rw [hba_eq] at hno
        exact hno)
      (fun _ _ _ _ _ h => by simp [tg] at h)
  -- `Kept`, `ClockInv`, `HostQueueInv`, `RowsInv`, `NotBeforeInv`, `DueInv`
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, tg, xs, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, tg, aw, la, xs, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above, UserCall.toAsk, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      refine forall₂_append hRel.kept.up ?_
      change List.Forall₂ tcpReading.up
        [Told.answer (.Named { row := at_, generation := row'.generation }, out)]
        [Up.named (tcpNameId { row := at_, generation := row'.generation })]
      exact List.Forall₂.cons rfl List.Forall₂.nil
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [xs, downs, ev, he, tg, CallsEv.down, HostEv.down, Tagged.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt'] at hn; rw [hrow' j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · exact ⟨n_cnt, hcnt'.trans hcnt_s, hat_lt, by rw [hrow' at_]; simp⟩
      · exact ⟨n, hcnt'.trans hn, hj, by rw [hrow' j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hsub_nm : subLog nm (toHostLog (l ++ [ev])) = [tg] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append, subLog_eq_nil_of_not_mem_names hfresh]
    simp [he, subLog]
  have hrow_nil : rowPendingReports row = [] := by
    obtain ⟨_, _, _, h2, -⟩ := hRel.host_queue.pending_reports_match
    by_contra hne; have := (h2 at_ row hslot).mpr hne; rw [hrep0] at this; cases this
  have hr'_rep_cl : row'.reports.close = conn.CloseReport.None := by
    have hcl0 : row.reports.close = conn.CloseReport.None := by
      cases h : row.reports.close <;> simp [rowPendingReports, h] at hrow_nil ⊢
    rw [hr'_rep]; exact hcl0
  have hrm_new : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc := by
    refine
      { in_names := by rw [hnames_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
        not_ended := by rw [hinc_proto]; rfl
        not_awaiting_rst := by rw [hinc_proto]; rfl
        not_pending_abort := by rw [hinc_proto]; rfl
        no_abort_call := by rw [hinc_log]; rfl
        no_owed_rst := fun _ h => by rw [hinc_proto] at h; cases h
        no_pending_obl := (endpointFinished_openPassive_singleton config.receive_bytes key net_p defaultAgreed t la
          (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))).2.2.1
        sent_le_now := fun _ _ => by rw [hinc_proto]; rfl
        pair_eq := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        phase_eq := by rw [hinc_proto]; simp [rowPhase, hr'_st]; rfl
        listening_eq := by rw [hinc_log, hr'_st]; rfl
        listen_sync := fun _ =>
          ⟨rfl,
           by rw [hinc_log]; rfl,
           hinc_proto,
           by rw [hthl, awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl]
              simp [aw, hr'_bnd, hr'_lp, hba_eq, la],
           by intro e he0; rw [hinc_log, List.mem_singleton] at he0; subst he0
              rw [hr'_bnd, hba_eq],
           by intro x hx; rw [hsub_nm] at hx; simp [inc] at hx; subst hx; rfl⟩
        syn_sent_syns := fun h => by rw [hr'_st] at h; cases h
        syn_recv_passive := fun h => by rw [hr'_st] at h; cases h
        syn_recv_reopened := fun h => by rw [hr'_st] at h; cases h
        syn_recv_not_resumed := fun h => by rw [hr'_st] at h; cases h
        syn_recv_crossing_offer := fun h _ => by rw [hr'_st] at h; cases h
        syn_recv_listen_carried := fun h => by rw [hr'_st] at h; cases h
        agreed_scaling_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        agreed_sack_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        repair_sack_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        live_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        state_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        fin_called_iff := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        fin_in_closing := fun h => by rw [hr'_st] at h; rcases h with h | h | h | h | h <;> cases h
        fin_sent_iff := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        snd_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        unsent_syn_no_syns := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rcv_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rx_ack_window_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rx_urgent_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        early_above_next := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        kept_fin_backed := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rx_urgent_floor := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        agreed_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        syn_unacked_syn_acks := fun _ _ _ _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
        syn_ack_ts_offer := syn_ack_ts_offer_of_peer_none (by rw [hinc_proto]; rfl)
        stream_closed := StreamClosed.of_noCongEntries (by rw [hinc_log]; simp) (by rw [hinc_log]; simp)
        unacked_rx_le := by rw [hinc_proto]; exact unackedRxLe_nil _ _ _ _
        our_syns_ws := fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
        crossing_offers := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ts_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        settings_sync := by
          rw [hinc_log]
          simp [nagleOn, cubicOn, r2Now, r2AboveR1, userTimeoutNow, keepAliveNow, reportsOn,
            diffservNow, ttlNow, openedPassively, settingsNow, Settings.read, lastCall,
            tcpEndpointConfig, conn.Settings.DEFAULT, conn.DEFAULT_R2_MS, hr'_set, hr'_op,
            conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos,
            conn.Conn.hop_limit, TcpLayerTopTimersTickRow.seq_FAR_nat]
        cong_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        cubic_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ecn_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        owed_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        receive_mss_ok := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        path_room := fun _ he => by rw [hinc_proto] at he; cases he
        early_fin_below_edge := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        syn_sent_edge := fun h => by rw [hr'_st] at h; cases h
        syn_ack_ts_stamps := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        syn_unacked_fin_sent := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        syn_unacked_no_text := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        syn_ack_peer_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ecn_setup_syn_ack := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        urgent_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        alive_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ack_owed_read := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ack_allowance_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ack_timer_unacked := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        syn_probe_unanswered := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        tw_una_max := fun h => by rw [hr'_st] at h; cases h
        tw_probe_clear := fun h => by rw [hr'_st] at h; cases h
        tw_retransmit_clear := fun h => by rw [hr'_st] at h; cases h
        settings_reads := by
          rw [hinc_log]
          simp [tsOfferSetting, challengeLimitNow, challengeIntervalNow, settingsNow, Settings.read,
            lastCall, tcpEndpointConfig, hr'_set, conn.Settings.DEFAULT, conn.DEFAULT_CHALLENGE_LIMIT,
            conn.DEFAULT_CHALLENGE_INTERVAL_MS]
        probe_at_sync := TcpLayerTopFrame.probeAt_far ((congrArg conn.RetransLimits.probe_at hr'_ret).trans (by unfold conn.RetransLimits.DEFAULT; rfl))
        retrans_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rto_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        retrans_timer_ge_lastSend := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        last_send_rto := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        karn_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        sent_before := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        written_eq := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        send_buf_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        recv_buf_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        recv_early_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft }
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by rw [hnames_eq]; exact List.mem_append_left _ hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact b5, b6, b7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by
        have hm0 := hm.in_names; rw [hnames_eq, List.mem_append, List.mem_singleton] at hm0
        exact hm0.resolve_right hne
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at a4; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at b5; exact b5, b6, b7⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s' (l ++ [ev]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    have hne_id : n ≠ nm := by rw [← hid]; exact hslot_ne_nm j rj hja hsj
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid, hrm_other n rj c0 hne_id hm0⟩
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    unfold rowPendingReports; rw [hr'_rep]
  have assembled : RowsInv mem laws config key s' cs' (l ++ [ev]) ∧
      NotBeforeInv mem laws s' cs' (l ++ [ev]) ∧ DueInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_⟩
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · rcases hmem with hold | heq
              · have := hrows.gen_mono at_ row g hslot hold; omega
              · have hinj := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
                dsimp only at hinj; rw [hinj]
            · rcases hmem with hold | heq
              · exact hrows.gen_mono j rj g hsj hold
              · exfalso; exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hcms'
            · exact hrows.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rst]; exact hrst
            · exact hrows.live_no_reset j rj hsj hne
          live_no_close_report := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hr'_rep_cl
            · exact hrows.live_no_close_report j rj hsj hne
          est_fin_none := fun j rj hsj established => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at established; cases established
            · exact hrows.est_fin_none j rj hsj established
          est_recv_fin := fun j rj hsj established => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at established; cases established
            · exact hrows.est_recv_fin j rj hsj established
          rx_shift_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rbs]; exact hrows.rx_shift_eq at_ row hslot
            · exact hrows.rx_shift_eq j rj hsj
          retrans_limits_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_ret]
              unfold conn.RetransLimits.DEFAULT conn.MIN_R2_SYN_MS
              rfl
            · exact hrows.retrans_limits_wf j rj hsj
          syn_una_iss_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · exact hrows.syn_una_iss_sync j rj hsj hft
          ts_offset_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · exact hrows.ts_offset_sync j rj hsj hft
          receive_shift_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · exact hrows.receive_shift_sync j rj hsj hft
          pre_sync_clean := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨(fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ⟨hr'_sfin, hr'_rfin, hr'_rbl,
                  by rw [hr'_redg, hr'_rnxt]; exact (hrows.pre_sync_clean at_ row hslot).1 hcl⟩),
                (fun h => by rw [hr'_st] at h; cases h)⟩
            · exact hrows.pre_sync_clean j rj hsj
          send_max_le_buf := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · exact hrows.send_max_le_buf j rj hsj hft
          reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              simp [inc] at hcar
            · simp only [cs', hnn, ↓reduceIte] at hc0
              exact hrows.reopen_no_syn_data n (hn.resolve_right hnn) c0 hc0 y m hcar
          all_syns_ws := fun n hn c0 hc0 hnc => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exact ⟨(fun _ h1 => by rw [hinc_proto] at h1; cases h1),
                (fun _ h1 => by rw [hinc_proto] at h1; cases h1)⟩
            · simp only [cs', hnn, ↓reduceIte] at hc0
              exact hrows.all_syns_ws n (hn.resolve_right hnn) c0 hc0 hnc
          listen_start_clean := fun n hn c0 hc0 hns => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso
              have hfr : nextStart inc.toConn = .fresh := rfl
              rw [hfr] at hns; cases hns
            · simp only [cs', hnn, ↓reduceIte] at hc0
              exact hrows.listen_start_clean n (hn.resolve_right hnn) c0 hc0 hns
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · have hwf := hrows.slot_wf at_ row hslot
              refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.2.2.1), (by rw [hr'_sbs]; exact hwf.2.2.2.1),
                (by rw [hr'_er]; exact hwf.2.2.2.2.1), (by rw [hr'_sck]; exact hwf.2.2.2.2.2.1),
                ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT]),
                Or.inl hr'_ka, Or.inl hr'_ut, (by simp [hr'_idl, hr'_ka, hr'_ut]),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ⟨by simp [hr'_tm, conn.Timers.NONE], inc,
                  by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm_new, by omega⟩),
                (fun hft => by rw [hr'_st] at hft; exact False.elim hft)⟩
              · refine ⟨by rw [hr'_rbs]; exact hwf.1.1, by rw [hr'_rbl]; exact Nat.zero_le _,
                  fun hpos => by rw [hr'_rbst]; exact hpos, fun _ => ⟨by simp [hr'_rbst], by simp [hr'_rbl]⟩⟩
              · refine ⟨by rw [hr'_sbs]; exact hwf.2.1.1, by rw [hr'_sbl]; exact Nat.zero_le _,
                  fun hpos => by rw [hr'_sbst]; exact hpos, fun _ => ⟨by simp [hr'_sbst], by simp [hr'_sbl]⟩⟩
              · have hsb := hwf.2.2.2.2.2.2.1
                unfold TcpLayerSackInv.SackBoardInv at hsb ⊢
                rw [hr'_sck, hr'_suna, hr'_smax]; exact hsb
              · exact
                  { len_le := by rw [hr'_el]; exact Nat.zero_le _
                    apart := by rw [hr'_el]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_el] at hx; simp [TcpLayerSackInv.boardOf] at hx }
            · have hwf := hrows.slot_wf j rj hsj
              have hne_id := hslot_ne_nm j rj hja hsj
              refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
              · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
                exact ⟨hw, c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
              · intro hft
                rcases hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                  c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            have hn_new := hn
            have hc0_new := hc0
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso; exact hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hr'_st]; simp, rfl, hrm_new⟩
            · simp only [cs', hnn, ↓reduceIte] at hc0
              have hn_old := hn.resolve_right hnn
              have hcs : cs' n = cs n := by simp [cs', hnn]
              obtain ⟨hend, hrest, -⟩ := hrows.closed_inc_ended n hn_old c0 hc0
                (fun ho => hna (hown_mpr n c0 ho))
              exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest hreads'
                (by rw [hcs]; exact hrows.reopen_no_syn_data n hn_old)
                (by rw [hcs]; exact hrows.listen_start_clean n hn_old)
                (hrows.all_syns_ws n hn_old c0 hc0)
                (host_time_le_latest_snoc (fun a ha ta hta => Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
                  (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)) rfl hlat_eq)
                hrec' hn_new hc0_new hend⟩
          unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
            · rw [hr'_st] at hft1; exact False.elim hft1
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · rw [hr'_st] at hft2; exact False.elim hft2
              · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
          unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
            obtain ⟨bc, hbc, hbc_iff⟩ := listen_conflicts_spec laws.rows s n_cnt hcnt_s at_ lp cb
            rw [hconf] at hbc; obtain rfl := ok_inj hbc
            have hno_conf : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → rj.state = .Listen →
                rj.ends.local_port = lp → bounds_overlap rj.bound cb = ok false := by
              intro j rj hja hsj hjl hjp
              have hov : ∃ b, bounds_overlap rj.bound cb = ok b := by
                cases rj.bound <;> cases cb <;> exact ⟨_, rfl⟩
              obtain ⟨b, hb⟩ := hov
              cases b with
              | false => exact hb
              | true => exact False.elim (by have := hbc_iff.mpr ⟨j, rj, hja, hsj, hjl, hjp, hb⟩; cases this)
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1a, hs1⟩
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨h2a, hs2⟩
              · exact False.elim (hne rfl)
              · rw [hr'_bnd, bounds_overlap_symm]
                exact hno_conf i2 r2 h2a hs2 hl2 (hp.symm.trans hr'_lp)
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · rw [hr'_bnd]
                exact hno_conf i1 r1 h1a hs1 hl1 (hp.trans hr'_lp)
              · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
          reopen_saved_sync := fun j rj c0 ha hftw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
            · rw [hr'_ftw] at hftw; cases hftw
            · have hne_id := hslot_ne_nm j rj hja ha0.1
              have hres := hrows.reopen_saved_sync j rj c0 ha0 hftw
              simpa [cs', hne_id] using hres }
    · refine
        { rto_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
            · exact hnb.rto_floor j rj c0 ha0
          persist_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
            · exact hnb.persist_floor j rj c0 ha0
          persist_at_una := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
            · dsimp only [s']; rw [hi_clk]
              exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_st] at hc; cases hc
            · exact hnb.time_wait_exact j rj c0 ha0
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨by simp [hr'_tm, conn.Timers.NONE], hr'_twf⟩
            · exact hnb.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hne hr'_uta)
            · exact hnb.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · simp [hr'_tm, conn.Timers.NONE] at hid
            · exact hnb.idle_positive_and_eligible j rj hsj hid
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · refine ⟨by simp [hr'_tm, conn.Timers.NONE, hr'_kaa, hr'_uta],
                fun _ => hr'_kow,
                fun _ => ⟨hr'_kaa, hr'_uta, hr'_kow⟩,
                (fun h => by rw [hr'_idl] at h; cases h), KaOwedDue.of_no hr'_kow⟩
            · exact hnb.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rcfg]; exact hnb.rtt_min_floor at_ row hslot
            · exact hnb.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · simp [hr'_tm, conn.Timers.NONE]
            · exact hnb.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hinc_proto] at hc; exact False.elim (hc rfl)
            · exact hdue.owed_conn_replies j rj c0 ha0
          active_open_syn_due := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_st] at hc; cases hc
            · exact fun hss hnx => (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s']; rw [hi_clk]; dsimp only; omega)⟩)
          fin_queued_ready := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_sfin] at hq; cases hq
            · exact hdue.fin_queued_ready j rj c0 ha0 hq
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hidx; cases hidx
            · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
              refine ⟨a1, a2, a3, ?_⟩
              rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl ⟨d2a, d2b, by dsimp only [s']; rw [hi_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by dsimp only; omega)⟩)
              · exact Or.inr (Or.inr d3)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at heo; cases heo
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d3.clock_mono (by dsimp only; omega)))
          unacked_retransmit_armed := fun j rj c0 ha hlt => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact Or.inr (Or.inr hr'_st)
            · rcases hdue.unacked_retransmit_armed j rj c0 ha0 hlt with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl (by dsimp only [s']; rw [hi_clk]; exact d2.clock_mono (by dsimp only; omega)))
              · exact Or.inr (Or.inr d3)
          zwp_armed := fun j rj c0 b ha hpw hlen => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hpw; cases hpw
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
              refine ⟨fun heq => ?_, fun hlt => ?_⟩
              · rcases h1 heq with d1 | d2 | hrt_zwp | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d3.clock_mono (by dsimp only; omega))))
              · rcases h2 hlt with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d3.clock_mono (by dsimp only; omega)))
          fin_queued_progress := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_sfin] at hq; cases hq
            · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl d3))
              · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · rcases hdue.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr (hr'_rst.trans hrst))
            · exact hdue.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hnp hrm_new.no_pending_obl)
            · dsimp only [s']; rw [hi_rep]; exact hdue.pending_report_pullable j rj c0 ha0 hnp }
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
        no_rtt_cleared := by
          rw [hthl]
          exact hRel.no_rtt_cleared.append (NoRttClearLog.conn (by intro _ equal; cases equal))
        open_first := by
          rw [hthl]
          exact hRel.open_first.append (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))
        clock_inv :=
          { key_eq := hi_k.trans hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by dsimp only [s']; rw [hi_clk]; exact hclk_eq
            host_time_le := fun e he' ta hta => by
              dsimp only [s']; rw [hi_clk]
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
                subst hta; change t ≤ eff.val; rw [hclk_eq, hlat_eq]
            owed_cap_pos := by dsimp only [s']; rw [hi_o]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by dsimp only [s']; rw [hi_o]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by dsimp only [s']; rw [hi_o, hi_ol]; exact hRel.clock_inv.owed_len_le
            owed_start_lt := by dsimp only [s']; rw [hi_o, hi_os]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn hpos => by
              dsimp only [s']; rw [hi_t]; exact hRel.clock_inv.turn_bound n (hcnt'.symm.trans hn) hpos
            deferred_clock := fun hne => by
              dsimp only [s']; rw [hi_da, hi_clk]
              exact Nat.le_trans (hRel.clock_inv.deferred_clock (by dsimp only [s'] at hne; rwa [← hi_dm])) hclk_le
            row_now_le := fun j rj hsj => by
              dsimp only [s']; rw [hi_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_now]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
            row_ecn_hold_clock := fun j rj hsj => by
              dsimp only [s']; rw [hi_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact fun four => by rw [hr'_st] at four; exact False.elim four
              · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
            row_fresh_isn := fun j rj hsj => by
              dsimp only [s']; rw [hi_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact FreshIsnClock.of_no_four fun four => by rw [hr'_st] at four; exact four
              · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le }
        host_queue :=
          { owed_match := by
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, by rw [howed_eq]; exact h1, by dsimp only [s']; rw [hi_ol]; exact h2,
                fun k hk => by dsimp only [s'] at hk ⊢; rw [hi_o, hi_os]; exact h3 k (by rwa [← hi_ol]),
                h4, fun nm1 en1 hmem => ?_, fun j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst' => ?_⟩
              · obtain ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', hsj, hid, hrst', hmat⟩ := h5 nm1 en1 hmem
                have hja : j ≠ at_ := by
                  intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2); rw [hrst] at hrst'; cases hrst'
                exact ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse',
                  (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst', hmat⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hr'_rst, hrst] at hrst'; cases hrst'
                · exact h6 j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
            deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
              dsimp only [s']; rw [hi_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              dsimp only [s']; rw [hi_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_tw_live := fun j rj hsj hne hcd => by
              dsimp only [s']; rw [hi_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · deferred_tw (hRel.host_queue.deferred_tw_live j rj hsj hne hcd)
            deferred_owed_imp := fun hne => by
              dsimp only [s'] at hne ⊢; rw [hi_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hi_dm])
            deferred_mask_bits := by dsimp only [s']; rw [hi_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              dsimp only [s'] at hz ⊢; rw [hi_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hi_dm])
            reports_owed_sound := fun hf j rj hsj => by
              dsimp only [s'] at hf
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_rep]; exact hrep0
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hi_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              dsimp only [s'] at hf
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_ret]; unfold conn.RetransLimits.DEFAULT; rfl
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hi_adv]) j rj hsj
            pending_reports_match := by
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hr'_rep, hpend_eq, hrow_nil, hrep0]; simp
                · exact h2 j rj hsj
              · rw [h3 nm1 r1]; constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  have hja : j ≠ at_ := by
                    intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                    obtain rfl := Option.some.inj (ok_inj hr2); rw [hrow_nil] at hrp; cases hrp
                  exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · rw [hpend_eq, hrow_nil] at hrp; cases hrp
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ⟨cs', hreads', assembled.1, assembled.2.1, assembled.2.2⟩ }
  have forward : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hreads hrows hRel'.clock_inv hRel'.host_queue hreads' assembled.1
      (fun _ member => List.mem_append_left _ member) ht_ge (Nat.le_of_eq hlat_eq)
    · intro j rj c0 active
      rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨different, prior⟩
      · right
        refine ⟨?_, ?_⟩
        · simp [AckDeadlinesOkCalls, hinc_proto]
        · intro i rx impossible; rw [hinc_proto] at impossible; cases impossible
      · left
        obtain ⟨slot, _, _, matched⟩ := prior
        have distinct := hslot_ne_nm j rj different slot
        exact ⟨by simp only [cs', distinct, ↓reduceIte], matched.in_names⟩
    · intro n named c0 member inactive
      rw [hnames_eq, List.mem_append, List.mem_singleton] at named
      by_cases same : n = nm
      · subst n
        simp only [cs', ↓reduceIte, List.mem_singleton] at member
        subst c0
        exact False.elim (inactive ⟨at_, row',
          (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
          by rw [hr'_st]; simp, rfl, hrm_new⟩)
      · left
        simp only [cs', same, ↓reduceIte] at member
        exact ⟨named.resolve_right same, member,
          fun active => inactive (hown_mpr n c0 active)⟩
    · exact hRel'.kept.allowed.2.2.2.2.1
  exact ⟨row', back, ev, hmut, hop, rfl, hRel', forward⟩

/-- A fresh passive OPEN with no reset to flush uses only the actual old
prefix's recovery certificate. Its timing follows the same source step. -/
theorem call_open_passive_fresh {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hcb : bound_of bound = ok cb) (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed) (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX) (hrep : row.reports.pending = false)
    (hconf : Tcp.listen_conflicts mem s at_ lp cb = ok false) :
    CallObl mem laws config key s l h now (.OpenPassive at_ lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, found⟩ := hslot
    exact found
  obtain ⟨reuse, reusable, reuse_iff⟩ := row_reusable_spec laws s at_
  have canReuse : reuse = true := reuse_iff.mpr
    ⟨row, read, hgen, hrep, fun impossible => False.elim (impossible hrst)⟩
  rw [canReuse] at reusable
  obtain ⟨refusal, refused, closed, _⟩ := open_passive_refusal_spec row
  have noRefusal : refusal = none := by
    unfold user.Conn.open_passive_refusal at refused
    rw [show row.incarnation.state = .Closed from hcl] at refused
    exact (ok_inj refused).symm
  rw [noRefusal] at refused
  obtain ⟨eff, clock, effective, _, _⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have noConflict : Tcp.listen_conflicts mem s1 at_ lp cb = ok false := by
    simpa [Tcp.listen_conflicts, s1] using hconf
  have reusable1 : Tcp.row_reusable mem s1 at_ = ok true := by
    simpa [Tcp.row_reusable, s1] using reusable
  obtain ⟨flushed, flush, equivalent⟩ := flush_row_reset_none_spec laws.rows s1 at_
    (Or.inr ⟨row, read, hrst⟩)
  obtain ⟨row', back, ev, mutable, opened, atClock, related, forward⟩ :=
    step_fresh_open_passive now eff at_ lp bound cb data out row hRel
      effective equivalent hcb hslot hcl hrst hgen hrep hconf
  let final : Tcp M Bf Rn Rw Ow := { flushed with rows := back (some row') }
  have call : (tcpHostApi mem).call s now (.OpenPassive at_ lp bound, data, out) =
      ok ((.Named { row := at_, generation := row'.generation }, out), final) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call
      rw [clock, bind_ok]
      simp only [uncurry_apply_pair]
      have sameClock : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [sameClock]
      unfold Tcp.host_open_passive
      simp only [hcb, s1, read, noConflict, refused, reusable1, flush, mutable, opened,
        bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone,
        Bool.false_eq_true, ↓reduceIte]
      rfl)
  refine ⟨(.Named { row := at_, generation := row'.generation }, out), final,
    [ev], call, related, ?_, forward⟩
  intro e member t' time
  obtain rfl := List.mem_singleton.mp member
  exact (Option.some.inj (atClock.symm.trans time)).symm

#print axioms call_open_passive_fresh

end TcpLayerTopHandshakeOpen
