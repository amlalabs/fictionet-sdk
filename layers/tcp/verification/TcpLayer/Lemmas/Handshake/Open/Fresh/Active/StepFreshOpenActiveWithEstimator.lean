import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.SendMssLe
import TcpLayer.Lemmas.Frame.DeviceMssSync
import Endpoints
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.OnTime.HostReadsClean
import TcpLayer.Lemmas.Handshake.Open.FlushReset
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Conn.CcDefault
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SettingsDefault
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.RowsInvPlus.Host.ActiveFields
import TcpLayer.Lemmas.Frame.Outer.UserConnOpenActive
import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingFlight
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Facts
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.CongestionMss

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! # TcpLayerTopHandshakeOpen: the fresh active OPEN on a CLOSED slot without a reset -/

/-! ## Fresh active OPEN (`Closed` slot with `reset = None`) -/

variable {M Bf Rn Rw Ow : Type}

theorem step_fresh_open_active_with_estimator {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hnet : network_of la ra = ok (some net))
    (hv6 : TcpEffect.V6Device net deviceMtu)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (hpos : 0 < (TcpEffect.deviceMss net deviceMtu).val) :
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    ∃ (g : U64) (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      (s_in.generation + 1#u64 = ok g ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_active_with_mtu
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ends eff g deviceMtu = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopRel mem laws config key cookieKey deviceMtu
        { s_in with
          generation := g
          rows := back (some row') }
        (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data)),
               .up (.answer (.Named { row := at_, generation := g }, []))]) ∧
      OnTime r l [ev] t t) ∧
      ev = .host (.conn (slotRecordId at_ row')
        ⟨none, some (.active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩),
          .entry (.user t (.openActive (some (tcpToAddr la)) false none))⟩) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        (back (some row')) at_ =
        ok (some row') ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto defaultAgreed
          ([.user t (.openActive (some (tcpToAddr la)) false none)] : List (Entry Msg))).estimate := by
  have hgen_in : s_in.generation = s.generation := heq_in.generation
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row, -, hi_ck, ⟨-, hi_am, hi_dev⟩⟩ := heq_in
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_in.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨g, hg, hg_val⟩ := next_generation_spec (hgen_in ▸ hgen)
  rw [hgen_in] at hg_val
  obtain ⟨row', rowFacts, emptyEstimator⟩ := TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row ends eff g deviceMtu hpos href
  obtain ⟨hoa, hr'_st, hr'_gen, hr'_ends, hr'_op, hr'_now, hr'_owes, _, hr'_txm,
      hr'_ack, hr'_isn, hr'_rst, hr'_repp, hr'_iss, hr'_una, hr'_nxt, hr'_max, hr'_wnd, hr'_mwnd,
      hr'_sfin, hr'_sbs, hr'_sbst, hr'_sbl, hr'_irs, hr'_rnxt, hr'_redg, hr'_rbs, hr'_rbst, hr'_rbl,
      hr'_er, hr'_el, hr'_rfin, hr'_sr, hr'_sl, hr'_nag, hr'_idl, hr'_ad, hr'_ka, hr'_ut, hr'_kaa,
      hr'_uta, _, hr'_r2m, hr'_r2s, hr'_unas, hr'_r1a, hr'_nega, hr'_tos, hr'_hl, hr'_repen,
      hr'_ch, hr'_ecn, hr'_cc, hr'_ts, hr'_rsh_le, hr'_rsh_eq, _, _, hr'_tr, hr'_tp, hr'_ttw, hr'_ta,
      hr'_tw, hr'_cd⟩ := rowFacts
  obtain ⟨cs0, hreads0, hrows0, hnb0, hdue0⟩ := hRel.witness
  obtain ⟨hcms', hr'_rep, hr'_rep_cl, hr'_rc_val, hr'_rcfg_eq, hr'_rt_bnd, hr'_rto_eq, hr'_sst,
      hr'_kaf, hr'_os, hr'_lh, hr'_ti, hr'_cgwf, hr'_ss0, hr'_stamps_off, hr'_kow, hr'_ftw, hr'_twf,
      hr'_ps, hr'_hrx, hr'_urg, hr'_prb, hr'_pa, hr'_karn, hr'_rmss_ok, hr'_ag_ecn, hr'_set, hr'_pfar⟩ :=
    TcpLayerTopHandshakeOpenMtu.open_active_mtu_extra_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' ends eff hpos hcl (hrows0.next_rtt_default at_ row hslot) href hoa
  have hr'_noOffer : ¬ TsMay row' := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, active, -⟩ :=
      TcpLayerTopHandshakeOpenMtu.open_active_mtu_records_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) row row' ends eff hpos hcl href hoa
    rintro (on | ⟨-, offer⟩)
    · rw [hr'_stamps_off] at on; cases on
    · simp only [TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps, active, hr'_set]
        at offer
      simp [conn.Settings.DEFAULT] at offer
  have hr'_rto_lo : 1000 ≤ row'.rtt.rto.val := by omega
  have hr'_rto_hi : row'.rtt.rto.val ≤ 60000 := by omega
  have hr'_ss_le : row'.agreed.send_shift.val ≤ 14 := by simp [hr'_ss0]
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row'), generation := g }
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  -- Clean witness `cs` outside `names (toHostLog l)` so `recordAt cs` is empty for non-names
  let cs : Nat → List (Inc Msg) := fun n => if n ∈ names (toHostLog l) then cs0 n else []
  have hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) :=
    hostReads_clean hreads0
  have hcs_mem : ∀ n, n ∈ names (toHostLog l) → cs n = cs0 n := fun n hn => by simp [cs, hn]
  -- Fresh record `nm` and singleton incarnation `inc`
  let nm : Nat := slotRecordId at_ row'
  let op : HostForm.Opens := .active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩
  let uc : UserCall := .openActive (some (tcpToAddr la)) false none
  let tg : Tagged Msg := ⟨none, some op, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenActive at_ la lp ra rp, data)),
    .up (.answer (.Named { row := at_, generation := g }, []))]
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t uc)],
      agreed := defaultAgreed, pair := endsToPair ends }
  have hinc_log : entries inc.log = [.user t uc] := rfl
  have hinc_proto : inc.proto = [] := rfl
  have hgen_val : row'.generation.val = s.generation.val + 1 := by rw [hr'_gen]; exact hg_val
  have hfresh : nm ∉ names (toHostLog l) := by
    intro hmem; have hle := hrows0.gen_mono at_ row'.generation hmem; omega
  obtain ⟨hp_loc, hp_rem, hp_net, hnet_la⟩ := network_of_facts lp rp hnet
  obtain ⟨-, -, hrem_valid⟩ := open_active_refusal_none_facts row ends href
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig := by
    refine ⟨netOf net, hp_net, (fun e he0 => by simp [inc] at he0; subst he0; trivial), ?_⟩
    exact endpointTraceUntimed_openActive_singleton config.receive_bytes key (netOf net)
      defaultAgreed t (tcpToAddr la) hnet_la hrem_valid
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  -- Prove active-open collision freedom from `connect_conflicts = ok false`
  obtain ⟨bc_c, hbc_c, hbc_c_iff⟩ := connect_conflicts_spec laws.rows s n_cnt hcnt_s at_ ends
  rw [hconf] at hbc_c; obtain rfl := ok_inj hbc_c
  have hno_tcb_ends : ∀ nm', nm' ≠ nm → endsToPair ends ∉ (recordAt cs (toHostLog l) nm').tcbs := by
    intro nm' _ hmem_tcb
    by_cases hnm'_in : nm' ∈ names (toHostLog l)
    · have hrec' := hreads.1 nm' hnm'_in
      have htot : (subLog nm' (toHostLog l)).length = totalOwn (cs nm') := by
        simpa [totalOwn] using congrArg List.length hrec'.2.2.2.2.2.1
      have hne_cs : cs nm' ≠ [] := by
        obtain ⟨c0, rest, hc0, -⟩ := hrec'.1; rw [hc0]; simp
      let init' := (cs nm').dropLast
      let c_last := (cs nm').getLast hne_cs
      have hsp : cs nm' = init' ++ [c_last] := (List.dropLast_append_getLast hne_cs).symm
      have hcur : current (cs nm') (subLog nm' (toHostLog l)).length = some (c_last, c_last.log) := by
        rw [htot, hsp, current_append_right init' [c_last] (by simp) (by rw [totalOwn_append]; omega)]
        have hsub : totalOwn (init' ++ [c_last]) - totalOwn init' = c_last.own.length := by
          rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
        simp [current, hsub, Conn.log]
      unfold recordAt stateOf at hmem_tcb
      rw [hcur] at hmem_tcb; dsimp only at hmem_tcb
      split at hmem_tcb
      · cases hmem_tcb
      · rename_i hne_end
        have hne_end' : ended c_last.proto = false := by cases h0 : ended c_last.proto <;> simp_all [Conn.proto]
        have hc_in_cs0 : c_last ∈ cs0 nm' := by
          rw [← hcs_mem nm' hnm'_in, hsp]; exact List.mem_append_right _ (List.mem_singleton_self _)
        have hown : ActiveRowOwns deviceMtu mem laws s l nm' c_last := by
          by_contra hno
          have hend := (hrows0.closed_inc_ended nm' hnm'_in c_last hc_in_cs0 hno).1
          rw [hend] at hne_end'; cases hne_end'
        obtain ⟨j, rj, hsj, hne_cl, _, hrm_j⟩ := hown
        split at hmem_tcb
        · split at hmem_tcb
          · cases hwa : awaitsAt nm' (toHostLog l) <;> simp [hwa] at hmem_tcb
          · rename_i hnot_lis
            split at hmem_tcb
            · simp only [List.mem_singleton] at hmem_tcb
              have hft_j : HasFourTuple rj.state := by
                cases hstj : rj.state with
                | Closed => exact absurd hstj hne_cl
                | Listen => exact absurd (hrm_j.listen_sync hstj).1 hnot_lis
                | _ => trivial
              have hja : j ≠ at_ := by
                intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                obtain rfl := Option.some.inj (ok_inj hr2); rw [hcl] at hft_j; exact hft_j
              have hends_eq : rj.ends = ends := endsToPair_inj ((hrm_j.pair_eq hft_j).trans hmem_tcb.symm)
              exact absurd (hbc_c_iff.mpr ⟨j, rj, hja, hsj, hft_j, hends_eq⟩) (by decide)
            · cases hmem_tcb
        · rename_i hne_st
          simp only [List.mem_singleton] at hmem_tcb
          have hft_j : HasFourTuple rj.state := by
            cases hstj : rj.state with
            | Closed => exact absurd hstj hne_cl
            | Listen =>
              exfalso; apply hne_st
              change (phase c_last.agreed c_last.proto == .start) = true
              rw [hrm_j.phase_eq]; simp [rowPhase, hstj]
            | _ => trivial
          have hja : j ≠ at_ := by
            intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
            obtain rfl := Option.some.inj (ok_inj hr2); rw [hcl] at hft_j; exact hft_j
          have hends_eq : rj.ends = ends := endsToPair_inj ((hrm_j.pair_eq hft_j).trans hmem_tcb.symm)
          exact absurd (hbc_c_iff.mpr ⟨j, rj, hja, hsj, hft_j, hends_eq⟩) (by decide)
    · unfold recordAt stateOf at hmem_tcb
      simp [cs, hnm'_in, current] at hmem_tcb
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs n
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [hthl]
    refine hostReads_snoc_fresh_conn hreads nm tg inc hfresh rfl rfl rfl
      (fun h => by rw [hinc_proto] at h; cases h)
      ⟨(fun _ h => by cases h), (fun h => by simp [tg, Ev.addressed] at h),
        ⟨(fun _ _ _ h => by simp [tg, Ev.ends] at h), (by
          simp [tg, OpensOk, Ev.openCall, op, uc, inc, ends, hp_loc, hp_rem])⟩⟩
      hinc_ok trivial hht_le
      (fun nm' p hne hp => by
        have hst_eq : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).tcbs = [endsToPair ends] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          have hl0 : listens inc.log = false := rfl
          have ha0 : activeOpen inc.log = true := rfl
          rw [he0, hp0, hl0, ha0]; rfl
        rw [hst_eq, List.mem_singleton] at hp; subst hp
        exact hno_tcb_ends nm' hne)
      (fun _ _ _ _ p _ hp nm' hne => by
        rcases hp with hx | rfl
        · cases hx
        · exact hno_tcb_ends nm' hne)
      hrows0.handOffs_complete (by intro t h; cases h)
  -- `Kept`, `ClockInv`, `HostQueueInv`, `RowsInv`, `NotBeforeInv`, `DueInv`
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l); exact Nat.max_comm _ _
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
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathLimitOk_append hRel.kept.allowed.2.2.2.2.2.2 (by simp [ev, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, tg, xs, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, tg, op, uc, xs, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above, UserCall.toAsk, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      refine forall₂_append hRel.kept.up ?_
      change List.Forall₂ tcpReading.up
        [Told.answer (.Named { row := at_, generation := g }, [])]
        [Up.named (tcpNameId { row := at_, generation := row'.generation })]
      rw [hr'_gen]; exact List.Forall₂.cons rfl List.Forall₂.nil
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
  have hno_obl_new : NoPendingEndpointObligations tcpEndpointConfig defaultAgreed (entries inc.log) false := by
    rw [hinc_log]
    refine ⟨(fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ hi => by cases i <;> simp at hi),
      (fun i _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ _ _ _ _ hi => by cases i <;> simp at hi),
      (fun i _ hi => by cases i <;> simp at hi),
      (fun i _ hi => by cases i <;> simp at hi)⟩
  have hrm_new : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc := by
    refine TcpLayerTopFrame.rowMatchesInc_of_states [.SynSent] (List.mem_singleton.mpr hr'_st) ?_
    intro f off
    cases f <;> try exact absurd off (by decide)
    case orphan_release =>
      intro _ _ hasFin _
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
      exact hno_obl_new
    case sent_le_now =>
      exact fun _ _ => by rw [hinc_proto]; rfl
    case pair_eq =>
      exact fun _ => by rw [hr'_ends]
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
      exact fun _ => ⟨by rw [hinc_log]; rfl, fun _ => rfl⟩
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
    case unsent_syn_no_syns =>
      exact fun _ _ => by
          rw [hinc_proto, hr'_mwnd]; exact ⟨rfl, rfl, fun _ h _ => by cases h⟩
    case rcv_sync =>
      exact fun _ hns => False.elim (hns hr'_st)
    case rx_ack_window_sync =>
      exact fun _ => by rw [hinc_proto, hr'_hrx]; rfl
    case rx_urgent_sync =>
      exact fun _ hns => False.elim (hns hr'_st)
    case agreed_sync =>
      exact fun _ hns => False.elim (hns hr'_st)
    case our_syns_ws =>
      exact fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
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
           -- the fresh log (the open call alone) records no reduction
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
      exact fun _ => by rw [hr'_ends]; exact hv6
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
           fun _ t0 ht0 => by
             rw [hinc_proto] at ht0
             simp [lastKeepAliveTime, withPrefix, withPrefixAux, keepAliveForm] at ht0⟩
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
        conn.DEFAULT_CHALLENGE_INTERVAL_MS_eq, conn.TCP_FIN_TIMEOUT_MS]
    case retrans_sync =>
      exact fun _ hlt => by rw [hr'_una, hr'_max] at hlt; omega
    case probe_at_sync =>
      exact TcpLayerTopFrame.probeAt_far hr'_pfar
    case rto_sync =>
      exact fun _ => by
          rw [hinc_log]; dsimp only [inc]
          have hrt1 : (rtoAfter tcpEndpointConfig.rto defaultAgreed ([Entry.user t uc] : List (Entry Msg))).rto = 1000 := rfl
          have hrt2 : (rtoAfter tcpEndpointConfig.rto defaultAgreed ([Entry.user t uc] : List (Entry Msg))).shortSyn = false := rfl
          rw [hrt1, hrt2, hr'_rto_eq, hr'_sst]; exact ⟨le_rfl, rfl⟩
    case retrans_timer_ge_lastSend =>
      exact fun _ hne => False.elim (hne hr'_tr)
    case last_send_rto =>
      exact fun _ _ y _ _ hout _ => by
          rw [hinc_proto] at hout
          simp [outstanding, sndState, withPrefix, withPrefixAux, SndState.init] at hout
    case karn_sync =>
      exact fun _ =>
          ⟨(fun h => by rw [hr'_karn] at h; cases h),
           (fun _ _ _ _ _ _ _ _ _ y h1 h2 _ => by rw [hr'_una] at h1; rw [hr'_max] at h2; omega)⟩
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
      intro h
      simp [releasedIn, hinc_log, uc] at h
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
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by rw [hnames_eq]; exact List.mem_append_left _ hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
      passive_binding_sync := by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact hm.passive_binding_sync
      syn_recv_listen_carried := fun hsr hop => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact b5, b6, b7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by
        have hm0 := hm.in_names; rw [hnames_eq, List.mem_append, List.mem_singleton] at hm0
        exact hm0.resolve_right hne
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at a4; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
      passive_binding_sync := by have h' := hm.passive_binding_sync; rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at h'; exact h'
      syn_recv_listen_carried := fun hsr hop => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at b5; exact b5, b6, b7⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs0 l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      have hrm_old := hrm_other_back _ _ _ hne_id hm0
      simp only [cs', hne_id, ↓reduceIte, cs, hrm_old.in_names] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_old⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns deviceMtu mem laws s l n c0 →
      ActiveRowOwns deviceMtu mem laws s' (l ++ [ev]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    have hne_id : n ≠ nm := by rw [← hid]; exact hslot_ne_nm j rj hja hsj
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid, hrm_other n rj c0 hne_id hm0⟩
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    obtain ⟨_, _, _, h2, -⟩ := hRel.host_queue.pending_reports_match
    have hrow_nil : rowPendingReports row = [] := by
      by_contra hne; have ht := (h2 at_ row hslot).mpr hne; rw [hrep0] at ht; cases ht
    exact hr'_rep.trans hrow_nil.symm
  obtain ⟨complete, recipient, floor⟩ := hrows0.fresh_name_handoff_frame
    (s' := s') (cs' := cs') hfresh hthl
    (by intro t same; cases same)
    (by
      intro n member
      have ne : n ≠ nm := fun eq => hfresh (eq ▸ member)
      simp [cs', ne, cs, member])
    (by
      intro j rj c0 active
      rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨_, oldActive⟩
      · exact Or.inl ⟨rfl, hr'_ftw⟩
      · exact Or.inr oldActive)
  have assembled : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧ DueInv deviceMtu mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_⟩
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows0.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
          handOffs_complete := complete
          handoff_recipient := recipient
          handoff_isn_floor := floor
          gen_mono := fun j g' hmem => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hold | heq
            · have := hrows0.gen_mono j g' hold; show g'.val ≤ g.val; omega
            · have hinj := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
              exact (congrArg (·.val) (hinj.trans hr'_gen)).le

          rows := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · refine (hrows0.rows at_ row hslot).frame
                [.coldMask, .coldTx, .coldRx, .state, .closeReport, .sendFin, .sendUna, .sendIss,
                  .sendMax, .sendLen, .recvFin, .recvNext, .recvEdge, .recvLen, .r2Syn, .ends,
                  .tsOffset, .receiveShift, .scaling, .earlyLen, .offerTimestamps, .activeTsOffer,
                  .stamps] ?_ ?_
              · row_same; exact TcpLayerTopHandshakeOpenMtu.open_active_mtu_next_rtt_config _ _ _ _ hoa
              · row_rest
                case coldMaskSound => exact hcms'
                case liveNoReset => exact fun _ => hr'_rst.trans hrst
                case liveNoCloseReport => exact fun _ => hr'_rep_cl
                case estFinNone =>
                  exact fun established => by rw [hr'_st] at established; cases established
                case estRecvFin =>
                  exact fun established => by rw [hr'_st] at established; cases established
                case retransLimitsWf =>
                  rw [hr'_r2s]
                  rewrite [conn.RetransLimits.DEFAULT_eq]
                  rewrite [conn.MIN_R2_SYN_MS_eq]
                  rfl
                case synUnaIssSync =>
                  exact fun _ => ⟨fun _ => by rw [hr'_una, hr'_iss],
                    fun _ => Or.inl hr'_st⟩
                case tsOffsetSync => exact TsOffsetSync.of_not_may hr'_noOffer
                case receiveShiftSync =>
                  exact fun _ => by
                    rw [hr'_st]; exact hr'_rsh_eq.trans (hrows0.rx_shift_eq at_ row hslot)
                case preSyncClean =>
                  exact ⟨(fun h => by rw [hr'_st] at h; cases h),
                    (fun h => by rw [hr'_st] at h; cases h),
                    (fun _ => ⟨hr'_rfin, hr'_rbl, by rw [hr'_max, hr'_iss]; omega,
                      hr'_rsh_eq.trans (hrows0.rx_shift_eq at_ row hslot), hr'_el⟩)⟩
                case sendMaxLeBuf =>
                  exact fun _ => by
                    change row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
                      (match row'.send.fin with
                      | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0
                      | _ => 0)
                    simp [textStart, hr'_max, hr'_iss, hr'_una, hr'_sbl, hr'_sfin]
            · exact hrows0.rows j rj hsj
          reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              simp [inc] at hcar
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              exact hrows0.reopen_no_syn_data n hn_old c0 hc0 y m hcar
          all_syns_ws := fun n hn c0 hc0 hnc => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exact ⟨(fun _ h1 => by rw [hinc_proto] at h1; cases h1),
                (fun _ h1 => by rw [hinc_proto] at h1; cases h1)⟩
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              exact hrows0.all_syns_ws n hn_old c0 hc0 hnc
          listen_start_clean := fun n hn c0 hc0 hns => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso
              have hfr : nextStart inc.toConn = .fresh := rfl
              rw [hfr] at hns; cases hns
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              exact hrows0.listen_start_clean n hn_old c0 hc0 hns
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · have hwf := hrows0.slot_wf at_ row hslot
              refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.recv_storage), (by rw [hr'_sbs]; exact hwf.send_storage),
                (by rw [hr'_er]; exact hwf.early_rows), (by rw [hr'_sr]; exact hwf.sacked_rows),
                ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT_eq]),
                Or.inl hr'_ka, Or.inl hr'_ut,
                (by rw [hr'_set]; exact conn.Settings.DEFAULT_keep_alive_bounds.1),
                (by rw [hr'_set]; exact conn.Settings.DEFAULT_keep_alive_bounds.2),
                (by
                  simp [hr'_idl, hr'_ka, hr'_ut]),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ?_),
                by
                  have cleared := TcpLayerTopHandshakeOpenMtu.open_active_mtu_flight _ _ _ _ hoa
                  exact (FlightSlotWf.of_cleared (runsLaw laws) _ _ _ _ _).of_eq cleared⟩
              · refine ⟨by rw [hr'_rbs]; exact hwf.recv_ring.1, by rw [hr'_rbl]; exact Nat.zero_le _,
                  fun hpos => by rw [hr'_rbst]; exact hpos, fun _ => ⟨by simp [hr'_rbst], by simp [hr'_rbl]⟩⟩
              · refine ⟨by rw [hr'_sbs]; exact hwf.send_ring.1, by rw [hr'_sbl]; exact Nat.zero_le _,
                  fun hpos => by rw [hr'_sbst]; exact hpos, fun _ => ⟨by simp [hr'_sbst], by simp [hr'_sbl]⟩⟩
              · exact
                  { len_le := by rw [hr'_sl]; exact Nat.zero_le _
                    apart := by rw [hr'_sl]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_sl] at hx; simp [TcpLayerSackInv.boardOf] at hx }
              · exact
                  { len_le := by rw [hr'_el]; exact Nat.zero_le _
                    apart := by rw [hr'_el]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_el] at hx; simp [TcpLayerSackInv.boardOf] at hx }
              · exact ⟨by rw [hr'_iss], by rw [hr'_iss, hr'_una], by rw [hr'_una, hr'_nxt],
                  by rw [hr'_nxt, hr'_max], by rw [hr'_max]; simp [seq.CYCLE_eq, seq.LIMIT_eq],
                  ⟨by rw [hr'_max, hr'_una, hr'_sfin]; simp [finRoom],
                   by apply sendCeil_of_cycle; unfold sendEnd textStart; rw [hr'_iss, hr'_una, hr'_sbl, hr'_sfin]; simp [seq.CYCLE_eq, seq.LIMIT_eq]⟩,
                  by rw [hr'_wnd]; simp, by rw [hr'_mwnd]; simp,
                  hr'_ss_le, hr'_rsh_le,
                  by rw [hr'_irs], by rw [hr'_irs, hr'_rnxt], by rw [hr'_rnxt, hr'_redg],
                  by rw [hr'_redg, hr'_rnxt]; simp, by rw [hr'_redg, hr'_rnxt]; simp,
                  by rw [hr'_redg]; simp [seq.CYCLE_eq, seq.LIMIT_eq],
                  hr'_rc_val, hr'_rt_bnd, hr'_rto_lo, hr'_rto_hi,
                  by rw [hr'_kaf, hr'_now], by rw [hr'_unas, hr'_now],
                  by rw [hr'_os, hr'_now], by rw [hr'_lh, hr'_now],
                  hr'_txm, hr'_cgwf, (fun _ hfin => by rw [hr'_sfin] at hfin; cases hfin),
                  by rw [hr'_redg, hr'_rnxt]; simp, Or.inl hr'_ps,
                  inc, (by change (cs' nm).getLast? = some inc; simp [cs']), hrm_new, by omega⟩
            · have hwf := hrows0.slot_wf j rj hsj
              have hne_id := hslot_ne_nm j rj hja hsj
              refine { hwf with
                  listener := ?_
                  connected := ?_ }
              · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.listener hl
                exact ⟨hw, c0, by simp [cs', hne_id, cs, hm.in_names, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
              · intro hft
                rcases hwf.connected hft with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                  c0, by simp [cs', hne_id, cs, hm.in_names, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            have hn_new := hn
            have hc0_new := hc0
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso; exact hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hr'_st]; simp, rfl, hrm_new⟩
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              have hcs : cs' n = cs0 n := by simp [cs', hnn, cs, hn_old]
              obtain ⟨hend, hrest, -⟩ := hrows0.closed_inc_ended n hn_old c0 hc0
                (fun ho => hna (hown_mpr n c0 ho))
              exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest hreads'
                (by rw [hcs]; exact hrows0.reopen_no_syn_data n hn_old)
                (by rw [hcs]; exact hrows0.listen_start_clean n hn_old)
                (hrows0.all_syns_ws n hn_old c0 hc0)
                (host_time_le_latest_snoc (fun a ha ta hta => Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
                  (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)) rfl hlat_eq)
                hrec' hn_new hc0_new hend⟩
          unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1a, hs1⟩
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨h2a, hs2⟩
              · exact False.elim (hne rfl)
              · intro heq; rw [hr'_ends] at heq
                exact absurd (hbc_c_iff.mpr ⟨i2, r2, h2a, hs2, hft2, heq.symm⟩) (by decide)
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · intro heq; rw [hr'_ends] at heq
                exact absurd (hbc_c_iff.mpr ⟨i1, r1, h1a, hs1, hft1, heq⟩) (by decide)
              · exact hrows0.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
          reopen_saved_sync := fun j rj c0 ha hftw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
            · rw [hr'_ftw] at hftw; cases hftw
            · have hne_id := hslot_ne_nm j rj hja ha0.1
              have hres := hrows0.reopen_saved_sync j rj c0 ha0 hftw
              simpa [cs', hne_id, cs, ha0.2.2.2.in_names] using hres }
    · refine
        { rto_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; exact False.elim (hc hr'_tr)
            · exact hnb0.rto_floor j rj c0 ha0
          persist_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; exact False.elim (hc hr'_tp)
            · exact hnb0.persist_floor j rj c0 ha0
          persist_at_una := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; exact False.elim (hc hr'_tp)
            · dsimp only [s']; rw [hi_clk]
              exact (hnb0.persist_at_una j rj c0 ha0).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_st] at hc; cases hc
            · exact hnb0.time_wait_exact j rj c0 ha0
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨hr'_ttw, hr'_twf⟩
            · exact hnb0.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hne hr'_uta)
            · exact hnb0.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hid hr'_ti)
            · exact hnb0.idle_positive_and_eligible j rj hsj hid
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · refine ⟨by
                simp [hr'_ti, hr'_kaa, hr'_uta],
                fun _ => hr'_kow,
                fun _ => ⟨hr'_kaa, hr'_uta, hr'_kow⟩,
                (fun h => by rw [hr'_idl] at h; cases h), KaOwedDue.of_no hr'_kow⟩
            · exact hnb0.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨by rw [hr'_rcfg_eq]; simp, hr'_rcfg_eq⟩
            · exact hnb0.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · simp [hr'_tw, hr'_tr, hr'_ta, hr'_ttw, hr'_tp, hr'_ti]
            · exact hnb0.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hinc_proto] at hc; exact False.elim (hc rfl)
            · intro hne
              exact owedHeld_mono (hdue0.owed_conn_replies j rj c0 ha0 hne)
                (by dsimp only [s']; rw [hi_clk]; exact hclk_le)
          active_open_syn_due := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro _ _; exact Or.inl (Or.inl hr'_owes)
            · exact fun hss hnx => (hdue0.active_open_syn_due j rj c0 ha0 hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s']; rw [hi_clk]; dsimp only; omega)⟩)
          fin_queued_ready := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_sfin] at hq; cases hq
            · exact hdue0.fin_queued_ready j rj c0 ha0 hq
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hidx; cases hidx
            · obtain ⟨a1, a2, a3, hdisj⟩ := hdue0.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
              refine ⟨a1, a2, a3, ?_⟩
              rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl ⟨d2a, d2b, by dsimp only [s']; rw [hi_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by dsimp only; omega)⟩)
              · exact Or.inr (Or.inr d3)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at heo; cases heo
            · obtain ⟨hlt, hdisj⟩ := hdue0.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d3.clock_mono (by dsimp only; omega)))
          unacked_retransmit_armed := fun j rj c0 ha hlt => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exfalso
              change row'.send.una.val < row'.send.max.val at hlt
              rw [hr'_una, hr'_max] at hlt; omega
            · rcases hdue0.unacked_retransmit_armed j rj c0 ha0 hlt with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl (by dsimp only [s']; rw [hi_clk]; exact d2.clock_mono (by dsimp only; omega)))
              · exact Or.inr (Or.inr d3)
          zwp_armed := fun j rj c0 b ha hpw hlen => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hpw; cases hpw
            · obtain ⟨h1, h2⟩ := hdue0.zwp_armed j rj c0 b ha0 hpw hlen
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
            · rcases hdue0.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl d3))
              · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hns hr'_st)
            · rcases hdue0.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr (hr'_rst.trans hrst))
            · exact hdue0.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hnp hrm_new.no_pending_obl)
            · dsimp only [s']; rw [hi_rep]; exact hdue0.pending_report_pullable j rj c0 ha0 hnp }
  have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) := by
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
          exact hRel.open_first.fresh hfresh
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
          · clock_same
            case clockLe => dsimp only [s']; rw [hi_clk]; exact hclk_le
          · clock_rest
            case clock_lt_far => dsimp only [s']; rw [hi_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
            case non_decreasing => exact hnd'
            case clock_eq => dsimp only [s']; rw [hi_clk]; exact hclk_eq
            case host_time_le =>
              intro e he' ta hta
              dsimp only [s']; rw [hi_clk]
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
                subst hta; change t ≤ eff.val; rw [hclk_eq, hlat_eq]
            case row_now_le =>
              intro j rj hsj
              dsimp only [s']; rw [hi_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_now]
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
            case row_ecn_hold_clock =>
              intro j rj hsj
              dsimp only [s']; rw [hi_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact fun _ _ hold _ => by
                  rw [hr'_ecn] at hold
                  simp [conn.EcnState.OFF_eq] at hold
              · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
            case row_fresh_isn =>
              intro j rj hsj
              dsimp only [s']; rw [hi_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact FreshIsnClock.of_due hr'_isn
              · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le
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
              · exact hr'_repp
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hi_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              dsimp only [s'] at hf
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hr'_nega
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hi_adv]) j rj hsj
            pending_reports_match := by
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              have hrow_nil : rowPendingReports row = [] := by
                by_contra hne
                have := (h2 at_ row hslot).mpr hne
                rw [hrep0] at this; cases this
              refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · have hpt : rowPendingReports row' = [] := by
                    rw [hpend_eq, hrow_nil]
                  rw [hpt]; change row'.reports.pending = true ↔ [] ≠ []; simp [hr'_repp]
                · exact h2 j rj hsj
              · rw [h3 nm1 r1]; constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  have hja : j ≠ at_ := by
                    intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                    obtain rfl := Option.some.inj (ok_inj hr2); rw [hrow_nil] at hrp; cases hrp
                  exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · have hpt : rowPendingReports row' = [] := by
                      rw [hpend_eq, hrow_nil]
                    rw [hpt] at hrp; cases hrp
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ⟨cs', hreads', assembled.1, assembled.2.1, assembled.2.2⟩ }
  have forward : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hreads0 hrows0 hRel'.clock_inv hRel'.host_queue hreads' assembled.1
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
        exact ⟨by simp only [cs', distinct, ↓reduceIte, cs, matched.in_names], matched.in_names⟩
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
        have namedOld := named.resolve_right same
        simp only [cs', same, ↓reduceIte, cs, namedOld] at member
        exact ⟨namedOld, member, fun active => inactive (hown_mpr n c0 active)⟩
    · exact hRel'.kept.allowed.2.2.2.2.1
    · exact hRel'.kept.allowed.2.2.2.2.2.2
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row') := by
    rw [hrow']
    simp only [↓reduceIte]
  have containment : RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto defaultAgreed ([.user t uc] : List (Entry Msg))).estimate := by
    have empty : (RttProofs.tcp row'.rtt).estimate = none := by
      simp only [RttProofs.tcp, emptyEstimator, Option.map_none]
    rw [empty]
    change RttSpec.Precision.ContainsEstimate none none
    trivial
  exact ⟨g, row', back, ev, ⟨hg, hmut, hoa, rfl, hRel', forward⟩, rfl, selected, containment⟩

#print axioms step_fresh_open_active_with_estimator

end TcpLayerTopHandshakeOpen
