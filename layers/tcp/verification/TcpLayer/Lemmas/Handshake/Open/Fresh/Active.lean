import TcpLayer.Lemmas.Stream.Closed
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Handshake.Arrive.Base
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.OnTime
import TcpLayer.Lemmas.Handshake.Open.Listen
import TcpLayer.Lemmas.Data.RelOnTime
import Endpoints
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Open.TsOffset
import TcpLayer.Lemmas.Handshake.Open.FlushReset
import TcpLayer.Lemmas.ClockFrame
/-! # TcpLayerTopHandshakeOpen: the fresh active OPEN on a CLOSED slot without a reset -/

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

/-! ## Fresh active OPEN (`Closed` slot with `reset = None`) -/

theorem step_fresh_open_active_with_estimator {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hnet : network_of la ra = ok (some net))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (ts_off : U32)
    (hts_sync : ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296) :
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      (mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_active
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ends eff = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopRel mem laws config key
        { s_in with rows := back (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) }
        (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) ∧
      OnTime r l [ev] t t) ∧
      ev = .host (.conn (slotRecordId at_ row')
        ⟨none, some (.active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩),
          .entry (.user t (.openActive (some (tcpToAddr la)) false none))⟩) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row
        (back (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } })) at_ =
        ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto defaultAgreed
          ([.user t (.openActive (some (tcpToAddr la)) false none)] : List (Entry Msg))).estimate := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row⟩ := heq_in
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_in.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨row', rowFacts, emptyEstimator⟩ := open_active_full_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row ends eff href
  obtain ⟨hoa, hr'_st, hr'_gen, hr'_ends, hr'_op, hr'_now, hr'_owes, _, hr'_txm,
      hr'_ack, hr'_isn, hr'_rst, hr'_repp, hr'_iss, hr'_una, hr'_nxt, hr'_max, hr'_wnd, hr'_mwnd,
      hr'_sfin, hr'_sbs, hr'_sbst, hr'_sbl, hr'_irs, hr'_rnxt, hr'_redg, hr'_rbs, hr'_rbst, hr'_rbl,
      hr'_er, hr'_el, hr'_rfin, hr'_sr, hr'_sl, hr'_nag, hr'_idl, hr'_ad, hr'_ka, hr'_ut, hr'_kaa,
      hr'_uta, _, hr'_r2m, hr'_r2s, hr'_unas, hr'_r1a, hr'_nega, hr'_tos, hr'_hl, hr'_repen,
      hr'_ch, hr'_ecn, hr'_cc, hr'_ts, hr'_rsh_le, hr'_rsh_eq, _, _, hr'_tr, hr'_tp, hr'_ttw, hr'_ta,
      hr'_tw, hr'_cd⟩ := rowFacts
  obtain ⟨hcms', hr'_rep, hr'_rep_cl, hr'_rc_val, hr'_rcfg_eq, hr'_rt_bnd, hr'_rto_eq, hr'_sst,
      hr'_kaf, hr'_os, hr'_lh, hr'_ti, hr'_cgwf, hr'_ss0, hr'_stamps_off, hr'_kow, hr'_ftw, hr'_twf,
      hr'_ps, hr'_hrx, hr'_urg, hr'_prb, hr'_pa, hr'_karn, hr'_rmss_ok, hr'_ag_ecn, hr'_set, hr'_pfar⟩ :=
    open_active_extra_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' ends eff hcl href hoa
  let row_ts : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  have hr'_rto_lo : 1000 ≤ row'.rtt.rto.val := by omega
  have hr'_rto_hi : row'.rtt.rto.val ≤ 60000 := by omega
  have hr'_ss_le : row'.agreed.send_shift.val ≤ 14 := by simp [hr'_ss0]
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row_ts) }
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row_ts
  have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some row_ts) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  -- Clean witness `cs` outside `names (toHostLog l)` so `recordAt cs` is empty for non-names
  obtain ⟨cs0, hreads0, hrows0, hnb0, hdue0⟩ := hRel.witness
  let cs : Nat → List (Inc Msg) := fun n => if n ∈ names (toHostLog l) then cs0 n else []
  have hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs :=
    hostReads_clean hreads0
  have hcs_mem : ∀ n, n ∈ names (toHostLog l) → cs n = cs0 n := fun n hn => by simp [cs, hn]
  -- Fresh record `nm` and singleton incarnation `inc`
  let nm : Nat := slotRecordId at_ row'
  let op : HostForm.Opens := .active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩
  let uc : UserCall := .openActive (some (tcpToAddr la)) false none
  let tg : Tagged Msg := ⟨none, some op, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
    .up (.answer (.Named { row := at_, generation := row'.generation }, out))]
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t uc)],
      agreed := defaultAgreed, pair := endsToPair ends }
  have hinc_log : entries inc.log = [.user t uc] := rfl
  have hinc_proto : inc.proto = [] := rfl
  have hgen_val : row'.generation.val = row.generation.val + 1 := by
    rw [hr'_gen]; exact wrapping_add_one_of_ne_max row.generation hgen
  have hfresh : nm ∉ names (toHostLog l) := by
    intro hmem; have hle := hrows0.gen_mono at_ row row'.generation hslot hmem; omega
  obtain ⟨hp_loc, hp_rem, hp_net, hnet_la⟩ := network_of_facts lp rp hnet
  obtain ⟨-, -, hrem_valid⟩ := open_active_refusal_none_facts row ends href
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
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
        have hown : ActiveRowOwns mem laws s l nm' c_last := by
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
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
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
      (fun _ _ _ _ haw _ => by
        have hl_nil : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).listening = [] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          have hl0 : listens inc.log = false := rfl
          have ha0 : activeOpen inc.log = true := rfl
          rw [he0, hp0, hl0, ha0]; rfl
        rw [hl_nil] at haw; cases haw)
      (fun _ _ _ _ p _ hp nm' hne => by
        rcases hp with hx | rfl
        · cases hx
        · exact hno_tcb_ends nm' hne)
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
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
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
        [Told.answer (.Named { row := at_, generation := row'.generation }, out)]
        [Up.named (tcpNameId { row := at_, generation := row'.generation })]
      exact List.Forall₂.cons rfl List.Forall₂.nil
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [xs, downs, ev, he, tg, CallsEv.down, HostEv.down, Tagged.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row_ts = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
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
  have hrm_new : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row_ts inc := by
    refine rowMatchesInc_set_ts_offset ts_off
      (TcpLayerTopFrame.rowMatchesInc_of_states [.SynSent] (List.mem_singleton.mpr hr'_st) ?_)
    intro f off
    cases f <;> try exact absurd off (by decide)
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
          rw [open_active_repair_partial _ _ _ _ (bufLaw laws) href hoa] at repair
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
        hr'_nag, hr'_cc, conn.Cc.DEFAULT, hr'_r2m, hr'_ut, hr'_ka,
        hr'_repen, hr'_tos, hr'_hl, hr'_op, hr'_set, conn.Settings.DEFAULT, conn.DEFAULT_R2_MS,
        TcpLayerTopTimersTickRow.seq_FAR_nat]
    case cong_sync =>
      exact fun _ hest => by
          rw [hinc_proto] at hest; simp [established, sndState, withPrefix, withPrefixAux, SndState.init] at hest
    case cubic_sync =>
      exact fun _ _ active => by
          simp [hr'_cc, conn.Cc.DEFAULT, congestion.Cubic.INITIAL] at active
    case ecn_sync =>
      exact fun _ =>
          ⟨(fun h => by rw [hinc_proto] at h; simp [ectEver, txs] at h),
           (fun h => by rw [hinc_proto] at h; simp [ecnMayMark, ourSyns, txs] at h),
           (fun h => by rw [hinc_proto] at h; simp [ecnRequired, txs] at h),
           (by rw [hinc_proto, hr'_ecn]; simp [eceOn, rxs, conn.EcnState.OFF]),
           (fun h => by rw [hinc_proto] at h; simp [cwrPending, withPrefix, withPrefixAux] at h),
           (fun h _ => by rw [hr'_ecn] at h; simp [conn.EcnState.OFF] at h),
           (fun h => by
             rw [hr'_una, TcpLayerTier1.eceDataEnd_of_fin_none hr'_sfin, hr'_max, hr'_ecn] at h
             simp [seq.CYCLE, conn.EcnState.OFF] at h),
           (fun _ _ _ _ hi => by
             have received := List.mem_of_getElem? hi
             rw [hinc_log, List.mem_singleton] at received
             cases received),
           (fun h => by
             rw [hr'_una, TcpLayerTier1.eceDataEnd_of_fin_none hr'_sfin, hr'_max, hr'_ecn] at h
             simp [seq.CYCLE, conn.EcnState.OFF] at h),
           (by rw [hr'_ecn]; simp [conn.EcnState.OFF]),
           -- the fresh log (the open call alone) records no reduction
           (fun _ off hoff => by
             rw [hinc_log, ← List.nil_append [Entry.user t uc], TcpLayerTopInv.lro_snoc_user] at hoff
             cases hoff)⟩
    case owed_sync =>
      exact fun _ r hr => by rw [hinc_proto] at hr; cases hr
    case receive_mss_ok =>
      exact fun _ => hr'_rmss_ok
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
        lastCall, tcpEndpointConfig, hr'_set, conn.Settings.DEFAULT, conn.DEFAULT_CHALLENGE_LIMIT,
        conn.DEFAULT_CHALLENGE_INTERVAL_MS]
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
           (fun _ _ _ _ _ _ _ _ _ y h1 h2 _ => by rw [hr'_una] at h1; rw [hr'_max] at h2; omega),
           (fun h => by rw [hr'_karn] at h; cases h)⟩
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
          (TcpLayerTopCloseArriveSpec.open_active_no_early_fin _ _ _ _ _ _ _ _ hoa)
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
    case early_last_newest =>
      exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [hr'_el]; rfl)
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
      (at_ = j ∧ row_ts = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs0 l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row_ts = nm from rfl, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      have hrm_old := hrm_other_back _ _ _ hne_id hm0
      simp only [cs', hne_id, ↓reduceIte, cs, hrm_old.in_names] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_old⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s' (l ++ [ev]) n c0 := by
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
  have assembled : RowsInv mem laws config key s' cs' (l ++ [ev]) ∧
      NotBeforeInv mem laws s' cs' (l ++ [ev]) ∧ DueInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_⟩
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows0.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · dsimp only [row_ts]
              rcases hmem with hold | heq
              · have := hrows0.gen_mono at_ row g hslot hold; omega
              · have hinj := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
                dsimp only at hinj; rw [hinj]
            · rcases hmem with hold | heq
              · exact hrows0.gen_mono j rj g hsj hold
              · exfalso; exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hcms'
            · exact hrows0.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hr'_rst.trans hrst
            · exact hrows0.live_no_reset j rj hsj hne
          live_no_close_report := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hr'_rep_cl
            · exact hrows0.live_no_close_report j rj hsj hne
          est_fin_none := fun j rj hsj established => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at established; cases established
            · exact hrows0.est_fin_none j rj hsj established
          est_recv_fin := fun j rj hsj established => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at established; cases established
            · exact hrows0.est_recv_fin j rj hsj established
          rx_shift_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rbs]; exact hrows0.rx_shift_eq at_ row hslot
            · exact hrows0.rx_shift_eq j rj hsj
          retrans_limits_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_r2s]
              unfold conn.RetransLimits.DEFAULT conn.MIN_R2_SYN_MS
              rfl
            · exact hrows0.retrans_limits_wf j rj hsj
          syn_una_iss_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨fun _ => by change row'.send.una = row'.send.iss; rw [hr'_una, hr'_iss],
                     fun _ => Or.inl hr'_st⟩
            · exact hrows0.syn_una_iss_sync j rj hsj hft
          ts_offset_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · dsimp only [row_ts]; rw [hr'_ends]; dsimp only [ends]; cases net <;> exact hts_sync
            · exact hrows0.ts_offset_sync j rj hsj hft
          receive_shift_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · dsimp only [row_ts]; rw [hr'_st]; exact hr'_rsh_eq.trans (hrows0.rx_shift_eq at_ row hslot)
            · exact hrows0.receive_shift_sync j rj hsj hft
          pre_sync_clean := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨(fun h => by rw [hr'_st] at h; cases h),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ⟨hr'_rfin, hr'_rbl, by rw [hr'_max, hr'_iss]; omega,
                  hr'_rsh_eq.trans (hrows0.rx_shift_eq at_ row hslot), hr'_el⟩)⟩
            · exact hrows0.pre_sync_clean j rj hsj
          send_max_le_buf := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · change row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
                (match row'.send.fin with
                | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0
                | _ => 0)
              simp [textStart, hr'_max, hr'_iss, hr'_una, hr'_sbl, hr'_sfin]
            · exact hrows0.send_max_le_buf j rj hsj hft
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
            · dsimp only [row_ts]
              have hwf := hrows0.slot_wf at_ row hslot
              refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.recv_storage), (by rw [hr'_sbs]; exact hwf.send_storage),
                (by rw [hr'_er]; exact hwf.early_rows), (by rw [hr'_sr]; exact hwf.sacked_rows),
                ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT]),
                Or.inl hr'_ka, Or.inl hr'_ut, (by
                  change row'.idle = .Off ↔
                    row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR
                  simp [hr'_idl, hr'_ka, hr'_ut]),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ?_)⟩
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
                  by rw [hr'_nxt, hr'_max], by rw [hr'_max]; simp [seq.CYCLE, seq.LIMIT],
                  ⟨by rw [hr'_max, hr'_una, hr'_sfin]; simp [finRoom],
                   by apply sendCeil_of_cycle; unfold sendEnd textStart; rw [hr'_iss, hr'_una, hr'_sbl, hr'_sfin]; simp [seq.CYCLE, seq.LIMIT]⟩,
                  by rw [hr'_wnd]; simp, by rw [hr'_mwnd]; simp,
                  hr'_ss_le, hr'_rsh_le,
                  by rw [hr'_irs], by rw [hr'_irs, hr'_rnxt], by rw [hr'_rnxt, hr'_redg],
                  by rw [hr'_redg, hr'_rnxt]; simp, by rw [hr'_redg, hr'_rnxt]; simp,
                  by rw [hr'_redg]; simp [seq.CYCLE, seq.LIMIT],
                  hr'_rc_val, hr'_rt_bnd, hr'_rto_lo, hr'_rto_hi,
                  by rw [hr'_kaf, hr'_now], by rw [hr'_unas, hr'_now],
                  by rw [hr'_os, hr'_now], by rw [hr'_lh, hr'_now],
                  hr'_txm, hr'_cgwf, (fun _ hfin => by rw [hr'_sfin] at hfin; cases hfin),
                  by rw [hr'_redg, hr'_rnxt]; simp, Or.inl hr'_ps,
                  inc, (by change (cs' nm).getLast? = some inc; simp [cs']), hrm_new, by dsimp only; omega⟩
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
              exfalso; exact hna ⟨at_, row_ts, (hslot_cases at_ row_ts).mpr (Or.inl ⟨rfl, rfl⟩),
                by dsimp only [row_ts]; rw [hr'_st]; simp, rfl, hrm_new⟩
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
          unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
            · rw [hr'_st] at hl1; cases hl1
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · rw [hr'_st] at hl2; cases hl2
              · exact hrows0.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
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
            · dsimp only [row_ts]
              refine ⟨by
                change row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val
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
            · change row'.timers.wake.val = min row'.timers.retransmit.val
                (min row'.timers.ack.val
                  (min row'.timers.time_wait.val (min row'.timers.persist.val row'.timers.idle.val)))
              simp [hr'_tw, hr'_tr, hr'_ta, hr'_ttw, hr'_tp, hr'_ti]
            · exact hnb0.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hinc_proto] at hc; exact False.elim (hc rfl)
            · exact hdue0.owed_conn_replies j rj c0 ha0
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
          exact hRel.open_first.fresh hfresh
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock, .rows] ?_ ?_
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
                  dsimp only [row_ts] at hold
                  rw [hr'_ecn] at hold
                  simp [conn.EcnState.OFF] at hold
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
                · have hpt : rowPendingReports row_ts = [] := by
                    change rowPendingReports row' = []; rw [hpend_eq, hrow_nil]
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
                  · have hpt : rowPendingReports row_ts = [] := by
                      change rowPendingReports row' = []; rw [hpend_eq, hrow_nil]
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
        exact False.elim (inactive ⟨at_, row_ts,
          (hslot_cases at_ row_ts).mpr (Or.inl ⟨rfl, rfl⟩),
          by dsimp only [row_ts]; rw [hr'_st]; simp, rfl, hrm_new⟩)
      · left
        have namedOld := named.resolve_right same
        simp only [cs', same, ↓reduceIte, cs, namedOld] at member
        exact ⟨namedOld, member, fun active => inactive (hown_mpr n c0 active)⟩
    · exact hRel'.kept.allowed.2.2.2.2.1
  have selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row_ts) := by
    rw [hrow']
    simp only [↓reduceIte]
  have containment : RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto defaultAgreed ([.user t uc] : List (Entry Msg))).estimate := by
    have empty : (RttProofs.tcp row'.rtt).estimate = none := by
      simp only [RttProofs.tcp, emptyEstimator, Option.map_none]
    rw [empty]
    change RttSpec.Precision.ContainsEstimate none none
    trivial
  exact ⟨row', back, ev, ⟨hmut, hoa, rfl, hRel', forward⟩, rfl, selected, containment⟩

theorem step_fresh_open_active {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hnet : network_of la ra = ok (some net))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (ts_off : U32)
    (hts_sync : ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296) :
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_active
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ends eff = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopRel mem laws config key
        { s_in with rows := back (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) }
        (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) ∧
      OnTime r l [ev] t t := by
  obtain ⟨result, back, event, facts, _⟩ := step_fresh_open_active_with_estimator
    now eff at_ la lp ra rp net data out row hRel heff heq_in hnet hslot hcl hrst
    hgen hrep0 hconf href ts_off hts_sync
  exact ⟨result, back, event, facts⟩

#print axioms step_fresh_open_active_with_estimator

/-- A fresh active OPEN with no reset to flush uses the actual prior
history's recovery certificate. The existing source walk supplies the
initial SYN row and its forward timing, including the timestamp offset. -/
theorem call_open_active_fresh {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (data out : Slice U8) (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net)) (hslot : SlotSome mem s row c)
    (hcl : c.state = .Closed) (hrst : c.reset = conn.Reset.None)
    (hgen : c.generation ≠ core.num.U64.MAX) (hrep0 : c.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s row
      { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal c
      { network := net, local_port := lp, remote_port := rp } = ok none)
    (howed : Tcp.owed_matches_ends mem s
      { network := net, local_port := lp, remote_port := rp } = ok false) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have ho : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c) := by
    obtain ⟨_, _, _, read⟩ := hslot
    exact read
  obtain ⟨reuse, hreus, reuse_iff⟩ := row_reusable_spec laws s row
  have canReuse : reuse = true := reuse_iff.mpr
    ⟨c, ho, hgen, hrep0, fun impossible => False.elim (impossible hrst)⟩
  rw [canReuse] at hreus
  obtain ⟨eff, hclk, heff, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by
    simpa [Tcp.connect_conflicts, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by
    simpa [Tcp.row_reusable, s1] using hreus
  have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by
    simpa [Tcp.owed_matches_ends, s1] using howed
  have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
    rw [← show c.incarnation.state = .Closed from hcl]
  obtain ⟨s_fl, hfl, heq_fl⟩ := flush_row_reset_none_spec laws.rows s1 row (Or.inr ⟨c, ho, hrst⟩)
  obtain ⟨ts_off, hts_off, hts_val⟩ := ts_offset_spec s_fl.key ends
  have hts_sync :
      ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296 := by
    have hkey_fl : s_fl.key = key := heq_fl.2.2.2.1.trans hRel.clock_inv.key_eq
    rw [hkey_fl] at hts_val; dsimp only [ends] at hts_val; cases net <;> exact hts_val
  obtain ⟨row', back, ev, hmut, hoa, hev_t, hRel'', hforward⟩ := step_fresh_open_active now eff row la lp ra rp net data out c
    hRel heff heq_fl hnet hslot hcl hrst hgen hrep0 hconf href ts_off hts_sync
  let row'' : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'') }
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Named { row := row, generation := row''.generation }, out), s'') :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows row = ok (some c) := ho
      rw [hs1]
      unfold Tcp.host_open_active
      rw [hnet, bind_ok]; dsimp only
      rw [hends, hrow1, bind_ok]; dsimp only
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show c.incarnation.state = .Closed from hcl]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [hc_cl_eq, href, bind_ok]; dsimp only
      rw [hreus1, bind_ok]; simp only [↓reduceIte]
      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfl, bind_ok, hts_off, bind_ok, hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hoa, bind_ok]
      simp only [bind_ok, uncurry_apply_pair]
      rfl)
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
  have hlat' : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now hev_t
  have hOT : OnTime r l [ev] t t := hforward
  exact ⟨(.Named { row := row, generation := row''.generation }, out), s'', [ev], hcall, hRel'', hAt, hOT⟩

#print axioms call_open_active_fresh

end TcpLayerTopHandshakeOpen
