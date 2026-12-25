import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Lemmas.OurSynsWs
import TcpLayer.Lemmas.Handshake.Open.Unended
import RfcFormTcpCalls.PathAndReceive
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.NoTuple
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Conn.SettingsDefault
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section OpenCalls

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopRowsInvPlusHost: the fresh passive open -/

/-- Fresh passive OPEN (`Closed` slot with `reset = None`) over `TcpTopInvPlus`,
exposing `(row', back, ev)` so both `call_open_passive_fresh_plus` and the
`Reset.Owed` flush+open branch compose cleanly. -/
theorem step_fresh_open_passive_plus
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data : Slice U8) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (heq_in : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_in { s with clock := eff })
    (hcb : bound_of bound = ok cb)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    ∃ (g : U64) (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      s_in.generation + 1#u64 = ok g ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_passive
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row lp cb g = ok (.Ok (), row') ∧
      ev = openedPassive { row := at_, generation := g } lp bound t ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu { s_in with rows := back (some row'), generation := g } (l ++ [ev])
        (h ++ [.above (.call (.OpenPassive at_ lp bound, data)),
               .up (.answer (.Named { row := at_, generation := g }, []))]) ∧
      OnTime r l [ev] t t := by
  have hgen_in : s_in.generation = s.generation := heq_in.generation
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row, -, hi_ck, ⟨-, hi_am, hi_dev⟩⟩ := heq_in
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_in.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨g, hg, hg_val⟩ := TcpLayerTopHandshakeOpen.next_generation_spec (hgen_in ▸ hgen)
  rw [hgen_in] at hg_val
  obtain ⟨res, row', hop, hop_cl, -, -⟩ := TcpLayerTopHandshakeConnSpecs.open_passive_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row lp cb g
  obtain ⟨rfl, hr'_st, hr'_lp, hr'_rp, hr'_bnd, hr'_op, hr'_gen, hr'_owes, hr'_now, hr'_nag, hr'_idl,
      hr'_ad, hr'_ka, hr'_ut, hr'_kaa, hr'_uta, hr'_ret, hr'_tos, hr'_hl, hr'_ch, hr'_ecn, hr'_cc,
      hr'_ts, hr'_rst, hr'_rep, hr'_tm, hr'_ack, hr'_sfin, hr'_rfin, hr'_sbs, hr'_sbst, hr'_sbl,
      hr'_rbs, hr'_rbst, hr'_rbl, hr'_er, hr'_el, hr'_sck, hr'_cd, hr'_kow, hr'_ftw, hr'_rcfg, hr'_lport, hr'_flight⟩ := hop_cl hcl
  obtain ⟨hcms', hr'_suna, hr'_smax, hr'_rnxt, hr'_redg, hr'_twf, hr'_ag, hr'_set⟩ :=
    TcpLayerTopHandshakeOpen.open_passive_cold_mask_sound _ _ _ _ row row' lp cb (.Ok ()) hcl hop
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row'), generation := g }
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  let nm : Nat := slotRecordId at_ row'
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let la : Option AddressesRoutes.Address := tcpBoundAddr bound
  let tg : Tagged Msg := ⟨none, some (.passive aw), .entry (.user t (.openPassive la))⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenPassive at_ lp bound, data)),
    .up (.answer (.Named { row := at_, generation := g }, []))]
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t (.openPassive la))],
      agreed := TcpLayerTopHandshakeOpen.defaultAgreed,
      pair := TcpLayerTopHandshakeOpen.passiveDummyPair lp cb }
  have hinc_log : entries inc.log = [.user t (.openPassive la)] := rfl
  have hinc_proto : inc.proto = [] := rfl
  obtain ⟨cs, hreads, ⟨hrows, hRec⟩, hnb, hdue⟩ := H.witness
  have hgen_val : row'.generation.val = s.generation.val + 1 := by rw [hr'_gen]; exact hg_val
  have hfresh : nm ∉ names (toHostLog l) := by
    intro hmem
    have hle := hrows.gen_mono at_ row'.generation hmem
    omega
  have hba_eq : boundToAddr cb = la := TcpLayerTopHandshakeOpen.boundToAddr_of_bound_of hcb
  obtain ⟨net_p, hnet_p, hnet_la⟩ := TcpLayerTopHandshakeOpen.passiveDummyPair_net lp cb
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig := by
    refine ⟨net_p, hnet_p, (fun e he0 => by simp [inc] at he0; subst he0; trivial), ?_⟩
    exact TcpLayerTopHandshakeTrace.endpointTraceUntimed_openPassive_singleton
      config.receive_bytes key net_p TcpLayerTopHandshakeOpen.defaultAgreed t la
      (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (H.clock_inv.host_time_le a ha ta hta)
      (by rw [H.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs n
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [hthl]
    refine TcpLayerTopHandshakeHostLog.hostReads_snoc_fresh_conn hreads nm tg inc hfresh rfl rfl rfl
      (fun h => by rw [hinc_proto] at h; cases h)
      ⟨(fun _ h => by cases h), (fun h => by simp [tg, Ev.addressed] at h),
        ⟨(fun _ _ _ h => by simp [tg, Ev.ends] at h), (by simp [tg, OpensOk, Ev.openCall, aw, la])⟩⟩
      hinc_ok trivial hht_le
      (fun _ p _ hp => by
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
      (fun _ _ _ _ _ h => by simp [tg] at h)
      hrows.handOffs_complete (by intro t h; cases h)
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopHandshakeSpecs.nonDecreasing_snoc_ev H.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t :=
    TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, H.clock_inv.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := H.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := H.kept.above
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact H.kept.allowed.2.1,
      by rw [hrep_eq]; exact H.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append H.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append H.kept.allowed.2.2.2.2.2.2 (by simp [ev, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, tg, xs, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, tg, aw, la, xs, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above, UserCall.toAsk, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      refine TcpLayerTopHandshakeSpecs.forall₂_append H.kept.up ?_
      change List.Forall₂ tcpReading.up
        [Told.answer (.Named { row := at_, generation := g }, [])]
        [Up.named (tcpNameId { row := at_, generation := row'.generation })]
      rw [hr'_gen]; exact List.Forall₂.cons rfl List.Forall₂.nil
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append H.kept.down
        (by simp [xs, downs, ev, he, tg, CallsEv.down, HostEv.down, Tagged.down])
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
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append,
      TcpLayerTopHandshakeHostLog.subLog_eq_nil_of_not_mem_names hfresh]
    simp [he, subLog]
  have hrow_nil : rowPendingReports row = [] := by
    obtain ⟨_, _, _, h2, -⟩ := H.host_queue.pending_reports_match
    by_contra hne; have := (h2 at_ row hslot).mpr hne; rw [hrep0] at this; cases this
  have hr'_rep_cl : row'.reports.close = conn.CloseReport.None := by
    have hcl0 : row.reports.close = conn.CloseReport.None := by
      cases h0 : row.reports.close <;> simp [rowPendingReports, h0] at hrow_nil ⊢
    rw [hr'_rep]; exact hcl0
  have hrm_new : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc := by
    refine TcpLayerTopFrame.rowMatchesInc_of_noTuple (by rw [hr'_st]; exact id) fun f gated off => ?_
    rw [hr'_st] at off
    cases f <;> try (first | exact absurd gated (by decide) | exact absurd off (by decide))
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
      exact fun _ h0 => by rw [hinc_proto] at h0; cases h0
    case no_pending_obl =>
      exact (TcpLayerTopHandshakeTrace.endpointFinished_openPassive_singleton (deviceMtu := deviceMtu)
        config.receive_bytes key net_p TcpLayerTopHandshakeOpen.defaultAgreed t la
        (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))).2.2.1
    case sent_le_now =>
      exact fun _ _ => by rw [hinc_proto]; rfl
    case phase_eq =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc_proto]; simp [rowPhase, hr'_st]; rfl
    case listening_eq =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc_log, hr'_st]; rfl
    case listen_sync =>
      exact fun _ =>
        ⟨rfl, by rw [hinc_log]; rfl, hinc_proto,
         by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl]
            simp [aw, hr'_bnd, hr'_lp, hba_eq, la],
         by intro e he0; rw [hinc_log, List.mem_singleton] at he0; subst he0; rw [hr'_bnd, hba_eq],
         by intro x hx; rw [hsub_nm] at hx; simp [inc] at hx; subst hx; rfl⟩
    case our_syns_ws => exact .none (by rw [hinc_proto]; rfl)
    case settings_sync =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc_log]
      simp [nagleOn, cubicOn, r2Now, r2AboveR1, userTimeoutNow, keepAliveNow, reportsOn,
        diffservNow, ttlNow, openedPassively, settingsNow, Settings.read, lastCall,
        tcpEndpointConfig, conn.Settings.DEFAULT_eq, conn.DEFAULT_R2_MS_eq, hr'_set, hr'_op,
        conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos,
        conn.Conn.hop_limit, seq.FAR_val]
    case path_room =>
      exact fun _ he0 => by rw [hinc_proto] at he0; cases he0
    case settings_reads =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc_log]
      simp [tsOfferSetting, challengeLimitNow, challengeIntervalNow, settingsNow, Settings.read,
        lastCall, tcpEndpointConfig, hr'_set, conn.Settings.DEFAULT_eq, conn.DEFAULT_CHALLENGE_LIMIT_eq,
        conn.DEFAULT_CHALLENGE_INTERVAL_MS_eq, conn.TCP_FIN_TIMEOUT_MS_eq]
    case probe_at_sync =>
      exact TcpLayerTopFrame.probeAt_far
        ((congrArg conn.RetransLimits.probe_at hr'_ret).trans (by rewrite [conn.RetransLimits.DEFAULT_eq]; rfl))
        (fun hf _ => by rw [hr'_st] at hf; exact hf.elim)
    case stream_closed =>
      exact StreamClosed.of_noCongEntries (by rw [hinc_log]; simp) (by rw [hinc_log]; simp)
    case passive_binding_sync =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      have hli : listens inc.log = true := by
        simp only [listens, hinc_log, lastCall]; rfl
      refine ⟨fun _ => ⟨lp, hr'_lport, ?_⟩, fun hf => absurd (hli.symm.trans hf) (by decide)⟩
      rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl]
      simp [aw, hr'_bnd, hba_eq, la]
    case release_orphaned =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      refine ⟨fun given => ?_, (TcpLayerTopHandshakeOpenMtu.open_passive_unended hop).1⟩
      rw [show releasedIn inc.log = false by simp [releasedIn, hinc_log]] at given
      cases given
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by rw [hnames_eq]; exact List.mem_append_left _ hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)]; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
      passive_binding_sync := by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)]; exact hm.passive_binding_sync
      syn_recv_listen_carried := fun hsr hop => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop
        exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)]; exact b5, b6, b7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by
        have hm0 := hm.in_names; rw [hnames_eq, List.mem_append, List.mem_singleton] at hm0
        exact hm0.resolve_right hne
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)] at a4; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
      passive_binding_sync := by have h' := hm.passive_binding_sync; rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)] at h'; exact h'
      syn_recv_listen_carried := fun hsr hop => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop
        exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)] at b5; exact b5, b6, b7⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns deviceMtu mem laws s l n c0 →
      ActiveRowOwns deviceMtu mem laws s' (l ++ [ev]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    have hne_id : n ≠ nm := by rw [← hid]; exact hslot_ne_nm j rj hja hsj
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid, hrm_other n rj c0 hne_id hm0⟩
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    unfold rowPendingReports; rw [hr'_rep]
  have hRec' : RecordsInv deviceMtu laws s' cs' := fun j rj hsj => by
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte]
      exact ⟨LastRecords.of_listen hr'_st, .of_listen hr'_st⟩
    · simp only [cs', hslot_ne_nm j rj hja hsj0, ↓reduceIte]
      exact hRec j rj hsj0
  have hht_le' : ∀ e ∈ toHostLog (l ++ [ev]), ∀ ta, e.time = some ta → ta ≤ r.latest (l ++ [ev]) := by
    intro e he' ta hta
    rw [hlat_eq]
    rw [hthl, List.mem_append, List.mem_singleton] at he'
    rcases he' with hmem | rfl
    · exact Nat.le_trans (H.clock_inv.host_time_le e hmem ta hta) (by rw [H.clock_inv.clock_eq]; exact ht_ge)
    · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact Nat.le_of_eq hta.symm
  obtain ⟨complete, recipient, floor⟩ := hrows.fresh_name_handoff_frame
    (s' := s') (cs' := cs') hfresh hthl
    (by intro t same; cases same)
    (by
      intro n member
      have ne : n ≠ nm := fun eq => hfresh (eq ▸ member)
      simp [cs', ne])
    (by
      intro j rj c0 active
      rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨_, oldActive⟩
      · exact Or.inl ⟨rfl, hr'_ftw⟩
      · exact Or.inr oldActive)
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) :=
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
      handOffs_complete := complete
      handoff_recipient := recipient
      handoff_isn_floor := floor
      paws_used := hrows.paws_used.fresh (nm := nm) (inc := inc)
        (fun n named => by
          rw [hnames_eq, List.mem_append, List.mem_singleton] at named
          exact named.symm)
        (by simp [cs']) (fun n ne _ => by simp [cs', ne]) rfl
      sends_covered := hrows.sends_covered.fresh (nm := nm) (inc := inc)
        (fun n named => by
          rw [hnames_eq, List.mem_append, List.mem_singleton] at named
          exact named.symm)
        (by simp [cs']) (fun n ne _ => by simp [cs', ne]) TcpProtoSpec.HostCalls.SendsCover.nil
      first_values := hrows.first_values.fresh (nm := nm) (inc := inc)
        (fun n named => by
          rw [hnames_eq, List.mem_append, List.mem_singleton] at named
          exact named.symm)
        (by simp [cs']) (fun n ne _ => by simp [cs', ne]) .nil
      names_given := fun n member => by
        rw [hnames_eq] at member
        rcases List.mem_append.mp member with old | new
        · obtain ⟨who, same, bounds⟩ := hrows.names_given n old
          refine ⟨who, same, bounds.1, ?_⟩
          show who.generation.val ≤ g.val
          omega
        · refine ⟨_, List.mem_singleton.mp new, ?_⟩
          show 0 < row'.generation.val ∧ row'.generation.val ≤ g.val
          rw [show row'.generation = g from hr'_gen]
          omega
      gen_given := fun _ => ⟨at_, by
        rw [hnames_eq]
        refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
        show tcpNameId { row := at_, generation := g } = slotRecordId at_ row'
        rw [← hr'_gen]; rfl⟩
      rows := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact
            { cold_mask_sound := by
                  exact hcms'
              live_no_reset := fun hne => by
                  rw [hr'_rst]; exact hrst
              live_no_close_report := fun hne => by
                  exact hr'_rep_cl
              est_fin_none := fun established => by
                  rw [hr'_st] at established; cases established
              est_recv_fin := fun established => by
                  rw [hr'_st] at established; cases established
              closed_fin_none := fun _ => hr'_sfin
              iss_lt := by
                  rw [TcpLayerTopHandshakeOpen.open_passive_send_iss _ _ _ _ hcl hop]
                  exact hrows.iss_lt at_ row hslot
              rx_shift_eq := by
                  rw [hr'_rbs]; exact hrows.rx_shift_eq at_ row hslot
              retrans_limits_wf := by
                  rw [hr'_ret]; (rewrite [conn.RetransLimits.DEFAULT_eq]; rewrite [conn.MIN_R2_SYN_MS_eq]); rfl
              next_rtt_default := by
                  rw [TcpLayerTopHandshakeOpen.open_passive_next_rtt_config _ _ _ _ hcl hop]
                  exact hrows.next_rtt_default at_ row hslot
              syn_una_iss_sync := fun hft => by
                  rw [hr'_st] at hft; exact False.elim hft
              ts_offset_sync := fun hft => by
                  rw [hr'_st] at hft; exact False.elim hft
              receive_shift_sync := fun hft => by
                  rw [hr'_st] at hft; exact False.elim hft
              pre_sync_clean := by
                  exact ⟨(fun h0 => by rw [hr'_st] at h0; cases h0),
                    (fun _ => ⟨hr'_sfin, hr'_rfin, hr'_rbl,
                      by rw [hr'_redg, hr'_rnxt]; exact (hrows.pre_sync_clean at_ row hslot).1 hcl⟩),
                    (fun h0 => by rw [hr'_st] at h0; cases h0)⟩
              send_max_le_buf := fun hft => by
                  rw [hr'_st] at hft; exact False.elim hft }
        · exact hrows.rows j rj hsj
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0; simp [inc] at hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n (hn.resolve_right hnn) c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          exact fun _ h1 => by rw [hinc_proto] at h1; cases h1
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n (hn.resolve_right hnn) c0 hc0 hnc
      listen_start_clean := fun n hn c0 hc0 hns => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          exfalso; have hfr : nextStart inc.toConn = .fresh := rfl; rw [hfr] at hns; cases hns
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.listen_start_clean n (hn.resolve_right hnn) c0 hc0 hns
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · have hwf := hrows.slot_wf at_ row hslot
          refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.recv_storage), (by rw [hr'_sbs]; exact hwf.send_storage),
            (by rw [hr'_er]; exact hwf.early_rows), (by rw [hr'_sck]; exact hwf.sacked_rows),
            ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT_eq]),
            Or.inl hr'_ka, Or.inl hr'_ut,
            (by rw [hr'_set]; exact conn.Settings.DEFAULT_keep_alive_bounds.1),
            (by rw [hr'_set]; exact conn.Settings.DEFAULT_keep_alive_bounds.2),
            (by simp [hr'_idl, hr'_ka, hr'_ut]),
            (fun h0 => by rw [hr'_st] at h0; cases h0),
            (fun _ => ⟨by simp [hr'_tm, conn.Timers.NONE_eq], inc,
              by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm_new, by omega⟩),
            (fun hft => by rw [hr'_st] at hft; exact False.elim hft),
                (by rw [hr'_flight]; exact FlightSlotWf.of_cleared _ _ _ _ _ _),
            TcpLayerTopHandshakeOpen.open_passive_initial_none _ _ _ _ hcl hop hwf.initial_none, fun _ => hr'_sbl⟩
          · refine ⟨by rw [hr'_rbs]; exact hwf.recv_ring.1, by rw [hr'_rbl]; exact Nat.zero_le _,
              fun hpos => by rw [hr'_rbst]; exact hpos, fun _ => ⟨by simp [hr'_rbst], by simp [hr'_rbl]⟩⟩
          · refine ⟨by rw [hr'_sbs]; exact hwf.send_ring.1, by rw [hr'_sbl]; exact Nat.zero_le _,
              fun hpos => by rw [hr'_sbst]; exact hpos, fun _ => ⟨by simp [hr'_sbst], by simp [hr'_sbl]⟩⟩
          · have hsb := hwf.sack_board; unfold TcpLayerSackInv.SackBoardInv at hsb ⊢
            rw [hr'_sck, hr'_suna, hr'_smax]; exact hsb
          · exact { len_le := by rw [hr'_el]; exact Nat.zero_le _
                    apart := by rw [hr'_el]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_el] at hx; simp [TcpLayerSackInv.boardOf] at hx }
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine { hwf with
              listener := ?_
              connected := ?_ }
          · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.listener hl
            exact ⟨hw, c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft
            rcases hwf.connected hft with
              ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
               a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
              a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
              c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hna => by
        have hn_new := hn; have hc0_new := hc0
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          exfalso; exact hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
            by rw [hr'_st]; simp, rfl, hrm_new⟩
        · simp only [cs', hnn, ↓reduceIte] at hc0
          have hn_old := hn.resolve_right hnn
          have hcs : cs' n = cs n := by simp [cs', hnn]
          obtain ⟨hend, hrest, -⟩ := hrows.closed_inc_ended n hn_old c0 hc0 (fun ho => hna (hown_mpr n c0 ho))
          exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest_local hreads'
            (by rw [hcs]; exact hrows.reopen_no_syn_data n hn_old)
            (by rw [hcs]; exact hrows.listen_start_clean n hn_old)
            (hrows.all_syns_ws n hn_old c0 hc0) hht_le' hrec' hn_new hc0_new hend⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
        · rw [hr'_st] at hft1; exact False.elim hft1
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
          · rw [hr'_st] at hft2; exact False.elim hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · rw [hr'_ftw] at hftw; cases hftw
        · have hne_id := hslot_ne_nm j rj hja ha0.1
          simpa [cs', hne_id] using hrows.reopen_saved_sync j rj c0 ha0 hftw }
  have hnb' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) :=
    { rto_floor := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; simp [hr'_tm, conn.Timers.NONE_eq] at hc
        · exact hnb.rto_floor j rj c0 ha0
      persist_floor := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; simp [hr'_tm, conn.Timers.NONE_eq] at hc
        · exact hnb.persist_floor j rj c0 ha0
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; simp [hr'_tm, conn.Timers.NONE_eq] at hc
        · dsimp only [s']; rw [hi_clk]; exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le
      time_wait_exact := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; rw [hr'_st] at hc; cases hc
        · exact hnb.time_wait_exact j rj c0 ha0
      time_wait_only := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact ⟨by simp [hr'_tm, conn.Timers.NONE_eq], hr'_twf⟩
        · exact hnb.time_wait_only j rj hsj hne
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim (hne hr'_uta)
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hid => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · simp [hr'_tm, conn.Timers.NONE_eq] at hid
        · exact hnb.idle_positive_and_eligible j rj hsj hid
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · refine ⟨by simp [hr'_tm, conn.Timers.NONE_eq, hr'_kaa, hr'_uta],
            fun _ => hr'_kow, fun _ => ⟨hr'_kaa, hr'_uta, hr'_kow⟩, (fun h0 => by rw [hr'_idl] at h0; cases h0),
            KaOwedDue.of_no hr'_kow⟩
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_rcfg]; exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · simp [hr'_tm, conn.Timers.NONE_eq]
        · exact hnb.timers_wake_eq j rj hsj }
  have hdue' : DueInv deviceMtu mem laws s' cs' (l ++ [ev]) :=
    { owed_conn_replies := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; rw [hinc_proto] at hc; exact False.elim (hc rfl)
        · intro hne
          exact owedHeld_mono (hdue.owed_conn_replies j rj c0 ha0 hne)
            (by dsimp only [s']; rw [hi_clk]; exact hclk_le)
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hr'_st] at hss; cases hss
        · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s']; rw [hi_clk]; dsimp only; omega)⟩)
      fin_queued_ready := fun j rj c0 ha hq => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hr'_sfin] at hq; cases hq
        · exact hdue.fin_queued_ready j rj c0 ha0 hq
      text_kept := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact .of_empty (by rw [hr'_sbl]; rfl)
        · exact hdue.text_kept j rj c0 ha0
      resend_kept := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact .of_state (by rw [hr'_st]; nofun)
        · exact (hdue.resend_kept j rj c0 ha0).mono (by dsimp only [s']; rw [hi_clk]; exact hclk_le)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc_proto] at hidx; cases hidx
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, by dsimp only [s']; rw [hi_clk]; exact hdef.imp TcpLayerTopHandshakeStatusSet.ackDeferredBelow_append_left (fun hle => by dsimp only; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc_proto] at heo; cases heo
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d3.clock_mono hclk_le))
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inr (Or.inr hr'_st)
        · rcases hdue.unacked_retransmit_armed j rj c0 ha0 hlt with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl (by dsimp only [s']; rw [hi_clk]; exact d2.clock_mono hclk_le))
          · exact Or.inr (Or.inr d3)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc_proto] at hpw; cases hpw
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d4.clock_mono hclk_le)))
          · rcases h2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d3.clock_mono hclk_le))
      window_waits := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact .of_opening ha.2.2.2 (.inl hr'_st)
        · exact hdue.window_waits j rj c0 ha0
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
  have hPlus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) :=
    { kept := hKept'
      only_logged := by
        rw [hthl]
        exact H.only_logged.append (OnlyLogged.entry rfl)
      opened := by
        rw [hthl]
        exact H.opened.append (NoOpenOrTimer.conn (by intro _ _ _ _ equal; cases equal))
      clock_inv := by
        refine H.clock_inv.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
        · clock_same
          case clockLe => dsimp only [s']; rw [hi_clk]; exact hclk_le
        · clock_rest
          case clock_lt_far => dsimp only [s']; rw [hi_clk, heff]; exact H.clock_inv.max_call_lt_far now
          case non_decreasing => exact hnd'
          case clock_eq => dsimp only [s']; rw [hi_clk]; exact hclk_eq
          case host_time_le =>
            intro e he' ta hta
            dsimp only [s']; rw [hi_clk]
            rw [hthl, List.mem_append, List.mem_singleton] at he'
            rcases he' with hmem | rfl
            · exact Nat.le_trans (H.clock_inv.host_time_le e hmem ta hta) hclk_le
            · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
              subst hta; change t ≤ eff.val; rw [hclk_eq, hlat_eq]
          case row_now_le =>
            intro j rj hsj
            dsimp only [s']; rw [hi_clk]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_now]; exact Nat.le_trans (H.clock_inv.row_now_le at_ row hslot) hclk_le
            · exact Nat.le_trans (H.clock_inv.row_now_le j rj hsj) hclk_le
          case row_ecn_hold_clock =>
            intro j rj hsj
            dsimp only [s']; rw [hi_clk]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · intro hft; rw [hr'_st] at hft; exact False.elim hft
            · exact (H.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
          case row_fresh_isn =>
            intro j rj hsj
            dsimp only [s']; rw [hi_clk]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact FreshIsnClock.of_no_four fun hft => by rw [hr'_st] at hft; exact hft
            · exact (H.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le
      host_queue :=
        { owed_match := by
            obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := H.host_queue.owed_match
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
            · exact H.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
          deferred_row_logged := fun j rj hsj hne hcd => by
            dsimp only [s']; rw [hi_da]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hcd hr'_cd)
            · exact List.mem_append_left _ (H.host_queue.deferred_row_logged j rj hsj hne hcd)
          deferred_tw_live := fun j rj hsj hne hcd => by
            dsimp only [s']; rw [hi_da]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hcd hr'_cd)
            · deferred_tw (H.host_queue.deferred_tw_live j rj hsj hne hcd)
          deferred_owed_imp := fun hne => by
            dsimp only [s'] at hne ⊢; rw [hi_ol]; exact H.host_queue.deferred_owed_imp (by rwa [← hi_dm])
          deferred_mask_bits := by dsimp only [s']; rw [hi_dm]; exact H.host_queue.deferred_mask_bits
          deferred_at_far := fun hz => by
            dsimp only [s'] at hz ⊢; rw [hi_da]; exact H.host_queue.deferred_at_far (by rwa [← hi_dm])
          reports_owed_sound := fun hf j rj hsj => by
            dsimp only [s'] at hf
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rep]; exact hrep0
            · exact H.host_queue.reports_owed_sound (by rwa [← hi_rep]) j rj hsj
          advice_owed_sound := fun hf j rj hsj => by
            dsimp only [s'] at hf
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_ret]; rewrite [conn.RetransLimits.DEFAULT_eq]; rfl
            · exact H.host_queue.advice_owed_sound (by rwa [← hi_adv]) j rj hsj
          pending_reports_match := by
            obtain ⟨prs, h1, hnd_p, h2, h3⟩ := H.host_queue.pending_reports_match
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
      witness := ⟨cs', hreads', ⟨hrows', hRec'⟩, hnb', hdue'⟩ }
  have forward : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      H.clock_inv hreads hrows hPlus'.clock_inv hPlus'.host_queue hreads' hrows'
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
        exact False.elim (inactive ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
          by rw [hr'_st]; simp, rfl, hrm_new⟩)
      · left
        simp only [cs', same, ↓reduceIte] at member
        exact ⟨named.resolve_right same, member, fun active => inactive (hown_mpr n c0 active)⟩
    · exact hPlus'.kept.allowed.2.2.2.2.1
    · exact hPlus'.kept.allowed.2.2.2.2.2.2
  exact ⟨g, row', back, ev, hg, hmut, hop,
    by simp only [ev, he, nm, slotRecordId, hr'_gen]; rfl, hPlus', forward⟩

end OpenCalls
end TcpLayerTopRowsInvPlusHost
