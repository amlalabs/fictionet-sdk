import TcpLayer.Lemmas.OurSynsWs
import TcpLayer.Lemmas.Handshake.Open.Unended
import TcpLayer.Lemmas.DeviceMtu.Fresh
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.User.OpenPassiveRefusal
import TcpLayer.Top.Join.ResolutionHost.HostOpen
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync

/-! Passive OPEN under `TcpEventMtuOpenRel`:
`TcpEventMtuOpenRel.step_open_passive` runs native `Tcp.host_call ... (.OpenPassive ...)`
on a fresh closed slot, creates a `Listen` row without committing MSS to `device_mtu`
yet (the listener can be opened either before or after `Tcp.set_device_mtu`, and copies
the live device MTU when a peer SYN is accepted), and preserves every unaffected slot
`j ≠ at_` verbatim. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpDeviceMtu

section PassiveOpenStep

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}

/-- Passive OPEN under `TcpEventMtuOpenRel`: native `Tcp.host_call ... (.OpenPassive ...)`
creates a `Listen` row without committing MSS to `device_mtu` yet (the listener can be
opened before or after `Tcp.set_device_mtu`, and copies MSS when a SYN is accepted). -/
theorem TcpEventMtuOpenRel.step_open_passive
    {initMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s dynLog h)
    (now : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data : Slice U8) (row : conn.Conn Bf Rn)
    (hcb : bound_of bound = ok cb)
    (memory : Tcp.has_memory mem s at_ = ok true)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false) :
    let curMtu := effectiveMtu initMtu dynLog
    ∃ (g : U64) (row' : conn.Conn Bf Rn) (s' : Tcp M Bf Rn Rw Ow) (ev : CallsEv Msg),
      Tcp.host_call mem s now (.OpenPassive at_ lp bound) =
        ok (.Named { row := at_, generation := g }, s') ∧
      s'.device_mtu = curMtu ∧
      SlotSome mem s' at_ row' ∧
      row'.incarnation.state = .Listen ∧
      row'.ends.local_port = lp ∧
      row'.bound = cb ∧
      (∀ j rj, j ≠ at_ → (SlotSome mem s' j rj ↔ SlotSome mem s j rj)) ∧
      TcpEventMtuOpenRel mem laws config key cookieKey initMtu s'
        (dynLog ++ [.settle (.base ev)])
        (h ++ [.above (.call (.inl (.OpenPassive at_ lp bound, data))),
               .up (.answer (.inl (.Named { row := at_, generation := g }, [])))]) := by
  let curMtu := effectiveMtu initMtu dynLog
  let l := project (projectDynamicMtu dynLog)
  let r := tcpHostForm (config.along dynLog).receive_bytes 0#u32 key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s at_
  have hbreus : breus = true := hreus_iff.mpr ⟨row, hrow_s, hgen, hrep0, fun imp => absurd hrst imp⟩
  rw [hbreus] at hreus
  obtain ⟨refusal, refused, -, -⟩ := TcpLayerTopHandshakeOpen.open_passive_refusal_spec row
  have noRefusal : refusal = none := by
    simp only [TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal] at refused
    rw [show row.incarnation.state = .Closed from hcl] at refused
    exact (ok_inj refused).symm
  rw [noRefusal] at refused
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have memory1 : Tcp.has_memory mem s1 at_ = ok true := memory
  have hreus1 : Tcp.row_reusable mem s1 at_ = ok true := by
    simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
  obtain ⟨s_fl, hfl, heq_fl, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.flush_row_reset_none_spec laws.rows s1 at_ (Or.inr ⟨row, hrow_s, hrst⟩)
  have ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt,
      hi_row, hi_gen, hi_ck, _, hi_dev, _⟩ := heq_fl
  have hgen_fl : s_fl.generation = s.generation := hi_gen
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_fl.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨g, hg, hg_val⟩ := TcpLayerTopHandshakeOpen.next_generation_spec (hgen_fl ▸ hgen)
  rw [hgen_fl] at hg_val
  obtain ⟨res, row', hop, hop_cl, -, -⟩ := TcpLayerTopHandshakeConnSpecs.open_passive_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row lp cb g
  obtain ⟨rfl, hr'_st, hr'_lp, hr'_rp, hr'_bnd, hr'_op, hr'_gen, hr'_owes, hr'_now, hr'_nag, hr'_idl,
      hr'_ad, hr'_ka, hr'_ut, hr'_kaa, hr'_uta, hr'_ret, hr'_tos, hr'_hl, hr'_ch, hr'_ecn, hr'_cc,
      hr'_ts, hr'_rst, hr'_rep, hr'_tm, hr'_ack, hr'_sfin, hr'_rfin, hr'_sbs, hr'_sbst, hr'_sbl,
      hr'_rbs, hr'_rbst, hr'_rbl, hr'_er, hr'_el, hr'_sck, hr'_cd, hr'_kow, hr'_ftw, hr'_rcfg, hr'_lport, hr'_flight⟩ :=
    hop_cl hcl
  obtain ⟨hcms', hr'_suna, hr'_smax, hr'_rnxt, hr'_redg, hr'_twf, hr'_ag, hr'_set⟩ :=
    TcpLayerTopHandshakeOpen.open_passive_cold_mask_sound _ _ _ _ row row' lp cb (.Ok ()) hcl hop
  have hr'_sent : row'.send.iss = row.send.iss ∧ row'.send_cold.iw_sent = row.send_cold.iw_sent := by
    have run := hop
    rw [TcpEffect.open_passive_eq, refused, bind_ok] at run
    dsimp only at run
    rw [TcpEffect.reset_settings_eq, bind_ok] at run
    obtain ⟨mask, refresh, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _
      (TcpEffect.passiveInitialState (TcpEffect.settingsReset { row with orphaned := false }))
    rw [refresh, bind_ok, TcpEffect.listen_again_eq, bind_ok] at run
    exact ⟨(congrArg (fun x => x.2.send.iss) (ok_inj run)).symm,
      (congrArg (fun x => x.2.send_cold.iw_sent) (ok_inj run)).symm⟩
  have hr'_iss := hr'_sent.1
  let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'), generation := g }
  let nm : Nat := slotRecordId at_ row'
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_fl.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j, s1]
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩; rw [hcnt'] at hn; rw [hrow' j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · exact ⟨n_cnt, hcnt'.trans hcnt_s, hat_lt, by rw [hrow' at_]; simp⟩
      · exact ⟨n, hcnt'.trans hn, hj, by rw [hrow' j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm :=
    fun j rj hja _ heq => hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hhost_open : Tcp.host_open_passive mem s1 at_ lp bound =
      ok (.Named { row := at_, generation := g }, s') := by
    simp only [TcpEffect.Tcp.host_open_passive_eq]
    simp only [hcb, s1, memory1, hrow_s, refused, hreus1, hfl, hg, hmut, hop,
      bind_ok, uncurry_apply_pair, ↓reduceIte]; rfl
  have hcall : Tcp.host_call mem s now (.OpenPassive at_ lp bound) =
      ok (.Named { row := at_, generation := g }, s') := by
    rw [TcpEffect.Tcp.host_call_eq, hclk, bind_ok]; simp only [uncurry_apply_pair]; exact hhost_open
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let la : Option AddressesRoutes.Address := tcpBoundAddr bound
  let tg : Tagged Msg := ⟨none, some (.passive aw), .entry (.user t (.openPassive la))⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t (.openPassive la))],
      agreed := TcpLayerTopHandshakeOpen.defaultAgreed,
      pair := TcpLayerTopHandshakeOpen.passiveDummyPair lp cb }
  have hinc_log : entries inc.log = [.user t (.openPassive la)] := rfl
  have hdyn_proj : project (projectDynamicMtu (dynLog ++ [.settle (.base ev)])) = l ++ [ev] := by
    simp [projectDynamicMtu, TcpDynamicMtuEv.toSettle, project, TcpSettleEv.toBase, l]
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  obtain ⟨cs0, incMtu0, hreads0, hrows0, hrecs0, hnb0, hdue0⟩ := rel.witness
  have hgen_val : row'.generation.val = s.generation.val + 1 := by rw [hr'_gen]; exact hg_val
  have memoryKept : (config.along dynLog).places (slotRecordId at_ row') = (config.along dynLog).places (slotRecordId at_ row) :=
    hrows0.ungiven_places at_ row hslot _ (.inr ((Nat.lt_succ_self _).trans_eq hgen_val.symm))
  have hfresh : nm ∉ names (toHostLog l) := fun hmem => by
    have := hrows0.gen_mono at_ row'.generation hmem; omega
  have hsub_nm : subLog nm (toHostLog (l ++ [ev])) = [tg] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append,
      TcpLayerTopHandshakeHostLog.subLog_eq_nil_of_not_mem_names hfresh]; simp [he, subLog]
  have hba_eq : boundToAddr cb = la := TcpLayerTopHandshakeOpen.boundToAddr_of_bound_of hcb
  obtain ⟨net_p, hnet_p, hnet_la⟩ := TcpLayerTopHandshakeOpen.passiveDummyPair_net lp cb
  have hinc_ok : inc.Ok (tcpLocalConfigOf ((config.along dynLog).receive_bytes (slotRecordId at_ row')) curMtu) key 0 tcpEndpointConfig :=
    ⟨net_p, hnet_p, (fun e he0 => by simp [inc] at he0; subst he0; trivial),
      TcpLayerTopHandshakeTrace.endpointTraceUntimed_openPassive_singleton ((config.along dynLog).receive_bytes (slotRecordId at_ row')) key
        net_p TcpLayerTopHandshakeOpen.defaultAgreed t la (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))⟩
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (rel.clock_inv.host_time_le a ha ta hta)
      (by rw [rel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs0 n
  let incMtu' : Nat → Nat → U32 := fun n k => if n = nm then curMtu else incMtu0 n k
  have hevSame : ∀ i < (toHostLog l).length,
      eventMtuAt initMtu (dynLog ++ [.settle (.base ev)]) i = eventMtuAt initMtu dynLog i := fun _ hi =>
    eventMtuAt_append_left initMtu dynLog [.settle (.base ev)] (by simpa [hostEvsOfSettle, l] using hi)
  have hreads' : MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu'
      (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)])) (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    refine mtuHostReads_snoc_fresh_conn hreads0 nm tg inc curMtu hevSame hfresh rfl rfl rfl
      (fun h0 => by cases h0)
      ⟨(fun _ h0 => by cases h0), (fun h0 => by simp [tg, Ev.addressed] at h0),
        ⟨(fun _ _ _ h0 => by simp [tg, Ev.ends] at h0), (by simp [tg, OpensOk, Ev.openCall, aw, la])⟩⟩
      hinc_ok trivial hht_le
      (fun _ p _ hp => by
        have hst_empty : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).tcbs = [] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          have hl0 : listens inc.log = true := rfl
          rw [he0, hp0, hl0]; cases awaitsAt nm (toHostLog l ++ [he]) <;> rfl
        rw [hst_empty] at hp; cases hp)
      (fun _ _ _ _ _ h0 => by simp [tg] at h0)
      hrows0.handOffs_complete (by intro t0 h0; cases h0) (by intro en h0; cases h0)
  have hrmtu_nm : rowMtuOf incMtu' cs' nm = curMtu := by simp [rowMtuOf, incMtu', cs']
  have hrmtu_other : ∀ n, n ≠ nm → rowMtuOf incMtu' cs' n = rowMtuOf incMtu0 cs0 n := by
    intro n hne; simp [rowMtuOf, incMtu', cs', hne]
  have hrow_nil : rowPendingReports row = [] := by
    obtain ⟨_, _, _, h2, -⟩ := rel.host_queue.pending_reports_match
    by_contra hne; have := (h2 at_ row hslot).mpr hne; rw [hrep0] at this; cases this
  have hr'_rep_cl : row'.reports.close = conn.CloseReport.None := by
    have hcl0 : row.reports.close = conn.CloseReport.None := by
      cases h0 : row.reports.close <;> simp [rowPendingReports, h0] at hrow_nil ⊢
    rw [hr'_rep]; exact hcl0
  have hrm_new : RowMatchesInc curMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc := by
    refine TcpLayerTopFrame.rowMatchesInc_of_noTuple (by rw [hr'_st]; exact id) fun f gated off => ?_
    rw [hr'_st] at off
    cases f <;> try (first | exact absurd gated (by decide) | exact absurd off (by decide))
    case in_names =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hnames_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
    case not_ended => dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]; rfl
    case not_awaiting_rst => dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]; rfl
    case not_pending_abort => dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]; rfl
    case no_abort_call => dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]; rfl
    case no_owed_rst => exact fun _ h0 => by cases h0
    case no_pending_obl =>
      exact (TcpLayerTopHandshakeTrace.endpointFinished_openPassive_singleton (deviceMtu := curMtu)
        ((config.along dynLog).receive_bytes (slotRecordId at_ row')) key net_p TcpLayerTopHandshakeOpen.defaultAgreed t la
        (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))).2.2.1
    case sent_le_now => exact fun _ _ => rfl
    case phase_eq =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      simp [rowPhase, hr'_st]; rfl
    case listening_eq =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc_log, hr'_st]; rfl
    case listen_sync =>
      exact fun _ =>
        ⟨rfl, by rw [hinc_log]; rfl, rfl,
         by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl]
            simp [aw, hr'_bnd, hr'_lp, hba_eq, la],
         by intro e he0; rw [hinc_log, List.mem_singleton] at he0; subst he0; rw [hr'_bnd, hba_eq],
         by intro x hx; rw [hsub_nm] at hx; simp [inc] at hx; subst hx; rfl⟩
    case our_syns_ws => exact .none rfl
    case settings_sync =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc_log]
      simp [nagleOn, cubicOn, r2Now, r2AboveR1, userTimeoutNow, keepAliveNow, reportsOn,
        diffservNow, ttlNow, openedPassively, lastCall,
        tcpEndpointConfig, conn.Settings.DEFAULT_eq, conn.DEFAULT_R2_MS_eq, hr'_set, hr'_op,
        conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos,
        conn.Conn.hop_limit, seq.FAR_val]
    case path_room => exact fun _ h0 => by cases h0
    case settings_reads =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc_log]
      simp [tsOfferSetting, challengeLimitNow, challengeIntervalNow,
        lastCall, tcpEndpointConfig, hr'_set, conn.Settings.DEFAULT_eq,
        conn.DEFAULT_CHALLENGE_LIMIT_eq, conn.DEFAULT_CHALLENGE_INTERVAL_MS_eq, conn.TCP_FIN_TIMEOUT_MS,
        listenerDiffserv, prefixes, prefixesAux, listenerSet]
    case stream_closed =>
      exact StreamClosed.of_noCongEntries (by rw [hinc_log]; simp) (by rw [hinc_log]; simp)
    case passive_binding_sync =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      have hli : listens inc.log = true := rfl
      refine ⟨fun _ => ⟨lp, hr'_lport, ?_⟩, fun hf => absurd (hli.symm.trans hf) (by decide)⟩
      rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl]
      simp [aw, hr'_bnd, hba_eq, la]
    case release_orphaned =>
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      refine ⟨fun given => ?_, (TcpLayerTopHandshakeOpenMtu.open_passive_unended hop).1⟩
      rw [show releasedIn inc.log = false by simp [releasedIn, hinc_log]] at given
      cases given
  have hact_cases : ∀ j rj c0, MtuActiveRowInc incMtu' mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ MtuActiveRowInc incMtu0 mem laws s cs0 l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      rw [hrmtu_other _ hne_id] at hm0; simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, rowMatchesInc_snoc_fresh_other_back hthl hne_id hm0⟩
  have hown_mpr : ∀ n c0, MtuActiveRowOwns incMtu0 mem laws s cs0 l n c0 →
      MtuActiveRowOwns incMtu' mem laws s' cs' (l ++ [ev]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    have hne_id : n ≠ nm := by rw [← hid]; exact hslot_ne_nm j rj hja hsj
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid,
      by rw [hrmtu_other n hne_id]; exact rowMatchesInc_snoc_fresh_other hthl hne_id hm0⟩
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    change s.clock.val ≤ s_fl.clock.val; rw [hi_clk]; change s.clock.val ≤ eff.val
    rw [heff]; exact Nat.le_max_left _ _
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hclk' : DynamicClockInv mem laws (config.along dynLog) key cookieKey
      (effectiveMtu initMtu (dynLog ++ [.settle (.base ev)])) s'
      (project (projectDynamicMtu (dynLog ++ [.settle (.base ev)]))) := by
    rw [effectiveMtu_append, hdyn_proj]
    exact fresh_open_dynamicClockInv rel.clock_inv heff heq_fl rfl hcnt' hslot_cases hthl rfl rfl
      (by rw [hr'_now]; exact Nat.le_trans (rel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _))
      (.of_free (by rw [hr'_ecn, conn.EcnState.OFF_eq]))
      (FreshIsnClock.of_no_four fun hft => by rw [hr'_st] at hft; exact hft) (by log_owes_kept)
  have hhq' : HostQueueInv mem laws s' (project (projectDynamicMtu (dynLog ++ [.settle (.base ev)]))) := by
    rw [hdyn_proj]
    have hr'_repp : row'.reports.pending = false := by rw [hr'_rep]; exact hrep0
    have heq_fl' : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_fl { s with clock := s'.clock } := by
      have hs'_clk : s'.clock = eff := hi_clk
      rw [hs'_clk]; exact heq_fl
    exact fresh_open_hostQueueInv rel.host_queue heq_fl' rfl
      hslot hslot_cases howed_eq hrep_eq hrst hr'_rst hrep0 hr'_repp
      (by unfold rowPendingReports; rw [hr'_rep]) hr'_cd
      (by rw [hr'_ret]; rewrite [conn.RetransLimits.DEFAULT_eq]; rfl)
  obtain ⟨complete, recipient, floor⟩ := mtu_fresh_name_handoff_frame hrows0 hfresh hthl
    (fun _ same => by cases same)
    (fun n member => by
      have ne : n ≠ nm := fun eq => hfresh (eq ▸ member)
      change (if n = nm then [inc] else cs0 n) = cs0 n
      simp [ne])
    (fun j rj c0 active => by
      rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨_, oldActive⟩
      · exact Or.inl ⟨rfl, hr'_ftw⟩
      · exact Or.inr oldActive)
  have hrows' : MtuRowsInv mem laws (config.along dynLog) key incMtu' s' cs' (l ++ [ev]) :=
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows0.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
      handOffs_complete := complete, handoff_recipient := recipient, handoff_isn_floor := floor
      gen_mono := fun j g' hmem => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hold | heq
        · have := hrows0.gen_mono j g' hold; show 0 < g'.val ∧ g'.val ≤ g.val; omega
        · have hinj := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
          have same : g'.val = g.val := congrArg (·.val) (hinj.trans hr'_gen)
          show 0 < g'.val ∧ g'.val ≤ g.val
          omega
      rows := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [memoryKept]
          refine (hrows0.rows at_ row hslot).frame
            [.coldMask, .coldTx, .coldRx, .state, .closeReport, .sendFin, .sendLen, .recvFin,
              .recvLen, .r2Syn, .ends, .tsOffset, .receiveShift, .scaling, .earlyLen,
              .offerTimestamps, .activeTsOffer, .stamps] ?_ ?_
          · row_same
            case nextRttConfig =>
              exact TcpLayerTopHandshakeOpen.open_passive_next_rtt_config _ _ _ _ hcl hop
          · row_rest
            case coldMaskSound => exact hcms'
            case liveNoReset => exact fun _ => hr'_rst.trans hrst
            case liveNoCloseReport => exact fun _ => hr'_rep_cl
            case estFinNone => exact fun est => by rw [hr'_st] at est; cases est
            case estRecvFin => exact fun est => by rw [hr'_st] at est; cases est
            case closedFinNone => exact fun _ => hr'_sfin
            case retransLimitsWf =>
              rw [hr'_ret]; rewrite [conn.RetransLimits.DEFAULT_eq]; rewrite [conn.MIN_R2_SYN_MS_eq]; rfl
            case synUnaIssSync => exact fun hft => by rw [hr'_st] at hft; exact False.elim hft
            case tsOffsetSync => exact fun hft => by rw [hr'_st] at hft; exact False.elim hft
            case receiveShiftSync => exact fun hft => by rw [hr'_st] at hft; exact False.elim hft
            case preSyncClean =>
              exact ⟨(fun h0 => by rw [hr'_st] at h0; cases h0),
                (fun _ => ⟨hr'_sfin, hr'_rfin, hr'_rbl,
                  by rw [hr'_redg, hr'_rnxt]; exact (hrows0.rows at_ row hslot).pre_sync_clean.1 hcl⟩),
                (fun h0 => by rw [hr'_st] at h0; cases h0)⟩
            case sendMaxLeBuf => exact fun hft => by rw [hr'_st] at hft; exact False.elim hft
        · exact hrows0.rows j rj hsj
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0; simp [inc] at hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows0.reopen_no_syn_data n (hn.resolve_right hnn) c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          exact fun _ h1 => by cases h1
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows0.all_syns_ws n (hn.resolve_right hnn) c0 hc0 hnc
      listen_start_clean := fun n hn c0 hc0 hns => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          have hfr : nextStart inc.toConn = .fresh := rfl; rw [hfr] at hns; cases hns
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows0.listen_start_clean n (hn.resolve_right hnn) c0 hc0 hns
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · have hwf := hrows0.slot_wf at_ row hslot
          rw [memoryKept, show slotRecordId at_ row' = nm from rfl, hrmtu_nm]
          refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.recv_storage), (by rw [hr'_sbs]; exact hwf.send_storage),
            (by rw [hr'_er]; exact hwf.early_rows), (by rw [hr'_sck]; exact hwf.sacked_rows),
            ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT_eq]),
            Or.inl hr'_ka, Or.inl hr'_ut,
            (by rw [hr'_set]; exact conn.Settings.DEFAULT_keep_alive_bounds.1),
            (by rw [hr'_set]; exact conn.Settings.DEFAULT_keep_alive_bounds.2),
            (by simp [hr'_idl, hr'_ka, hr'_ut]),
            (fun h0 => by rw [hr'_st] at h0; cases h0),
            (fun _ => ⟨by simp [hr'_tm, conn.Timers.NONE_eq], inc, by simp [cs'], hrm_new, by omega⟩),
            (fun hft => by rw [hr'_st] at hft; exact False.elim hft),
            (by rw [hr'_flight]; exact FlightSlotWf.of_cleared _ _ _ _ _ _),
            hwf.initial_none.of_frame hr'_iss hr'_sent.2 (by rw [hr'_smax]), fun _ =>
              ⟨hr'_sbl, by rw [hr'_ret, conn.RetransLimits.DEFAULT_eq]⟩,
            fun put => by rw [hr'_ret, conn.RetransLimits.DEFAULT_eq] at put; cases put⟩
          · exact ⟨by rw [hr'_rbs]; exact hwf.recv_ring.1, by rw [hr'_rbl]; exact Nat.zero_le _,
              fun hp => by rw [hr'_rbst]; exact hp, fun _ => ⟨by simp [hr'_rbst], by simp [hr'_rbl]⟩⟩
          · exact ⟨by rw [hr'_sbs]; exact hwf.send_ring.1, by rw [hr'_sbl]; exact Nat.zero_le _,
              fun hp => by rw [hr'_sbst]; exact hp, fun _ => ⟨by simp [hr'_sbst], by simp [hr'_sbl]⟩⟩
          · have hsb := hwf.sack_board; unfold TcpLayerSackInv.SackBoardInv at hsb ⊢
            rw [hr'_sck, hr'_suna, hr'_smax]; exact hsb
          · exact { len_le := by rw [hr'_el]; exact Nat.zero_le _
                    apart := by rw [hr'_el]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_el] at hx; simp [TcpLayerSackInv.boardOf] at hx }
        · have hwf := hrows0.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          rw [hrmtu_other _ hne_id]
          refine { hwf with
            listener := fun hl => by
              obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.listener hl
              exact ⟨hw, c0, by simp [cs', hne_id, hlast], rowMatchesInc_snoc_fresh_other hthl hne_id hm, hgp⟩
            connected := fun hft => by
              rcases hwf.connected hft with
                ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                 a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                c0, by simp [cs', hne_id, hlast], rowMatchesInc_snoc_fresh_other hthl hne_id hm, hgp⟩ }
      closed_inc_ended := fun n hn c0 hc0 hna => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          exact False.elim (hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
            by rw [hr'_st]; simp, rfl, by rw [hrmtu_nm]; exact hrm_new⟩)
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows0.closed_inc_ended n (hn.resolve_right hnn) c0 hc0 (fun ho => hna (hown_mpr n c0 ho))
      ungiven_places := hrows0.ungiven_places.of_slot hslot (.inr (.inr ((Nat.lt_succ_self _).trans_eq hgen_val.symm)))
        (fun j r => (hslot_cases j r).mp)
        ((Nat.le_succ _).trans_eq hg_val.symm)
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
        · rw [hr'_st] at hft1; exact False.elim hft1
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
          · rw [hr'_st] at hft2; exact False.elim hft2
          · exact hrows0.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hr'_ftw] at hftw; cases hftw
        · exact hrows0.reopen_saved_sync j rj c0 ha0 hftw }
  have hrecs' : MtuRecordsInv incMtu' laws s' cs' := fun j rj hsj => by
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
    · exact LastRecords.of_listen hr'_st
    · have hne_id := hslot_ne_nm j rj hja hsj0
      rw [hrmtu_other _ hne_id]; simp only [cs', hne_id, ↓reduceIte]; exact hrecs0 j rj hsj0
  obtain ⟨hnb', hdue'⟩ := fresh_open_notBefore_due hnb0 hdue0 hslot_cases hact_cases hclk_le
    hi_rep rfl
    (by simp [hr'_tm, conn.Timers.NONE_eq]) (by simp [hr'_tm, conn.Timers.NONE_eq])
    (by simp [hr'_tm, conn.Timers.NONE_eq]) hr'_twf
    (by simp [hr'_tm, conn.Timers.NONE_eq]) (by simp [hr'_tm, conn.Timers.NONE_eq])
    (by simp [hr'_tm, conn.Timers.NONE_eq]) (by rw [hr'_st]; simp)
    hr'_uta hr'_kaa hr'_kow hr'_idl (by rw [hr'_rcfg]; exact hnb0.rtt_min_floor at_ row hslot)
    (fun hss => by rw [hr'_st] at hss; cases hss) hr'_sfin (fun _ => hr'_st)
    (fun hft _ => by rw [hr'_st] at hft; exact False.elim hft) (hr'_rst.trans hrst) hrm_new.no_pending_obl
  obtain ⟨hBase, waits, trace, agrees, accounted⟩ := rel.resolution
  have hwaiter : WaitersAccounted (mem := mem) s' waits :=
    accounted.of_waiterKept ((WaiterKept.of_rows (before := s) (after := s1) rfl).trans
      (.of_callRows (call := .OpenPassive at_ lp bound) (callRows_host_open_passive laws (hrows0.count_ok.imp fun _ is => is.1) hhost_open)))
  have hres_eq : resolutions (l ++ [ev]) = resolutions l := by
    simp [resolutions, ev]
  have hkept' : Kept (dynamicMtuForm config key cookieKey initMtu) tcpReadingWithSettle
      (dynLog ++ [.settle (.base ev)])
      (h ++ [.above (.call (.inl (.OpenPassive at_ lp bound, data))),
             .up (.answer (.inl (.Named { row := at_, generation := g }, [])))]) := by
    have hall : (dynamicMtuForm config key cookieKey initMtu).Allowed (dynLog ++ [.settle (.base ev)]) := by
      refine ⟨rel.kept.allowed.1, fun mtu hm => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hm with hm0 | hm1
        · exact rel.kept.allowed.2.1 mtu hm0
        · simp at hm1
      · rw [along_settle_base, hdyn_proj]; exact ⟨_, _, hreads'⟩
      · rw [hdyn_proj, howed_eq]; exact rel.kept.allowed.2.2.2.1
      · rw [hdyn_proj, hrep_eq]; exact rel.kept.allowed.2.2.2.2.1
      · exact hclk'.non_decreasing
      · have hproj_settle : projectDynamicMtu (dynLog ++ [.settle (.base ev)]) =
            projectDynamicMtu dynLog ++ ([ev].map TcpSettleEv.base) := by
          simp [projectDynamicMtu, TcpDynamicMtuEv.toSettle]
        rw [hproj_settle]
        exact (settleFlushTimeOk_append_map_base _ [ev]).mpr rel.kept.allowed.2.2.2.2.2.2.1
      · rw [hdyn_proj, hres_eq]; exact ⟨waits, trace⟩
    refine ⟨hall, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, rel.kept.below, tookBelow_append, List.nil_append]
      simp [dynamicMtuForm, openResolutionFormWithSettle, formWithSettle, openResolutionForm, formWithResolution,
        HostCalls.form, ev, he, tg, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below, tookBelow]
    · rw [List.flatMap_append, rel.kept.above, tookAbove_append, List.nil_append]
      simp [dynamicMtuForm, openResolutionFormWithSettle, formWithSettle, openResolutionForm, formWithResolution,
        HostCalls.form, ev, he, tg, aw, la, CallsEv.above, HostEv.above, Tagged.above,
        TcpProtoSpec.Ev.above, UserCall.toAsk, tookAbove, tcpReadingWithSettle, tcpReading]
    · change List.Forall₂ tcpReadingWithSettle.up (ups _) ((dynLog ++ _).flatMap _)
      rw [ups_append, List.flatMap_append]
      refine TcpLayerTopHandshakeSpecs.forall₂_append rel.kept.up ?_
      change List.Forall₂ tcpReadingWithSettle.up
        [Told.answer (.inl (.Named { row := at_, generation := g }, []))]
        [TcpSettleUp.base (Up.named (tcpNameId { row := at_, generation := row'.generation }))]
      rw [hr'_gen]; exact List.Forall₂.cons rfl List.Forall₂.nil
    · change List.Forall₂ tcpReadingWithSettle.down (downs _) ((dynLog ++ _).flatMap _)
      rw [downs_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append rel.kept.down
        (by simp [downs, dynamicMtuForm, openResolutionFormWithSettle, formWithSettle, openResolutionForm,
          formWithResolution, HostCalls.form, ev, he, tg, CallsEv.down, HostEv.down, Tagged.down])
  refine ⟨g, row', s', ev, hcall, hi_dev.trans rel.clock_inv.device_mtu_eq,
    (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hr'_st, hr'_lp, hr'_bnd,
    fun j rj hne => by rw [hslot_cases]; simp [Ne.symm hne, hne],
    { kept := hkept', clock_inv := by rw [along_settle_base]; exact hclk', host_queue := hhq',
      witness := by rw [along_settle_base, hdyn_proj]; exact ⟨cs', incMtu', hreads', hrows', hrecs', hnb', hdue'⟩,
      opened := by rw [hdyn_proj, hthl]; exact rel.opened.fresh hfresh,
      resolution := by rw [hdyn_proj, hres_eq]; exact ⟨hBase, waits, trace, agrees, hwaiter⟩ }⟩

end PassiveOpenStep

end TcpDeviceMtu
