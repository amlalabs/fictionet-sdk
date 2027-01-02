import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingFitted
import TcpLayer.Lemmas.DeviceMtu.Fresh
import TcpLayer.Lemmas.Handshake.Open.Fresh.Active.StepFreshOpenActiveWithEstimator.RowMatch
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Facts
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Records
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Lemmas.RowsInvPlus.WithMarks
import TcpLayer.Lemmas.Tier1.EndsInUse
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Top.Join.ResolutionHost.HostOpenActive

/-! Post-MTU-change active OPEN under `TcpEventMtuOpenRel`:
`TcpEventMtuOpenRel.step_open_active` runs native `Tcp.host_call ... (.OpenActive ...)`
on a fresh closed slot after any sequence of `Tcp.set_device_mtu` writes, proves that
the returned `SynSent` row seeds `receive_mss`, `send_mss`, `congestion.mss`, and
`path_mss = seq.FAR` from `curMtu = effectiveMtu initMtu dynLog`, advances
`TcpEventMtuOpenRel` with the new incarnation recorded at `curMtu`, and preserves
every unaffected slot `j ≠ at_` and its opening MTU verbatim. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpDeviceMtu

section ActiveOpenStep

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}

/-- First ordinary active OPEN after any `Tcp.set_device_mtu` write:
native `Tcp.host_call ... (.OpenActive ...)` reads `curMtu = effectiveMtu initMtu dynLog`,
populates the new `SynSent` row's MSS fields from `curMtu`, appends the OPEN event to
`dynLog` under `TcpEventMtuOpenRel`, and preserves every unaffected slot `j ≠ at_`
and its opening MTU verbatim. -/
theorem TcpEventMtuOpenRel.step_open_active
    {initMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s dynLog h)
    (now : U64) (at_ : Usize)
    (la : addresses.Address) (lp : U16)
    (ra : addresses.Address) (rp : U16)
    (data : Slice U8) (net : fictionet_proto_tcp.segment.Network) (row : conn.Conn Bf Rn)
    (hnet : network_of la ra = ok (some net))
    (hport : lp ≠ 0#u16)
    (hv6 : TcpEffect.V6Device net (effectiveMtu initMtu dynLog))
    (hpos : 0 < (TcpEffect.deviceMss net (effectiveMtu initMtu dynLog)).val)
    (hslot : SlotSome mem s at_ row)
    (memory : Tcp.has_memory mem s at_ = ok true)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (free : Tcp.ends_in_use mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (none_ : Tcp.resets_first mem s at_ { network := net, local_port := lp, remote_port := rp } = ok 0#usize) :
    let curMtu := effectiveMtu initMtu dynLog
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    ∃ (g : U64) (row' : conn.Conn Bf Rn) (s' : Tcp M Bf Rn Rw Ow) (ev : CallsEv Msg),
      Tcp.host_call mem s now (.OpenActive at_ la lp ra rp) =
        ok (.Named { row := at_, generation := g }, s') ∧
      s'.device_mtu = curMtu ∧
      SlotSome mem s' at_ row' ∧
      row'.incarnation.state = .SynSent ∧
      row'.incarnation.ends = ends ∧
      row'.incarnation.agreed.receive_mss = TcpEffect.deviceMss net curMtu ∧
      row'.incarnation.agreed.send_mss =
        TcpEffect.lesser (TcpEffect.defaultSendMss net) (TcpEffect.deviceMss net curMtu) ∧
      row'.incarnation.congestion.mss = row'.incarnation.agreed.send_mss ∧
      row'.incarnation.send_cold.path_mss = seq.FAR ∧
      (∀ j rj, j ≠ at_ → (SlotSome mem s' j rj ↔ SlotSome mem s j rj)) ∧
      TcpEventMtuOpenRel mem laws config key cookieKey initMtu s'
        (dynLog ++ [.settle (.base ev)])
        (h ++ [.above (.call (.inl (.OpenActive at_ la lp ra rp, data))),
               .up (.answer (.inl (.Named { row := at_, generation := g }, [])))]) ∧
      (∀ cs0 incMtu0,
        MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu0 (eventMtuAt initMtu dynLog)
          (toHostLog (project (projectDynamicMtu dynLog))) cs0 →
        MtuRowsInv mem laws (config.along dynLog) key incMtu0 s cs0 (project (projectDynamicMtu dynLog)) →
        MtuRecordsInv incMtu0 laws s cs0 →
        MtuNotBeforeInv incMtu0 mem laws s cs0 (project (projectDynamicMtu dynLog)) →
        MtuDueInv incMtu0 mem laws s cs0 (project (projectDynamicMtu dynLog)) →
        ∃ inc',
          let nm := slotRecordId at_ row'
          let l' := project (projectDynamicMtu (dynLog ++ [.settle (.base ev)]))
          let cs' : Nat → List (Inc Msg) := fun n =>
            if n = nm then [inc']
            else if n ∈ names (toHostLog (project (projectDynamicMtu dynLog))) then cs0 n else []
          let incMtu' : Nat → Nat → U32 := fun n k => if n = nm then curMtu else incMtu0 n k
          MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu'
            (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)])) (toHostLog l') cs' ∧
          MtuRowsInv mem laws (config.along dynLog) key incMtu' s' cs' l' ∧
          MtuRecordsInv incMtu' laws s' cs' ∧
          MtuNotBeforeInv incMtu' mem laws s' cs' l' ∧
          MtuDueInv incMtu' mem laws s' cs' l' ∧
          rowMtuOf incMtu' cs' nm = curMtu ∧
          RowMatchesInc curMtu (bufLaw laws) (runsLaw laws) l' nm row' inc' ∧
          LastRecords curMtu (runsLaw laws) row' [inc']) := by
  let curMtu := effectiveMtu initMtu dynLog
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let l := project (projectDynamicMtu dynLog)
  let r := tcpHostForm (config.along dynLog).receive_bytes 0#u32 key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  have hnext_def : row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT := by
    obtain ⟨_, _, _, hrows_ex, _, _, _⟩ := rel.witness
    exact (hrows_ex.rows at_ row hslot).next_rtt_default
  obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s at_
  have hbreus : breus = true := hreus_iff.mpr ⟨row, hrow_s, hgen, hrep0, fun imp => absurd hrst imp⟩
  rw [hbreus] at hreus
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have free1 : Tcp.ends_in_use mem s1 at_ ends = ok false := free
  have none1 : Tcp.resets_first mem s1 at_ ends = ok 0#usize := none_
  have memory1 : Tcp.has_memory mem s1 at_ = ok true := memory
  have hreus1 : Tcp.row_reusable mem s1 at_ = ok true := by
    simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
  have hzero : TcpEffect.deviceMss net curMtu ≠ 0#u64 := fun hz => by
    have hp : 0 < (TcpEffect.deviceMss net curMtu).val := hpos
    have : (TcpEffect.deviceMss net curMtu).val = 0 := by rw [hz]; rfl
    omega
  have size := Slice.len_val ((owedLaw laws).view s1.owed)
  obtain ⟨room, left, -⟩ := Library.sub_ok (Slice.len ((owedLaw laws).view s1.owed)) s1.owed_len
    (size ▸ rel.clock_inv.owed_len_le)
  obtain ⟨s_fl, marked⟩ := TcpEffect.owed_go_first_total (mem := mem) (s := s1) (ends := ends) (lw := owedLaw laws)
    rel.clock_inv.owed_start_lt rel.clock_inv.owed_len_le
  have hfl : Tcp.flush_resets_first mem s1 at_ ends true = ok s_fl :=
    (TcpEffect.flush_resets_first_none none1).trans marked
  obtain ⟨owed, is, ⟨same, -⟩⟩ := TcpEffect.owed_go_first_marks (owedLaw laws) marked
  have heq_fl : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_fl { s with owed, clock := eff } :=
    is ▸ TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem _
  have ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt,
      hi_row, hi_gen, hi_ck, _, hi_dev, _⟩ := heq_fl
  have hgen_fl : s_fl.generation = s.generation := hi_gen
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_fl.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨g, hg, hg_val⟩ := TcpLayerTopHandshakeOpen.next_generation_spec (hgen_fl ▸ hgen)
  rw [hgen_fl] at hg_val
  obtain ⟨row', rowFacts, -⟩ := TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) row ends eff g curMtu hpos href
  obtain ⟨hoa, hr'_st, hr'_gen, hr'_ends, hr'_op, hr'_now, hr'_owes, _, hr'_txm,
      hr'_ack, hr'_isn, hr'_rst, hr'_repp, hr'_iss, hr'_una, hr'_nxt, hr'_max, hr'_wnd, hr'_mwnd,
      hr'_sfin, hr'_sbs, hr'_sbst, hr'_sbl, hr'_irs, hr'_rnxt, hr'_redg, hr'_rbs, hr'_rbst, hr'_rbl,
      hr'_er, hr'_el, hr'_rfin, hr'_sr, hr'_sl, hr'_nag, hr'_idl, hr'_ad, hr'_ka, hr'_ut, hr'_kaa,
      hr'_uta, _, hr'_r2m, hr'_r2s, hr'_unas, hr'_r1a, hr'_nega, hr'_tos, hr'_hl, hr'_repen,
      hr'_ch, hr'_ecn, hr'_cc, hr'_ts, hr'_rsh_le, hr'_rsh_eq, _, _, hr'_tr, hr'_tp, hr'_ttw, hr'_ta,
      hr'_tw, hr'_cd⟩ := rowFacts
  obtain ⟨hcms', hr'_rep, hr'_rep_cl, hr'_rc_val, hr'_rcfg_eq, hr'_rt_bnd, hr'_rto_eq, hr'_sst,
      hr'_kaf, hr'_os, hr'_lh, hr'_ti, hr'_cgwf, hr'_ss0, hr'_stamps_off, hr'_kow, hr'_ftw, hr'_twf,
      hr'_ps, hr'_hrx, hr'_urg, hr'_prb, hr'_pa, hr'_karn, hr'_rmss_ok, hr'_ag_ecn, hr'_set⟩ :=
    TcpLayerTopHandshakeOpenMtu.open_active_mtu_extra_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' ends eff hpos hcl hnext_def href hoa
  have hMssFields := (tcp_open_active_reads_new_device_mtu (s := s) (s' := s) (newMtu := curMtu)
    (now := now) (rowIdx := at_) (localAddr := la) (remoteAddr := ra) (localPort := lp) (remotePort := rp)
    (tcp_set_device_mtu_eq.mpr (tcp_with_device_mtu_self rel.clock_inv.device_mtu_eq).symm)).2 hoa
  obtain ⟨-, hr'_first, -, hr'_path_far, -, -, -, -, -, -, -, hr'_active_ts, -⟩ :=
    TcpLayerTopHandshakeOpenMtu.open_active_mtu_records_fields
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' ends eff hpos hcl href hoa
  have hr'_noOffer : ¬ TsMay row' := by
    rintro (on | ⟨-, offer⟩)
    · rw [hr'_stamps_off] at on; cases on
    · simp only [TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps, hr'_active_ts, hr'_set] at offer
      simp [conn.Settings.DEFAULT] at offer
  let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'), generation := g, text_untimed := true }
  let nm : Nat := slotRecordId at_ row'
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_fl.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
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
  have hc_cl_eq : ({ row with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = row := by
    rw [← show row.incarnation.state = .Closed from hcl]
  have hhost_open : Tcp.host_open_active mem s1 eff at_ (la, lp) (ra, rp) curMtu =
      ok (.Named { row := at_, generation := g }, s') := by
    have hs1_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) := hrow_s
    simp only [TcpEffect.Tcp.host_open_active_eq]
    rw [hnet, bind_ok]; dsimp only
    rw [show ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends from rfl, memory1, bind_ok]
    simp only [↓reduceIte]
    rw [free1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs1_row, bind_ok]; dsimp only
    rw [show row.incarnation.state = .Closed from hcl]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [hc_cl_eq, href, bind_ok]; dsimp only
    rw [hreus1, bind_ok]; simp only [↓reduceIte]
    simp only [hzero, hport, ↓reduceIte, none1, (owedLaw laws).as_ref, left, bind_ok]
    rw [ite_eq_right (show ¬ 0#usize > room from Nat.not_lt_zero _)]
    rw [hfl, bind_ok, hg, bind_ok, hmut, bind_ok]; simp only [uncurry_apply_pair]
    rw [TcpEffect.open_active_on_device_eq, hoa, bind_ok]; rfl
  have hcall : Tcp.host_call mem s now (.OpenActive at_ la lp ra rp) =
      ok (.Named { row := at_, generation := g }, s') := by
    have hdev_eq : s1.device_mtu = curMtu := rel.clock_inv.device_mtu_eq
    rw [TcpEffect.Tcp.host_call_eq, hclk, bind_ok]; simp only [uncurry_apply_pair]
    change Tcp.host_open_active mem s1 eff at_ (la, lp) (ra, rp) s1.device_mtu = _
    rw [hdev_eq]; exact hhost_open
  let op : HostForm.Opens := .active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩
  let uc : UserCall := .openActive (some (tcpToAddr la)) false none
  let tg : Tagged Msg := ⟨none, some op, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t uc)],
      agreed := TcpLayerTopHandshakeOpen.defaultAgreed, pair := endsToPair ends }
  have hinc_log : entries inc.log = [.user t uc] := rfl
  have hdyn_proj : project (projectDynamicMtu (dynLog ++ [.settle (.base ev)])) = l ++ [ev] := by
    simp [projectDynamicMtu, TcpDynamicMtuEv.toSettle, project, TcpSettleEv.toBase, l]
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hgen_val : row'.generation.val = s.generation.val + 1 := by rw [hr'_gen]; exact hg_val
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    change s.clock.val ≤ s_fl.clock.val; rw [hi_clk]; change s.clock.val ≤ eff.val
    rw [heff]; exact Nat.le_max_left _ _
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    obtain ⟨_, _, _, h2, -⟩ := rel.host_queue.pending_reports_match
    have hrow_nil : rowPendingReports row = [] := by
      by_contra hne; have ht := (h2 at_ row hslot).mpr hne; rw [hrep0] at ht; cases ht
    exact hr'_rep.trans hrow_nil.symm
  have hclk' : DynamicClockInv mem laws (config.along dynLog) key cookieKey
      (effectiveMtu initMtu (dynLog ++ [.settle (.base ev)])) s'
      (project (projectDynamicMtu (dynLog ++ [.settle (.base ev)]))) := by
    rw [effectiveMtu_append, hdyn_proj]
    exact fresh_open_dynamicClockInv (rel.clock_inv.with_marks same) heff heq_fl rfl hcnt' hslot_cases hthl rfl rfl
      (by rw [hr'_now])
      (.of_free (by rw [hr'_ecn, conn.EcnState.OFF_eq]))
      (FreshIsnClock.of_due hr'_isn)
      fun before => TcpLayerTopHandshakeOpen.owes_of_active before rel.host_queue.owed_match hnet fun _ _ slot =>
        (TcpLayerTopRowsInvPlusHost.ResetsGone.of_flush laws
          (TcpEffect.flush_resets_first_none (opens := false) none_)).pair laws slot
  have hhq' : HostQueueInv mem laws s' (project (projectDynamicMtu (dynLog ++ [.settle (.base ev)]))) := by
    rw [hdyn_proj]
    have heq_fl' : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_fl { s with owed, clock := s'.clock } := by
      have hs'_clk : s'.clock = eff := hi_clk
      rw [hs'_clk]; exact heq_fl
    exact fresh_open_hostQueueInv (rel.host_queue.with_marks same) heq_fl' rfl
      hslot hslot_cases howed_eq hrep_eq hrst hr'_rst hrep0 hr'_repp hpend_eq hr'_cd hr'_nega
  have hno_obl_new : NoPendingEndpointObligations tcpEndpointConfig
      TcpLayerTopHandshakeOpen.defaultAgreed (entries inc.log) false := by
    rw [hinc_log]
    exact ⟨(fun i _ _ hi => by cases i <;> simp at hi),
     (fun i _ _ hi => by cases i <;> simp at hi),
     (fun i _ _ hi => by cases i <;> simp at hi),
     (fun i _ _ hi => by cases i <;> simp at hi),
     (fun i _ hi => by cases i <;> simp at hi),
     (fun i _ hi => by cases i <;> simp at hi),
     (fun i _ hi => by cases i <;> simp [probeTimedOut] at hi),
     (fun i _ _ hi => by cases i <;> simp at hi),
     (fun i _ _ hi => by cases i <;> simp at hi),
     (fun i _ _ hi => by cases i <;> simp at hi),
     (fun i _ _ _ _ _ _ hi => by cases i <;> simp at hi),
     (fun i _ hi => by cases i <;> simp at hi),
     (fun i _ hi => by cases i <;> simp at hi)⟩
  have hrm_new : RowMatchesInc curMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc :=
    TcpLayerTopHandshakeOpen.step_fresh_open_active_row_match
      (l := l) (ev := ev) (eff := eff) (g := g) (la := la) (net := net) (ends := ends)
      (row := row) (row' := row') (nm := nm) (t := t) (inc := inc)
      hv6 rfl hpos hcl hnext_def href hoa rfl rfl rfl rfl rfl rfl hnames_eq hno_obl_new
  have hlast_new : LastRecords curMtu (runsLaw laws) row' [inc] :=
    (TcpLayerTopRowsInvPlusHost.rowRecords_of_open_active_mtu
      (lwB := bufLaw laws) (lwE := runsLaw laws) (ends := ends) (ts_off := row'.send_cold.ts_offset)
      (inc := inc) (mtu := curMtu) hpos hcl hnext_def href hoa rfl rfl
      (by rw [heff, rel.clock_inv.clock_eq]; exact (Nat.max_comm _ _).le) rfl).1
  obtain ⟨hp_loc, hp_rem, hp_net, hnet_la⟩ := TcpLayerTopHandshakeOpen.network_of_facts lp rp hnet
  obtain ⟨-, -, hrem_valid⟩ := TcpLayerTopHandshakeTrace.open_active_refusal_none_facts row ends href
  have hinc_ok : inc.Ok (tcpLocalConfigOf ((config.along dynLog).receive_bytes (slotRecordId at_ row')) curMtu) key 0 tcpEndpointConfig :=
    ⟨TcpLayerTopHandshakeArriveBase.netOf net, hp_net, (fun e he0 => by simp [inc] at he0; subst he0; trivial),
      TcpLayerTopHandshakeTrace.endpointTraceUntimed_openActive_singleton ((config.along dynLog).receive_bytes (slotRecordId at_ row')) key
        (TcpLayerTopHandshakeArriveBase.netOf net) TcpLayerTopHandshakeOpen.defaultAgreed t
        (tcpToAddr la) hnet_la hrem_valid⟩
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (rel.clock_inv.host_time_le a ha ta hta)
      (by rw [rel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  obtain ⟨bc_c, hbc_c, hbc_c_iff⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s n_cnt hcnt_s at_ ends
  rw [(TcpLayerTier1.no_conflict_of_free free)] at hbc_c; obtain rfl := ok_inj hbc_c
  have hstepWitness : ∀ cs0 incMtu0,
      MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu0 (eventMtuAt initMtu dynLog) (toHostLog l) cs0 →
      MtuRowsInv mem laws (config.along dynLog) key incMtu0 s cs0 l →
      MtuRecordsInv incMtu0 laws s cs0 →
      MtuNotBeforeInv incMtu0 mem laws s cs0 l →
      MtuDueInv incMtu0 mem laws s cs0 l →
      let cs' : Nat → List (Inc Msg) := fun n =>
        if n = nm then [inc] else if n ∈ names (toHostLog l) then cs0 n else []
      let incMtu' : Nat → Nat → U32 := fun n k => if n = nm then curMtu else incMtu0 n k
      MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu'
        (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)])) (toHostLog (l ++ [ev])) cs' ∧
      MtuRowsInv mem laws (config.along dynLog) key incMtu' s' cs' (l ++ [ev]) ∧
      MtuRecordsInv incMtu' laws s' cs' ∧
      MtuNotBeforeInv incMtu' mem laws s' cs' (l ++ [ev]) ∧
      MtuDueInv incMtu' mem laws s' cs' (l ++ [ev]) := by
    intro cs0 incMtu0 hreads0 hrows0 hrecs0 hnb0 hdue0
    have fitted := TcpLayerTopHandshakeConnOps.open_active_with_mtu_fitted (laws := laws) (hrows0.slot_wf at_ row hslot).stored.fits hoa
    have receiveSize := UScalar.eq_of_val_eq fitted.receive_bytes
    have receiveShift : tcpShiftFor row'.recv_buffer.size.val = tcpShiftFor (TcpLayerTopStart.placesOf laws row).receive_bytes.val :=
      congrArg tcpShiftFor fitted.receive_bytes
    have memoryKept : (config.along dynLog).places (slotRecordId at_ row') = TcpLayerTopStart.placesOf laws row :=
      hrows0.ungiven_places at_ row hslot _ (.inr ((Nat.lt_succ_self _).trans_eq hgen_val.symm))
    have hfresh : nm ∉ names (toHostLog l) := fun hmem => by
      have := hrows0.gen_mono at_ row'.generation hmem; omega
    let cs : Nat → List (Inc Msg) := fun n => if n ∈ names (toHostLog l) then cs0 n else []
    have hreads : MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu0
        (eventMtuAt initMtu dynLog) (toHostLog l) cs := mtuHostReads_clean hreads0
    have hno_tcb_ends : ∀ nm', nm' ≠ nm → endsToPair ends ∉ (recordAt cs (toHostLog l) nm').tcbs := by
      intro nm' _ hmem_tcb
      by_cases hnm'_in : nm' ∈ names (toHostLog l)
      · have hrec' := hreads.1 nm' hnm'_in
        have htot : (subLog nm' (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm') := by
          simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length hrec'.2.2.2.2.2.1
        have hne_cs : cs nm' ≠ [] := by obtain ⟨c0, rest, hc0, -⟩ := hrec'.1; rw [hc0]; simp
        let init' := (cs nm').dropLast
        let c_last := (cs nm').getLast hne_cs
        have hsp : cs nm' = init' ++ [c_last] := (List.dropLast_append_getLast hne_cs).symm
        have hcur : current (cs nm') (subLog nm' (toHostLog l)).length = some (c_last, c_last.log) := by
          rw [htot, hsp, TcpLayerTopHandshakeHostLog.current_append_right init' [c_last] (by simp)
            (by rw [TcpLayerTopHandshakeHostLog.totalOwn_append]; omega)]
          have hsub : TcpLayerTopHandshakeHostLog.totalOwn (init' ++ [c_last]) -
              TcpLayerTopHandshakeHostLog.totalOwn init' = c_last.own.length := by
            rw [TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
              TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
          simp [current, hsub, Conn.log]
        unfold recordAt stateOf at hmem_tcb; rw [hcur] at hmem_tcb; dsimp only at hmem_tcb
        split at hmem_tcb
        · cases hmem_tcb
        · rename_i hne_end
          have hne_end' : ended c_last.proto = false := by cases h0 : ended c_last.proto <;> simp_all [Conn.proto]
          have hc_in_cs0 : c_last ∈ cs0 nm' := by
            have : cs nm' = cs0 nm' := by simp [cs, hnm'_in]
            rw [← this, hsp]; exact List.mem_append_right _ (List.mem_singleton_self _)
          have hown : MtuActiveRowOwns incMtu0 mem laws s cs0 l nm' c_last := by
            by_contra hno
            have hend := (hrows0.closed_inc_ended nm' hnm'_in c_last hc_in_cs0 hno).1
            rw [hend] at hne_end'; cases hne_end'
          obtain ⟨j, rj, hsj, hne_cl, _, hrm_j⟩ := hown
          have hcheck : ∀ hft_j : HasFourTuple rj.state, c_last.pair = endsToPair ends → False := by
            intro hft_j hpeq
            have hja : j ≠ at_ := by
              intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
              obtain rfl := Option.some.inj (ok_inj hr2); rw [hcl] at hft_j; exact hft_j
            have hends_eq : rj.ends = ends :=
              TcpLayerTopHandshakeOpen.endsToPair_inj ((hrm_j.pair_eq hft_j).trans hpeq)
            exact absurd (hbc_c_iff.mpr ⟨j, rj, hja, hsj, hft_j, hends_eq⟩) (by decide)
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
                exact hcheck hft_j hmem_tcb.symm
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
            exact hcheck hft_j hmem_tcb.symm
      · unfold recordAt stateOf at hmem_tcb; simp [cs, hnm'_in, current] at hmem_tcb
    let cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs n
    let incMtu' : Nat → Nat → U32 := fun n k => if n = nm then curMtu else incMtu0 n k
    have hevSame : ∀ i < (toHostLog l).length,
        eventMtuAt initMtu (dynLog ++ [.settle (.base ev)]) i = eventMtuAt initMtu dynLog i := fun _ hi =>
      eventMtuAt_append_left initMtu dynLog [.settle (.base ev)] (by simpa [hostEvsOfSettle, l] using hi)
    have hreads' : MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu'
        (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)])) (toHostLog (l ++ [ev])) cs' := by
      rw [hthl]
      refine mtuHostReads_snoc_fresh_conn hreads nm tg inc curMtu hevSame hfresh rfl rfl rfl
        (fun h0 => by cases h0)
        ⟨(fun _ h0 => by cases h0), (fun h0 => by simp [tg, Ev.addressed] at h0),
          ⟨(fun _ _ _ h0 => by simp [tg, Ev.ends] at h0),
           (by simp [tg, OpensOk, Ev.openCall, op, uc, inc, ends, hp_loc, hp_rem])⟩⟩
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
          rw [hst_eq, List.mem_singleton] at hp; subst hp; exact hno_tcb_ends nm' hne)
        (fun _ _ _ _ p _ hp nm' hne => by
          rcases hp with hx | rfl
          · cases hx
          · exact hno_tcb_ends nm' hne)
        hrows0.handOffs_complete (by intro t0 h0; cases h0) (by intro en h0; cases h0)
    have hrmtu_nm : rowMtuOf incMtu' cs' nm = curMtu := by simp [rowMtuOf, incMtu', cs']
    have hrmtu_other : ∀ n, n ∈ names (toHostLog l) → rowMtuOf incMtu' cs' n = rowMtuOf incMtu0 cs0 n := by
      intro n hn; have hne : n ≠ nm := fun heq => hfresh (heq ▸ hn)
      simp [rowMtuOf, incMtu', cs', cs, hne, hn]
    have hact_cases : ∀ j rj c0, MtuActiveRowInc incMtu' mem laws s' cs' (l ++ [ev]) j rj c0 →
        (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ MtuActiveRowInc incMtu0 mem laws s cs0 l j rj c0) := by
      rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
      rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
      · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte,
          List.getLast?_singleton, Option.some.injEq] at hlast
        exact Or.inl ⟨rfl, rfl, hlast⟩
      · have hne_id := hslot_ne_nm j rj hja hsj
        have hrm_old := rowMatchesInc_snoc_fresh_other_back hthl hne_id hm0
        have hin := hrm_old.in_names
        rw [hrmtu_other _ hin] at hrm_old
        simp only [cs', hne_id, ↓reduceIte, cs, hin] at hlast
        exact Or.inr ⟨hja, hsj, hne, hlast, hrm_old⟩
    have hown_mpr : ∀ n c0, MtuActiveRowOwns incMtu0 mem laws s cs0 l n c0 →
        MtuActiveRowOwns incMtu' mem laws s' cs' (l ++ [ev]) n c0 := by
      rintro n c0 ⟨j, rj, hsj, hne, hid, hm0⟩
      have hja : j ≠ at_ := by
        intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
        obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
      have hne_id : n ≠ nm := by rw [← hid]; exact hslot_ne_nm j rj hja hsj
      exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid,
        by rw [hrmtu_other n hm0.in_names]; exact rowMatchesInc_snoc_fresh_other hthl hne_id hm0⟩
    obtain ⟨complete, recipient, floor⟩ := mtu_fresh_name_handoff_frame hrows0 hfresh hthl
      (fun _ same => by cases same)
      (fun n member => by
        have ne : n ≠ nm := fun eq => hfresh (eq ▸ member)
        change (if n = nm then [inc] else cs n) = cs0 n
        simp [ne, cs, member])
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
            refine ((hrows0.rows at_ row hslot).resized hcl _).frame
              [.coldMask, .coldTx, .coldRx, .state, .closeReport, .sendFin, .sendUna, .sendIss,
                .sendMax, .sendLen, .recvFin, .recvNext, .recvEdge, .recvLen, .r2Syn, .ends,
                .tsOffset, .receiveShift, .scaling, .earlyLen, .offerTimestamps, .activeTsOffer, .stamps] ?_ ?_
            · row_same; exact TcpLayerTopHandshakeOpenMtu.open_active_mtu_next_rtt_config _ _ _ _ hoa
            · row_rest
              case coldMaskSound => exact hcms'
              case liveNoReset => exact fun _ => hr'_rst.trans hrst
              case liveNoCloseReport => exact fun _ => hr'_rep_cl
              case estFinNone => exact fun est => by rw [hr'_st] at est; cases est
              case closedFinNone => exact fun closed => by rw [hr'_st] at closed; cases closed
              case issLt => rw [hr'_iss]; have := seq.CYCLE_val; omega
              case estRecvFin => exact fun est => by rw [hr'_st] at est; cases est
              case retransLimitsWf =>
                rw [hr'_r2s]; rewrite [conn.RetransLimits.DEFAULT_eq]; rewrite [conn.MIN_R2_SYN_MS_eq]; rfl
              case synUnaIssSync => exact fun _ => ⟨fun _ => by rw [hr'_una, hr'_iss], fun _ => Or.inl hr'_st⟩
              case tsOffsetSync => exact TsOffsetSync.of_not_may hr'_noOffer
              case receiveShiftSync =>
                exact fun _ => by rw [hr'_st]; exact hr'_rsh_eq.trans receiveShift
              case preSyncClean =>
                exact ⟨(fun h0 => by rw [hr'_st] at h0; cases h0),
                  (fun h0 => by rw [hr'_st] at h0; cases h0),
                  (fun _ => ⟨hr'_rfin, hr'_rbl, by rw [hr'_max, hr'_iss]; omega,
                    hr'_rsh_eq.trans receiveShift, hr'_el⟩)⟩
              case sendMaxLeBuf =>
                exact fun _ => by
                  change row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
                    (match row'.send.fin with
                    | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
                  simp [textStart, hr'_max, hr'_iss, hr'_una, hr'_sbl, hr'_sfin]
          · exact hrows0.rows j rj hsj
        reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
          rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0; simp [inc] at hcar
          · have hn_old := hn.resolve_right hnn
            simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
            exact hrows0.reopen_no_syn_data n hn_old c0 hc0 y m hcar
        all_syns_ws := fun n hn c0 hc0 hnc => by
          rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
            exact fun _ h1 => by cases h1
          · have hn_old := hn.resolve_right hnn
            simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
            exact hrows0.all_syns_ws n hn_old c0 hc0 hnc
        listen_start_clean := fun n hn c0 hc0 hns => by
          rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
            have hfr : nextStart inc.toConn = .fresh := rfl; rw [hfr] at hns; cases hns
          · have hn_old := hn.resolve_right hnn
            simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
            exact hrows0.listen_start_clean n hn_old c0 hc0 hns
        slot_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
          · have hwf := hrows0.slot_wf at_ row hslot
            have sending := TcpLayerTopHandshakeOpenMtu.open_active_mtu_flight _ _ _ _ hoa
            rw [memoryKept, show slotRecordId at_ row' = nm from rfl, hrmtu_nm]
            refine ⟨fitted.receive.sized, fitted.send.sized, fitted.receive_bytes, fitted.send_bytes, fitted.stored hwf.stored.fits,
              ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT_eq]),
              Or.inl hr'_ka, Or.inl hr'_ut,
              (by rw [hr'_set]; exact conn.Settings.DEFAULT_keep_alive_bounds.1),
              (by rw [hr'_set]; exact conn.Settings.DEFAULT_keep_alive_bounds.2),
              (by simp [hr'_idl, hr'_ka, hr'_ut]),
              (fun h0 => by rw [hr'_st] at h0; cases h0),
              (fun h0 => by rw [hr'_st] at h0; cases h0),
              (fun _ => ?_),
              (FlightSlotWf.of_cleared (runsLaw laws) _ _ _ _ _).of_eq
                sending.1, fun _ => sending.2, fun _ => ⟨hr'_sbl, hr'_first⟩, fun put => by rw [hr'_first] at put; cases put⟩
            · exact { len_le := by rw [hr'_sl]; exact Nat.zero_le _
                      apart := by rw [hr'_sl]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                      within := fun x hx => by rw [hr'_sl] at hx; simp [TcpLayerSackInv.boardOf] at hx }
            · exact { len_le := by rw [hr'_el]; exact Nat.zero_le _
                      apart := by rw [hr'_el]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                      within := fun x hx => by rw [hr'_el] at hx; simp [TcpLayerSackInv.boardOf] at hx }
            · exact ⟨by rw [hr'_iss], by rw [hr'_iss, hr'_una], by rw [hr'_una, hr'_nxt],
                by rw [hr'_nxt, hr'_max], by rw [hr'_max]; simp [seq.CYCLE_eq, seq.LIMIT_eq],
                ⟨by rw [hr'_max, hr'_una, hr'_sfin]; simp [finRoom],
                 by apply sendCeil_of_cycle; unfold sendEnd textStart; rw [hr'_iss, hr'_una, hr'_sbl, hr'_sfin]; simp [seq.CYCLE_eq, seq.LIMIT_eq]⟩,
                by rw [hr'_wnd]; simp, by rw [hr'_mwnd]; simp,
                by simp [hr'_ss0], hr'_rsh_le,
                by rw [hr'_irs], by rw [hr'_irs, hr'_rnxt], by rw [hr'_rnxt, hr'_redg],
                by rw [hr'_redg, hr'_rnxt]; simp, by rw [hr'_redg, hr'_rnxt]; simp,
                by rw [hr'_redg]; simp [seq.CYCLE_eq, seq.LIMIT_eq],
                hr'_rc_val, hr'_rt_bnd, by omega, by omega,
                by rw [hr'_kaf, hr'_now], by rw [hr'_unas, hr'_now],
                by rw [hr'_os, hr'_now], by rw [hr'_lh, hr'_now],
                hr'_txm, hr'_cgwf, (fun _ hfin => by rw [hr'_sfin] at hfin; cases hfin),
                by rw [hr'_redg, hr'_rnxt]; simp, Or.inl hr'_ps,
                inc, (by simp [cs']), hrm_new, by omega⟩
          · have hwf := hrows0.slot_wf j rj hsj
            have hne_id := hslot_ne_nm j rj hja hsj
            refine
              { hwf with
                listener := fun hl => by
                  obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.listener hl
                  rw [hrmtu_other _ hm.in_names]
                  exact ⟨hw, c0, by simp [cs', hne_id, cs, hm.in_names, hlast],
                    rowMatchesInc_snoc_fresh_other hthl hne_id hm, hgp⟩
                connected := fun hft => by
                  rcases hwf.connected hft with
                    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                  rw [hrmtu_other _ hm.in_names]
                  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                    c0, by simp [cs', hne_id, cs, hm.in_names, hlast],
                    rowMatchesInc_snoc_fresh_other hthl hne_id hm, hgp⟩ }
        closed_inc_ended := fun n hn c0 hc0 hna => by
          rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
            exact False.elim (hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
              by rw [hr'_st]; simp, rfl, by rw [hrmtu_nm]; exact hrm_new⟩)
          · have hn_old := hn.resolve_right hnn
            simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
            exact hrows0.closed_inc_ended n hn_old c0 hc0 (fun ho => hna (hown_mpr n c0 ho))
        ungiven_places := hrows0.ungiven_places.of_slot hslot fitted.places
          (fun j r => (hslot_cases j r).mp)
          ((Nat.le_succ _).trans_eq hg_val.symm)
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
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
          · rw [hr'_ftw] at hftw; cases hftw
          · exact hrows0.reopen_saved_sync j rj c0 ha0 hftw }
    have hrecs' : MtuRecordsInv incMtu' laws s' cs' := fun j rj hsj => by
      rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
      · rw [show slotRecordId at_ row' = nm from rfl, hrmtu_nm]; simp only [cs', ↓reduceIte]; exact hlast_new
      · have hne_id := hslot_ne_nm j rj hja hsj0
        by_cases hft : HasFourTuple rj.state
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩ :=
            (hrows0.slot_wf j rj hsj0).connected hft
          rw [hrmtu_other _ hm.in_names]; simp only [cs', hne_id, ↓reduceIte, cs, hm.in_names]
          exact hrecs0 j rj hsj0
        · exact LastRecords.of_not_four hft
    obtain ⟨hnb', hdue'⟩ := fresh_open_notBefore_due hnb0 hdue0 hslot_cases hact_cases hclk_le
      hi_rep rfl hr'_tr hr'_tp hr'_ttw hr'_twf hr'_ta hr'_ti
      (by apply UScalar.eq_of_val_eq; simp [hr'_tw, hr'_tr, hr'_tp, hr'_ttw, hr'_ta, hr'_ti])
      (by rw [hr'_st]; simp) hr'_uta hr'_kaa hr'_kow hr'_idl ⟨by rw [hr'_rcfg_eq]; simp, hr'_rcfg_eq⟩
      (fun _ _ => Or.inl hr'_owes) hr'_sfin
      (fun hlt => by exfalso; change row'.send.una.val < row'.send.max.val at hlt; rw [hr'_una, hr'_max] at hlt; omega)
      (fun _ hns => hns hr'_st) (hr'_rst.trans hrst) hrm_new.no_pending_obl
    exact ⟨hreads', hrows', hrecs', hnb', hdue'⟩
  obtain ⟨cs_w, incMtu_w, hr_w, hro_w, hre_w, hnb_w, hdu_w⟩ := rel.witness
  have hw' := hstepWitness cs_w incMtu_w hr_w hro_w hre_w hnb_w hdu_w
  obtain ⟨hBase, waits, trace, agrees, accounted⟩ := rel.resolution
  have hwaiter : WaitersAccounted (mem := mem) s' waits :=
    accounted.of_waiterKept ((WaiterKept.of_rows (before := s) (after := s1) rfl).trans
      (.of_callRows (call := .OpenActive at_ la lp ra rp) (callRows_host_open_active (s := s1) laws ⟨n_cnt, hcnt_s⟩ hhost_open)))
  have hres_eq : resolutions (l ++ [ev]) = resolutions l := by
    simp [resolutions, ev]
  have hkept' : Kept (dynamicMtuForm config key cookieKey initMtu) tcpReadingWithSettle
      (dynLog ++ [.settle (.base ev)])
      (h ++ [.above (.call (.inl (.OpenActive at_ la lp ra rp, data))),
             .up (.answer (.inl (.Named { row := at_, generation := g }, [])))]) := by
    have hall : (dynamicMtuForm config key cookieKey initMtu).Allowed (dynLog ++ [.settle (.base ev)]) := by
      refine ⟨rel.kept.allowed.1, fun mtu hm => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hm with hm0 | hm1
        · exact rel.kept.allowed.2.1 mtu hm0
        · simp at hm1
      · rw [along_settle_base, hdyn_proj]; exact ⟨_, _, hw'.1⟩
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
        HostCalls.form, ev, he, tg, op, uc, CallsEv.above, HostEv.above, Tagged.above,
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
  have hfresh_w : nm ∉ names (toHostLog l) := fun hmem => by
    have := hro_w.gen_mono at_ row'.generation hmem; omega
  have hrel' : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s'
      (dynLog ++ [.settle (.base ev)])
      (h ++ [.above (.call (.inl (.OpenActive at_ la lp ra rp, data))),
             .up (.answer (.inl (.Named { row := at_, generation := g }, [])))]) :=
    { kept := hkept', clock_inv := by rw [along_settle_base]; exact hclk', host_queue := hhq',
      witness := by rw [along_settle_base, hdyn_proj]; exact ⟨_, _, hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1, hw'.2.2.2.2⟩,
      opened := by rw [hdyn_proj, hthl]; exact rel.opened.fresh hfresh_w,
      resolution := by rw [hdyn_proj, hres_eq]; exact ⟨hBase, waits, trace, agrees, hwaiter⟩ }
  refine ⟨g, row', s', ev, hcall, hi_dev.trans rel.clock_inv.device_mtu_eq,
    (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hMssFields.1, hr'_ends,
    hMssFields.2.1, hMssFields.2.2.1, hMssFields.2.2.2, hr'_path_far,
    fun j rj hne => by rw [hslot_cases]; simp [Ne.symm hne, hne],
    hrel', fun cs0 incMtu0 h1 h2 h3 h4 h5 => ?_⟩
  have hw := hstepWitness cs0 incMtu0 h1 h2 h3 h4 h5
  refine ⟨inc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlast_new⟩
  · rw [hdyn_proj]; exact hw.1
  · rw [hdyn_proj]; exact hw.2.1
  · exact hw.2.2.1
  · rw [hdyn_proj]; exact hw.2.2.2.1
  · rw [hdyn_proj]; exact hw.2.2.2.2
  · simp [rowMtuOf]
  · rw [hdyn_proj]; exact hrm_new

end ActiveOpenStep

end TcpDeviceMtu
