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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Frame.Host.NoProcAgreed
import TcpLayer.Lemmas.Handshake.Open.Fresh.Active.StepFreshOpenActiveWithEstimator
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.RowsInvPlus.Host.ActiveFields
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.Fresh.Splice
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.Tcp.ConnectConflicts
import TcpLayer.Effect.Tcp.OwedMatchesEnds
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Records

/-! # TcpLayerTopRowsInvPlusHost: the fresh active open -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section OpenCalls

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Fresh active OPEN (`Closed` slot with `reset = None`) over `TcpTopInvPlus`,
built directly on public `TcpLayerTopHandshakeOpen.step_fresh_open_active_with_estimator`
+ `tcpTopInvPlus_of_fresh_open_splice` + `rowRecords_of_open_active_mtu`, at the
device MTU `deviceMtu` (positive device MSS). -/
theorem step_fresh_open_active_plus
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data : Slice U8) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (heq_in : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_in { s with clock := eff })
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
      s_in.generation + 1#u64 = ok g ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_active_with_mtu
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ends eff g deviceMtu = ok (.Ok (), row') ∧
      ev = openedActive { row := at_, generation := g } la lp ra rp t ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu
        { s_in with rows := back (some row'),
                    generation := g }
        (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data)),
               .up (.answer (.Named { row := at_, generation := g }, []))]) ∧
      OnTime r l [ev] t t := by
  have hgen_in : s_in.generation = s.generation := heq_in.generation
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  obtain ⟨g, row', back, ev, ⟨hg, hmut, hoa, hev_t, hRel', hOT⟩, hev_eq, -, -⟩ :=
    TcpLayerTopHandshakeOpen.step_fresh_open_active_with_estimator now eff at_ la lp ra rp net
      data row H.toRel heff heq_in hnet hv6 hslot hcl hrst hgen hrep0 hconf href hpos
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row'), generation := g }
  let nm' : Nat := slotRecordId at_ row'
  let tg : Tagged Msg := ⟨none, some (.active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩),
    .entry (.user t (.openActive (some (tcpToAddr la)) false none))⟩
  have hrow'_facts : row'.state = .SynSent ∧ row'.ends = ends ∧ row'.generation = g := by
    obtain ⟨r0, rowFacts, -⟩ := TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row ends eff g deviceMtu hpos href
    rw [hoa] at rowFacts
    obtain ⟨heq0, hst, hgen', hends, -⟩ := rowFacts
    obtain rfl := (Prod.mk.inj (ok_inj heq0)).2
    exact ⟨hst, hends, hgen'⟩
  have hgen_val : row'.generation.val = s.generation.val + 1 := by
    obtain ⟨g0, hg0, hg0_val⟩ := TcpLayerTopHandshakeOpen.next_generation_spec (hgen_in ▸ hgen)
    rw [hg] at hg0; obtain rfl := ok_inj hg0
    rw [hrow'_facts.2.2, hg0_val, hgen_in]
  have hfresh : nm' ∉ names (toHostLog l) := by
    intro hmem
    obtain ⟨_, _, ⟨hrows, _⟩, _, _⟩ := H.witness
    have hle := hrows.gen_mono at_ row'.generation hmem
    omega
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row, _⟩ := heq_in
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    change s.clock.val ≤ s_in.clock.val; rw [hi_clk]; change s.clock.val ≤ eff.val; rw [heff]; exact Nat.le_max_left _ _
  rw [hev_eq] at hRel'
  have hPlus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [.host (.conn nm' tg)])
      (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data)),
             .up (.answer (.Named { row := at_, generation := g }, []))]) := by
    refine tcpTopInvPlus_of_fresh_open_splice H hRel' hslot hcl hcnt' hrow' rfl
      (by rw [hrow'_facts.1]; exact conn.State.noConfusion) hfresh hclk_le
      (fun n hne => TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne) (toHostLog l) tg) ?_
    intro cs cs_rel' hR hRows hR_rel' hRows_rel'
    have hthl : toHostLog (l ++ [.host (.conn nm' tg)]) = toHostLog l ++ [.conn nm' tg] := by
      rw [toHostLog_append]; rfl
    have hnm_in : nm' ∈ names (toHostLog (l ++ [.host (.conn nm' tg)])) := by
      rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; simp [names]
    have hsub_nm : subLog nm' (toHostLog (l ++ [.host (.conn nm' tg)])) = [tg] := by
      rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append,
        TcpLayerTopHandshakeHostLog.subLog_eq_nil_of_not_mem_names hfresh]
      simp [subLog]
    have hrec_nm := hR_rel'.1 nm' hnm_in
    rw [hsub_nm] at hrec_nm
    obtain ⟨inc', hcs_eq, hstart, hcar, hown, htag, hok⟩ := recReads_singleton_open hrec_nm rfl
    obtain ⟨n_cnt, hcnt_s, hat_lt0, hrow_s⟩ := hslot
    have hslot_at' : SlotSome mem s' at_ row' :=
      ⟨n_cnt, hcnt'.trans hcnt_s, hat_lt0, by rw [hrow' at_]; simp⟩
    have hft_row' : HasFourTuple row'.state := by rw [hrow'_facts.1]; trivial
    obtain ⟨inc0, hlast0, hrm0, -⟩ :=
      (hRows_rel'.connected hslot_at' hft_row').matched
    have hinc0_eq : inc0 = inc' := by
      have : (cs_rel' nm').getLast? = some inc0 := hlast0
      rw [hcs_eq, List.getLast?_singleton, Option.some.injEq] at this
      exact this.symm
    subst inc0
    have hpair_eq : inc'.pair = endsToPair ends := by
      have hp := hrm0.pair_eq hft_row'
      change endsToPair row'.ends = inc'.pair at hp
      rw [hrow'_facts.2.1] at hp
      exact hp.symm
    have hinc'_log : inc'.log = [Ev.entry (Entry.user t (.openActive (some (tcpToAddr la)) false none))] := by
      show inc'.carried ++ inc'.own = _; rw [hcar, hown]; rfl
    have hinc'_proto : inc'.proto = [] := by
      change proj (entries inc'.log) = []; rw [hinc'_log]; rfl
    obtain ⟨bc_c, hbc_c, hbc_c_iff⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s n_cnt hcnt_s at_ ends
    rw [hconf] at hbc_c; obtain rfl := ok_inj hbc_c
    have hno_tcb_ends : ∀ nm0, nm0 ≠ nm' →
        endsToPair ends ∉ (recordAt (fun n => if n ∈ names (toHostLog l) then cs n else []) (toHostLog l) nm0).tcbs := by
      intro nm0 _ hmem_tcb
      by_cases hnm0_in : nm0 ∈ names (toHostLog l)
      · have hrec0 := hR.1 nm0 hnm0_in
        simp only [hnm0_in, ↓reduceIte] at hrec0
        have htot : (subLog nm0 (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm0) := by
          simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length hrec0.2.2.2.2.2.1
        have hne_cs : cs nm0 ≠ [] := by obtain ⟨c0, rest, hc0, -⟩ := hrec0.1; rw [hc0]; simp
        let init0 := (cs nm0).dropLast
        let c_last := (cs nm0).getLast hne_cs
        have hsp : cs nm0 = init0 ++ [c_last] := (List.dropLast_append_getLast hne_cs).symm
        have hcur : current (cs nm0) (subLog nm0 (toHostLog l)).length = some (c_last, c_last.log) := by
          rw [htot, hsp, TcpLayerTopHandshakeHostLog.current_append_right init0 [c_last] (by simp)
            (by rw [TcpLayerTopHandshakeHostLog.totalOwn_append]; omega)]
          have hsub : TcpLayerTopHandshakeHostLog.totalOwn (init0 ++ [c_last]) - TcpLayerTopHandshakeHostLog.totalOwn init0 = c_last.own.length := by
            rw [TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
              TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
          simp [current, hsub, Conn.log]
        unfold recordAt stateOf at hmem_tcb
        simp only [hnm0_in, ↓reduceIte] at hmem_tcb
        rw [hcur] at hmem_tcb; dsimp only at hmem_tcb
        split at hmem_tcb
        · cases hmem_tcb
        · rename_i hne_end
          have hne_end' : ended c_last.proto = false := by cases h0 : ended c_last.proto <;> simp_all [Conn.proto]
          have hc_in : c_last ∈ cs nm0 := by rw [hsp]; exact List.mem_append_right _ (List.mem_singleton_self _)
          have hown : ActiveRowOwns deviceMtu mem laws s l nm0 c_last := by
            by_contra hno
            have hend := (hRows.closed_inc_ended nm0 hnm0_in c_last hc_in hno).1
            rw [hend] at hne_end'; cases hne_end'
          obtain ⟨j, rj, hsj, hne_cl, _, hrm_j⟩ := hown
          split at hmem_tcb
          · split at hmem_tcb
            · cases hwa : awaitsAt nm0 (toHostLog l) <;> simp [hwa] at hmem_tcb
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
                have hends_eq : rj.ends = ends := TcpLayerTopHandshakeOpen.endsToPair_inj ((hrm_j.pair_eq hft_j).trans hmem_tcb.symm)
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
            have hends_eq : rj.ends = ends := TcpLayerTopHandshakeOpen.endsToPair_inj ((hrm_j.pair_eq hft_j).trans hmem_tcb.symm)
            exact absurd (hbc_c_iff.mpr ⟨j, rj, hja, hsj, hft_j, hends_eq⟩) (by decide)
      · unfold recordAt stateOf at hmem_tcb
        simp [hnm0_in, current] at hmem_tcb
    have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
      intro a ha ta tb hta htb
      simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
      exact Nat.le_trans (H.clock_inv.host_time_le a ha ta hta)
        (by rw [H.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
    have quiet : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc'.proto := by
      rw [hinc'_proto]
      simp [TcpLayerTopHandshakeSynSentAgreedBase.NoProc, rxs]
    have hokDefault : inc'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig := by
      have converted := TcpLayerTopFrameHostNoProcAgreed.incOk_agreed_noProc
        (offer' := fun _ => []) (handed' := false) inc'.agreed quiet
        (TcpLayerTopFrameHostNoProcAgreed.hostHandedOff_false_of_noProc quiet) hok
        (fun _ _ _ sent => by simp [hinc'_proto, txs] at sent)
      simpa using converted
    have hR_comb : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.host (.conn nm' tg)]))
        (fun n => if n = nm' then [inc'] else if n ∈ names (toHostLog l) then cs n else []) (tcpCookieTags cookieKey) := by
      rw [hthl]
      refine TcpLayerTopHandshakeHostLog.hostReads_snoc_fresh_conn hR nm' tg inc' hfresh hstart hcar hown
        (fun h0 => by rw [hinc'_proto] at h0; cases h0) htag hokDefault trivial hht_le
        (fun nm0 p hne hp => by
          have hst_eq : (stateOf [inc'] 1 (awaitsAt nm' (toHostLog l ++ [.conn nm' tg]))).tcbs = [endsToPair ends] := by
            unfold stateOf
            have hc : current [inc'] 1 = some (inc', inc'.log) := by
              simp [current, hown, Conn.log, hcar]
            rw [hc]; dsimp only
            have he0 : ended (proj (entries inc'.log)) = false := by rw [hinc'_log]; rfl
            have hp0 : phase inc'.agreed (proj (entries inc'.log)) = .start := by rw [hinc'_log]; rfl
            have hl0 : listens inc'.log = false := by rw [hinc'_log]; rfl
            have ha0 : activeOpen inc'.log = true := by rw [hinc'_log]; rfl
            rw [he0, hp0, hl0, ha0, hpair_eq]; rfl
          rw [hst_eq, List.mem_singleton] at hp; subst hp
          exact hno_tcb_ends nm0 hne)
        (fun _ _ _ _ p _ hp nm0 hne => by
          rcases hp with hx | rfl
          · cases hx
          · rw [hpair_eq]; exact hno_tcb_ends nm0 hne)
        hRows.handOffs_complete (by intro t h; cases h)
    exact ⟨inc', hcs_eq, hR_comb,
      (rowRecords_of_open_active_mtu (lwB := bufLaw laws) (lwE := runsLaw laws) (ends := ends) (mtu := deviceMtu) hpos hcl (hRows.next_rtt_default at_ row ⟨n_cnt, hcnt_s, hat_lt0, hrow_s⟩) href hoa hcar hown).1⟩
  exact ⟨g, row', back, ev, hg, hmut, hoa,
    hev_eq.trans (by simp only [slotRecordId, hrow'_facts.2.2]; rfl), hev_eq ▸ hPlus', hOT⟩

/-- Fresh active OPEN (`reset = None`) over `TcpTopInvPlus`. -/
theorem call_open_active_fresh_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hnet : network_of la ra = ok (some net))
    (hv6 : TcpEffect.V6Device net deviceMtu)
    (hslot : SlotSome mem s row c)
    (hcl : c.state = .Closed) (hrst : c.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX) (hrep0 : c.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok none)
    (howed : Tcp.owed_matches_ends mem s { network := net, local_port := lp, remote_port := rp } = ok false) :
    CallSteps mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data)
      (openActiveSteps mem s row la lp ra rp data) := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have ho : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c) := slotSome_row hslot
  obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s row
  have hbreus : breus = true := hreus_iff.mpr ⟨c, ho, hgen, hrep0, fun imp => absurd hrst imp⟩
  rw [hbreus] at hreus
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
  have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by simpa [TcpEffect.Tcp.owed_matches_ends_eq, s1] using howed
  have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
    rw [← show c.incarnation.state = .Closed from hcl]
  by_cases stopped : TcpEffect.deviceMss net deviceMtu = 0#u64 ∨ lp = 0#u16
  · let te : fictionet_interface_streams.tcp.TcpError :=
      if TcpEffect.deviceMss net deviceMtu = 0#u64 then .InsufficientResources else .ConnectionIllegal
    let err : CallError :=
      if TcpEffect.deviceMss net deviceMtu = 0#u64 then .insufficientResources else .connectionIllegal
    have matched : tcpErrorMatches te err := by
      by_cases zero : TcpEffect.deviceMss net deviceMtu = 0#u64 <;>
        simp [te, err, zero, tcpErrorMatches]
    have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
        ok ((.Refused te, []), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
        have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows row = ok (some c) := ho
        rw [hs1, H.clock_inv.device_mtu_eq]; simp only [TcpEffect.Tcp.host_open_active_eq]
        rw [hnet, bind_ok]; dsimp only
        rw [hends, hrow1, bind_ok]; dsimp only
        simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
        rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show c.incarnation.state = .Closed from hcl]
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        rw [hc_cl_eq, href, bind_ok]; dsimp only
        rw [hreus1, bind_ok]; simp only [↓reduceIte]
        rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases zero : TcpEffect.deviceMss net deviceMtu = 0#u64
        · simp only [te, zero, ↓reduceIte]
        · have localZero := stopped.resolve_left zero
          simp only [te, zero, localZero, ↓reduceIte])
    exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
      te err H heff hcall
      (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) matched
  have hzero : TcpEffect.deviceMss net deviceMtu ≠ 0#u64 := fun zero => stopped (.inl zero)
  have hport : lp ≠ 0#u16 := fun zero => stopped (.inr zero)
  have hpos : 0 < (TcpEffect.deviceMss net deviceMtu).val := by
    rcases Nat.eq_zero_or_pos (TcpEffect.deviceMss net deviceMtu).val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by rw [h0]; rfl)) hzero
    · exact h0
  obtain ⟨s_fl, hfl, heq_fl, -⟩ := TcpLayerTopHandshakeConnSpecs.flush_row_reset_none_spec laws.rows s1 row
    (Or.inr ⟨c, ho, hrst⟩)
  have hkey_fl : s_fl.key = key := heq_fl.2.2.2.1.trans H.clock_inv.key_eq
  obtain ⟨g, row', back, ev, hg, hmut, hoa, event, hPlus'', hforward⟩ :=
    step_fresh_open_active_plus now eff row la lp ra rp net data c
      H heff heq_fl hnet hv6 hslot hcl hrst hgen hrep0 hconf href hpos
  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'), generation := g }
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Named { row := row, generation := g }, []), s'') :=
    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows row = ok (some c) := ho
      rw [hs1, H.clock_inv.device_mtu_eq]; simp only [TcpEffect.Tcp.host_open_active_eq]
      rw [hnet, bind_ok]; dsimp only
      rw [hends, hrow1, bind_ok]; dsimp only
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show c.incarnation.state = .Closed from hcl]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [hc_cl_eq, href, bind_ok]; dsimp only
      rw [hreus1, bind_ok]; simp only [↓reduceIte]
      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hzero, hport, ↓reduceIte]
      rw [hfl, bind_ok, hg, bind_ok, hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [TcpEffect.open_active_on_device_eq, hoa, bind_ok]
      simp only [bind_ok, uncurry_apply_pair]
      rfl)
  have hev_t : ev.time = some t := by rw [event]; rfl
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
  exact .intro hcall (by simp only [openActiveSteps, resetSteps, rowAt_of_read ho, hrst, event]; rfl) hPlus'' hAt hforward

end OpenCalls

#print axioms call_open_active_fresh_plus

end TcpLayerTopRowsInvPlusHost
