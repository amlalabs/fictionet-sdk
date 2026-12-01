import TcpLayerTopRowDeferredOriginNative
import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopClosePullStep
import TcpLayerTopTimersDeferred
import TcpLayerTopTimersReset
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersAuxRfc
import TcpLayerTopHandshakeStatusSetTimes
import TcpLayerTopHandshakeStatusSetRowStep

import TcpLayerTopRowReadsFrame
import TcpLayerTopRowsInvPlusHostCommon

/-! # TcpLayerTopRowsInvPlusHost: call_open_passive refused with the port in use -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section OpenCalls
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Lift `TcpLayerTopHandshakeOpen.call_open_passive_refused_port_in_use` to `CallOblPlus`
(non-conn `.refused` host event keeps `names`, `subLog`, `awaitsAt`, rows, and `cs` unchanged). -/
theorem call_open_passive_refused_port_in_use_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (c : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hcb : bound_of bound = ok cb)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.listen_conflicts mem s row lp cb = ok true) :
    CallOblPlus mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok true := by simpa [Tcp.listen_conflicts, s1] using hconf
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused .PortInUse, out), s1) :=
    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]; simp only [Tcp.host_open_passive, s1, hcb, hrow, hconf1, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let he : HostEv Msg := .refused t aw (tcpBoundAddr bound) .portInUse
  let ev : CallsEv Msg := .host he
  have hnc : ∀ nm x, he ≠ .conn nm x := fun _ _ hc => by simp [he] at hc
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames : names (toHostLog (l ++ [ev])) = names (toHostLog l) := by
    rw [hthl]; exact TcpLayerTopHandshakeHostSpecs.names_snoc_non_conn _ he hnc
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (H.clock_inv.host_time_le a ha ta hta) (by rw [H.clock_inv.clock_eq]; exact ht_ge)
  -- Conflict witness from `listen_conflicts = ok true`
  obtain ⟨n_cnt, hcnt_s, -⟩ := hRows.count_ok
  obtain ⟨bc, hbc, hbc_iff⟩ := TcpLayerTopHandshakeSpecs.listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
  rw [hconf] at hbc; obtain rfl := ok_inj hbc
  obtain ⟨j, rj, _, hsj, hjl, hjp, hov⟩ := hbc_iff.mp rfl
  obtain ⟨-, inc_j, hlast_j, hrm_j, -⟩ := (hRows.slot_wf j rj hsj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hjl
  let nm_j := slotRecordId j rj
  have hrec_j := hR.1 nm_j hrm_j.in_names
  have htot_j : (subLog nm_j (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm_j) := by
    simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length hrec_j.2.2.2.2.2.1
  have hne_j : cs nm_j ≠ [] := by obtain ⟨c0, rest, hc0, -⟩ := hrec_j.1; rw [hc0]; simp
  have hsp_j : cs nm_j = (cs nm_j).dropLast ++ [inc_j] := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne_j] at hlast_j
    have hl := Option.some.inj hlast_j
    rw [← hl, List.dropLast_append_getLast hne_j]
  have hcur_j : current (cs nm_j) (subLog nm_j (toHostLog l)).length = some (inc_j, inc_j.log) := by
    rw [htot_j, hsp_j]
    have hle : TcpLayerTopHandshakeHostLog.totalOwn (cs nm_j).dropLast ≤ TcpLayerTopHandshakeHostLog.totalOwn ((cs nm_j).dropLast ++ [inc_j]) := by
      rw [TcpLayerTopHandshakeHostLog.totalOwn_append]; omega
    rw [TcpLayerTopHandshakeHostLog.current_append_right _ [inc_j] (by simp) hle]
    have hsub : TcpLayerTopHandshakeHostLog.totalOwn ((cs nm_j).dropLast ++ [inc_j]) - TcpLayerTopHandshakeHostLog.totalOwn (cs nm_j).dropLast = inc_j.own.length := by
      rw [TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons, TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
    simp [current, hsub, Conn.log]
  have hne_end : ended inc_j.proto = false := hrm_j.not_ended
  have hph : phase inc_j.agreed inc_j.proto = .start := by rw [hrm_j.phase_eq]; simp [rowPhase, hjl]
  have hlis_j := hrm_j.listen_sync hjl
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hthl]
    obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlis_all, htoL, hpw⟩ := hR
    have hrec_nc : ∀ n, recordAt cs (toHostLog l ++ [he]) n = recordAt cs (toHostLog l) n := fun n => by
      unfold recordAt
      rw [TcpLayerTopHandshakeHostSpecs.subLog_snoc_non_conn n _ he hnc,
          TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn n _ he hnc]
    refine ⟨fun n hn => by
      rw [TcpLayerTopHandshakeHostSpecs.names_snoc_non_conn _ he hnc] at hn
      rw [TcpLayerTopHandshakeHostSpecs.subLog_snoc_non_conn n _ he hnc]
      exact hrecs n hn,
      fun i e hi => by
        by_cases hilt : i < (toHostLog l).length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
          exact hev_all i e hi
        · have hieq : i = (toHostLog l).length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
          subst hieq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          rfl,
      ⟨fun i nm x hi => by
        have hilt : i < (toHostLog l).length := by
          by_contra hge
          have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
          have hieq : i = (toHostLog l).length := by omega
          subst hieq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi; simp [he] at hi
        rw [List.getElem?_append_left hilt] at hi
        intro hopen j0 hj0 x' hj0'
        rw [List.getElem?_append_left (Nat.lt_trans hj0 hilt)] at hj0'
        exact hopen_ok.1 i nm x hi hopen j0 hj0 x' hj0',
       fun i t0 l0 la0 hi => by
        by_cases hilt : i < (toHostLog l).length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
          exact hopen_ok.2 i t0 l0 la0 hi
        · have hieq : i = (toHostLog l).length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
          subst hieq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
          simp only [he, HostEv.refused.injEq] at hi
          obtain ⟨rfl, rfl, rfl, -⟩ := hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          refine ⟨nm_j, hrm_j.in_names, inc_j, inc_j.log, hcur_j, hne_end,
            by change phase inc_j.agreed inc_j.proto ≠ _; rw [hph]; decide,
            by change phase inc_j.agreed inc_j.proto ≠ _; rw [hph]; decide,
            Or.inl ⟨hph, hlis_j.1, ⟨boundToAddr rj.bound, UInt16.ofNat rj.ends.local_port.val, none⟩,
              hlis_j.2.2.2.1, by simp [aw, hjp]⟩⟩⟩,
      fun i nm1 nm2 p hne => by
        by_cases before : i ≤ (toHostLog l).length
        · rw [List.take_append_of_le_length before]; exact huniq_all i nm1 nm2 p hne
        · rw [List.take_of_length_le (by simp; omega), hrec_nc nm1, hrec_nc nm2]
          simpa only [List.take_length] using huniq_all (toHostLog l).length nm1 nm2 p hne,
      fun i nm x t0 l0 b0 r0 p hi hx hp nm' hne => by
        have hilt : i < (toHostLog l).length := by
          by_contra hge
          have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
          have hieq : i = (toHostLog l).length := by omega
          subst hieq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi; simp [he] at hi
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hp ⊢
        exact hact_all i nm x t0 l0 b0 r0 p hi hx hp nm' hne,
      fun i nm1 nm2 aw1 aw2 hne => by
        by_cases before : i ≤ (toHostLog l).length
        · rw [List.take_append_of_le_length before]; exact hlis_all i nm1 nm2 aw1 aw2 hne
        · rw [List.take_of_length_le (by simp; omega), hrec_nc nm1, hrec_nc nm2]
          simpa only [List.take_length] using hlis_all (toHostLog l).length nm1 nm2 aw1 aw2 hne,
      fun n hn idx inc0 hget hend hns => by
        rw [TcpLayerTopHandshakeHostSpecs.names_snoc_non_conn _ he hnc] at hn
        have horig := htoL n hn idx inc0 hget hend hns
        dsimp only at horig ⊢
        have hbl := TcpLayerTopHandshakeHostSpecs.blocked_insert_iff (toHostLog l) [] he hnc cs n
          (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
        simp only [List.append_nil] at hbl
        cases hsuc : (cs n)[idx + 1]? with
        | none => rw [hsuc] at horig; exact hbl.mpr horig
        | some d => rw [hsuc] at horig; exact ⟨horig.1.trans hbl.symm, horig.2.trans (not_congr hbl.symm)⟩,
      by rw [List.pairwise_append]
         exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => by
           rw [List.mem_singleton] at hb; subst hb
           simp only [he, HostEv.time, Option.some.injEq] at htb; subst htb
           exact hhost_le a ha ta hta⟩⟩
  have hrm_mp : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hm =>
    { hm with
      in_names := by rw [hnames]; exact hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn _ _ he hnc]; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostSpecs.subLog_snoc_non_conn _ _ he hnc]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn _ _ he hnc]; exact b5, b6, b7⟩ }
  have hrm_mpr : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hm =>
    { hm with
      in_names := by rw [← hnames]; exact hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn _ _ he hnc] at a4; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostSpecs.subLog_snoc_non_conn _ _ he hnc] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn _ _ he hnc] at b5; exact b5, b6, b7⟩ }
  have hact_mp : ∀ j r0 c0, ActiveRowInc mem laws s1 cs (l ++ [ev]) j r0 c0 →
      ActiveRowInc mem laws s cs l j r0 c0 := fun j r0 c0 ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hlat_eq : r.latest (l ++ [ev]) = t := TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, H.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopHandshakeSpecs.nonDecreasing_snoc_ev H.clock_inv.non_decreasing rfl ht_ge
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ [ev])
      (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))]) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := H.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := H.kept.above
    refine ⟨⟨⟨cs, hR'⟩, by rw [howed_eq]; exact H.kept.allowed.2.1,
      by rw [hrep_eq]; exact H.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append H.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below =
        tookBelow tcpReading [] (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))])
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, CallsEv.below, HostEv.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above =
        tookAbove tcpReading [] (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))])
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, aw, CallsEv.above, HostEv.above, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up
        (ups (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))]))
        ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append H.kept.up
        (by simp only [ups, ev, he, CallsEv.up, HostEv.up, List.flatMap_singleton]; exact .cons (Or.inl ⟨.portInUse, trivial, rfl⟩) .nil)
    · show List.Forall₂ tcpReading.down
        (downs (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))]))
        ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append H.kept.down (by simp [downs, ev, he, CallsEv.down, HostEv.down])
  have hRows' : RowsInv mem laws config key s1 cs (l ++ [ev]) :=
    { count_ok := hRows.count_ok
      gen_mono := fun j r0 g hs hmem => hRows.gen_mono j r0 g hs (by rwa [hnames] at hmem)
      cold_mask_sound := hRows.cold_mask_sound
      live_no_reset := hRows.live_no_reset
      live_no_close_report := hRows.live_no_close_report
      est_fin_none := hRows.est_fin_none
      est_recv_fin := hRows.est_recv_fin
      rx_shift_eq := hRows.rx_shift_eq
      retrans_limits_wf := hRows.retrans_limits_wf
      syn_una_iss_sync := hRows.syn_una_iss_sync
      ts_offset_sync := hRows.ts_offset_sync
      receive_shift_sync := hRows.receive_shift_sync
      pre_sync_clean := hRows.pre_sync_clean
      send_max_le_buf := hRows.send_max_le_buf
      reopen_no_syn_data := fun n hn => hRows.reopen_no_syn_data n (by rwa [hnames] at hn)
      listen_start_clean := fun n hn => hRows.listen_start_clean n (by rwa [hnames] at hn)
      all_syns_ws := fun n hn => hRows.all_syns_ws n (by rwa [hnames] at hn)
      slot_wf := fun j r0 hs => by
        have hwf := hRows.slot_wf j r0 hs
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun hl => ?_, fun hft => ?_⟩
        · obtain ⟨w, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
          exact ⟨w, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩ :=
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hna => by
        have hn0 : n ∈ names (toHostLog l) := by rwa [hnames] at hn
        obtain ⟨hend, hrest, _⟩ := hRows.closed_inc_ended n hn0 c0 hc0
          (fun ⟨j, r0, h1, h2, h3, h4⟩ => hna ⟨j, r0, h1, h2, h3, hrm_mp _ _ _ h4⟩)
        exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest_local hR'
          (hRows.reopen_no_syn_data n hn0) (hRows.listen_start_clean n hn0) (hRows.all_syns_ws n hn0 c0 hc0)
          (fun e he' ta hta => by
            rw [hlat_eq]; rw [hthl, List.mem_append, List.mem_singleton] at he'
            rcases he' with hmem | rfl
            · exact hhost_le e hmem ta hta
            · simp only [he, HostEv.time, Option.some.injEq] at hta; omega)
          hrec' hn hc0 hend⟩
      unique_tcb := hRows.unique_tcb
      unique_listen := hRows.unique_listen
      reopen_saved_sync := fun j r0 c0 ha => hRows.reopen_saved_sync j r0 c0 (hact_mp j r0 c0 ha) }
  have hClock' : ClockInv mem laws config.receive_bytes key s1 (l ++ [ev]) :=
    { key_eq := H.clock_inv.key_eq, non_decreasing := hnd', clock_eq := hclk_eq,
      host_time_le := fun e he' ta hta => by
        rw [hthl, List.mem_append, List.mem_singleton] at he'
        rcases he' with hmem | rfl
        · exact Nat.le_trans (H.clock_inv.host_time_le e hmem ta hta) hclk_le
        · simp only [he, HostEv.time, Option.some.injEq] at hta; subst hta; change t ≤ eff.val; rw [hclk_eq, hlat_eq],
      owed_cap_pos := H.clock_inv.owed_cap_pos, owed_cap_ok := H.clock_inv.owed_cap_ok,
      owed_len_le := H.clock_inv.owed_len_le, owed_start_lt := H.clock_inv.owed_start_lt,
      turn_bound := H.clock_inv.turn_bound,
      deferred_clock := fun hne => Nat.le_trans (H.clock_inv.deferred_clock hne) hclk_le,
      row_now_le := fun j r0 hs => Nat.le_trans (H.clock_inv.row_now_le j r0 hs) hclk_le
      row_ecn_hold_clock := fun j r0 hs =>
        (H.clock_inv.row_ecn_hold_clock j r0 hs).clock_mono hclk_le
      row_fresh_isn := fun j r0 hs =>
        (H.clock_inv.row_fresh_isn j r0 hs).clock_mono hclk_le }
  have hQueue' : HostQueueInv mem laws s1 (l ++ [ev]) :=
    { owed_match := by rw [howed_eq]; exact H.host_queue.owed_match,
      deferred_rows_sync := H.host_queue.deferred_rows_sync,
      deferred_row_logged := fun j r0 hs hne hcd => List.mem_append_left _ (H.host_queue.deferred_row_logged j r0 hs hne hcd),
      deferred_tw_live := fun j r0 hs hne hcd => (H.host_queue.deferred_tw_live j r0 hs hne hcd),
      deferred_owed_imp := H.host_queue.deferred_owed_imp,
      deferred_mask_bits := H.host_queue.deferred_mask_bits,
      deferred_at_far := H.host_queue.deferred_at_far,
      reports_owed_sound := H.host_queue.reports_owed_sound,
      advice_owed_sound := H.host_queue.advice_owed_sound,
      pending_reports_match := by rw [hrep_eq]; exact H.host_queue.pending_reports_match }
  have hPlus' : TcpTopInvPlus mem laws config key s1 (l ++ [ev])
      (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))]) :=
    ⟨hKept', hClock', hQueue', ⟨cs, hR', ⟨hRows', hRec⟩,
      { rto_floor := fun j r0 c0 ha => hNB.rto_floor j r0 c0 (hact_mp j r0 c0 ha),
        persist_floor := fun j r0 c0 ha => hNB.persist_floor j r0 c0 (hact_mp j r0 c0 ha),
        persist_at_una := fun j r0 c0 ha => (hNB.persist_at_una j r0 c0 (hact_mp j r0 c0 ha)).clock_mono hclk_le,
        time_wait_exact := fun j r0 c0 ha => hNB.time_wait_exact j r0 c0 (hact_mp j r0 c0 ha),
        time_wait_only := hNB.time_wait_only, user_timeout_valid := hNB.user_timeout_valid,
        idle_positive_and_eligible := hNB.idle_positive_and_eligible,
        idle_deadlines_exact := hNB.idle_deadlines_exact,
        rtt_min_floor := hNB.rtt_min_floor, timers_wake_eq := hNB.timers_wake_eq },
      { owed_conn_replies := fun j r0 c0 ha => hDue.owed_conn_replies j r0 c0 (hact_mp j r0 c0 ha),
        active_open_syn_due := fun j r0 c0 ha hss hnx =>
          (hDue.active_open_syn_due j r0 c0 (hact_mp j r0 c0 ha) hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩),
        fin_queued_ready := fun j r0 c0 ha => hDue.fin_queued_ready j r0 c0 (hact_mp j r0 c0 ha),
        ack_deadline_armed := fun j r0 c0 idx rx ha hidx hna hno => by
          obtain ⟨a1, a2, a3, hdisj⟩ := hDue.ack_deadline_armed j r0 c0 idx rx (hact_mp j r0 c0 ha) hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3),
        unacked_rto_armed := fun j r0 c0 t0 ha heo => by
          obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed j r0 c0 t0 (hact_mp j r0 c0 ha) heo
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le)),
        unacked_retransmit_armed := fun j r0 c0 ha hlt => by
          rcases hDue.unacked_retransmit_armed j r0 c0 (hact_mp j r0 c0 ha) hlt with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl (d2.clock_mono hclk_le))
          · exact Or.inr (Or.inr d3),
        zwp_armed := fun j r0 c0 b ha hpw hlen => by
          obtain ⟨h1, h2⟩ := hDue.zwp_armed j r0 c0 b (hact_mp j r0 c0 ha) hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le)),
        fin_queued_progress := fun j r0 c0 ha hq => by
          rcases hDue.fin_queued_progress j r0 c0 (hact_mp j r0 c0 ha) hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _)))),
        unsent_progress := fun j r0 c0 ha hft hns hpos hum => by
          rcases hDue.unsent_progress j r0 c0 (hact_mp j r0 c0 ha) hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _))),
        pending_reset_tracked := hDue.pending_reset_tracked,
        pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }⟩,
      (by rw [hthl]; exact H.no_wire_close.append (NoWireClose.nonConn (fun _ _ eq => by simp [he] at eq))),
      (by rw [hthl]; exact H.no_rtt_cleared.append (NoRttClearLog.nonConn (fun _ _ eq => by simp [he] at eq))),
      (by rw [hthl]; exact H.open_first.append (NoActiveOpen.nonConn (by intro _ _ eq; simp [he] at eq)))⟩
  have hOT_ev : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      H.clock_inv hR hRows hClock' hQueue' hR' hRows'
      (fun _ member => List.mem_append_left _ member) ht_ge (Nat.le_of_eq hlat_eq)
    · intro j rj c0 active
      exact Or.inl ⟨rfl, (hact_mp j rj c0 active).2.2.2.in_names⟩
    · intro n hn c0 hc0 hna
      exact Or.inl ⟨by rwa [hnames] at hn, hc0, fun ⟨j, r0, h1, h2, h3, h4⟩ => hna ⟨j, r0, h1, h2, h3, hrm_mp _ _ _ h4⟩⟩
    · exact hKept'.allowed.2.2.2.2.1
  exact ⟨(.Refused .PortInUse, out), s1, [ev], hcall, hPlus',
    fun e hm t' ht' => by rw [List.mem_singleton] at hm; subst hm; simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev, he, CallsEv.time, HostEv.time] at ht'; exact ht'.symm,
    hOT_ev⟩

end OpenCalls

end TcpLayerTopRowsInvPlusHost
