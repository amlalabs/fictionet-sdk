import TcpLayerTopHandshakeArriveBase
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeStatusSetTimes
import TcpLayerTopHandshakeStatusSetRowStep
import TcpLayerTopHandshakeOnTime
import TcpLayerTopHandshakeOpenListen
import TcpLayerTopDataRelOnTime
import Endpoints
import TcpLayerTopHandshakeOpenFlushReset

/-! # TcpLayerTopHandshakeOpen: OPEN passive refused with the port in use -/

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

/-! ## `OpenPassive` `PortInUse` refusal (`HostEv.refused ... .portInUse`) -/

theorem call_open_passive_refused_port_in_use {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hcb : bound_of bound = ok cb)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.listen_conflicts mem s row lp cb = ok true) :
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok true := by
    simpa [Tcp.listen_conflicts, s1] using hconf
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused .PortInUse, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_passive, s1, hcb, hrow, hconf1, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let he : HostEv Msg := .refused t aw (tcpBoundAddr bound) .portInUse
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenPassive row lp bound, data, out)),
    .up (.answer (.Refused .PortInUse, out))]
  have hnc : ∀ nm x, he ≠ .conn nm x := fun _ _ hc => by simp [he] at hc
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames : names (toHostLog (l ++ [ev])) = names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> rfl
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [hRel.clock_inv.clock_eq]; exact ht_ge)
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  -- Extract conflicting listener from `listen_conflicts = ok true`
  obtain ⟨n_cnt, hcnt_s, -⟩ := hrows.count_ok
  obtain ⟨bc, hbc, hbc_iff⟩ := listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
  rw [hconf] at hbc; obtain rfl := ok_inj hbc
  obtain ⟨j, rj, _, hsj, hjl, hjp, _⟩ := hbc_iff.mp rfl
  obtain ⟨-, inc_j, hlast_j, hrm_j, -⟩ := (hrows.slot_wf j rj hsj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hjl
  let nm_j := slotRecordId j rj
  have hcur_j : current (cs nm_j) (subLog nm_j (toHostLog l)).length = some (inc_j, inc_j.log) := by
    have hrec_j := hreads.1 nm_j hrm_j.in_names
    have htot : (subLog nm_j (toHostLog l)).length = totalOwn (cs nm_j) := by
      simpa [totalOwn] using congrArg List.length hrec_j.2.2.2.2.2.1
    have hne_cs : cs nm_j ≠ [] := fun h0 => by rw [h0] at hlast_j; cases hlast_j
    let init_j := (cs nm_j).dropLast
    let last_j := (cs nm_j).getLast hne_cs
    have hsp : cs nm_j = init_j ++ [last_j] := (List.dropLast_append_getLast hne_cs).symm
    rw [hsp] at hlast_j
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast_j
    have hlast_eq : last_j = inc_j := hlast_j
    rw [hlast_eq] at hsp
    rw [htot, hsp, current_append_right init_j [inc_j] (by simp)
      (by rw [totalOwn_append]; omega)]
    have hsub : totalOwn (init_j ++ [inc_j]) - totalOwn init_j = inc_j.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    simp [current, hsub, Conn.log]
  -- Build `HostReads` on `toHostLog l ++ [he]` with `cs`
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hthl]
    obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlis_all, hto_listen, hpw⟩ := hreads
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm hnm
      rw [names_snoc_non_conn _ he hnc] at hnm
      rw [subLog_snoc_non_conn nm _ he hnc]
      exact hrecs nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hev_all i e hi
      · have heq : i = (toHostLog l).length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; rfl
    · constructor
      · intro i nm x hi hop j0 hj0 x' hj'
        have hilt : i < (toHostLog l).length := by
          by_contra hge
          have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
          have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp [he] at hi
        rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hj0 hilt)] at hj'
        exact hopen_ok.1 i nm x hi hop j0 hj0 x' hj'
      · intro i t0 aw0 la0 hi
        by_cases hlt : i < (toHostLog l).length
        · rw [List.getElem?_append_left hlt] at hi
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
          exact hopen_ok.2 i t0 aw0 la0 hi
        · have heq : i = (toHostLog l).length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, he, HostEv.refused.injEq] at hi
          obtain ⟨rfl, rfl, rfl, -⟩ := hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          obtain ⟨hlis_ev, _, _, haw_j, -, -⟩ := hrm_j.listen_sync hjl
          have hph_j : phase inc_j.agreed inc_j.proto = .start := by
            rw [hrm_j.phase_eq]; simp [rowPhase, hjl]
          exact ⟨nm_j, hrm_j.in_names, inc_j, inc_j.log, hcur_j, hrm_j.not_ended,
            (by show phase inc_j.agreed inc_j.proto ≠ .synSent; rw [hph_j]; simp),
            (by show phase inc_j.agreed inc_j.proto ≠ .synReceived; rw [hph_j]; simp),
            Or.inl ⟨hph_j, hlis_ev, _, haw_j, by simp [aw, hjp]⟩⟩
    · intro i nm₁ nm₂ p hne hp1
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle] at hp1 ⊢
        exact huniq_all i nm₁ nm₂ p hne hp1
      · have hge : (toHostLog l ++ [he]).length ≤ i := by simp; omega
        rw [List.take_of_length_le hge] at hp1 ⊢
        have hrec_eq : ∀ n, recordAt cs (toHostLog l ++ [he]) n = recordAt cs (toHostLog l) n := fun n => by
          unfold recordAt; rw [subLog_snoc_non_conn n _ he hnc, awaitsAt_snoc_non_conn n _ he hnc]
        rw [hrec_eq nm₁] at hp1; rw [hrec_eq nm₂]
        have := huniq_all (toHostLog l).length nm₁ nm₂ p hne
        simpa using this (by simpa using hp1)
    · intro i nm x t0 l0 b0 r0 p hi hx hp nm' hne
      have hilt : i < (toHostLog l).length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        have heq : i = (toHostLog l).length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp [he] at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hp ⊢
      exact hact_all i nm x t0 l0 b0 r0 p hi hx hp nm' hne
    · intro i nm₁ nm₂ aw₁ aw₂ hne
      by_cases before : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length before]
        exact hlis_all i nm₁ nm₂ aw₁ aw₂ hne
      · have past : (toHostLog l ++ [he]).length ≤ i := by simp; omega
        rw [List.take_of_length_le past]
        have records : ∀ n, recordAt cs (toHostLog l ++ [he]) n =
            recordAt cs (toHostLog l) n := fun n => by
          unfold recordAt
          rw [subLog_snoc_non_conn n _ he hnc, awaitsAt_snoc_non_conn n _ he hnc]
        rw [records nm₁, records nm₂]
        simpa only [List.take_length] using
          hlis_all (toHostLog l).length nm₁ nm₂ aw₁ aw₂ hne
    · intro n named idx inc member ended next
      rw [names_snoc_non_conn _ he hnc] at named
      have original := hto_listen n named idx inc member ended next
      dsimp only at original ⊢
      have blocked := blocked_insert_iff (toHostLog l) [] he hnc cs n
        (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      simp only [List.append_nil] at blocked
      cases successor : (cs n)[idx + 1]? with
      | none => rw [successor] at original; exact blocked.mpr original
      | some following =>
        rw [successor] at original
        exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => by
        rw [List.mem_singleton] at hb; subst hb
        simp only [he, HostEv.time, Option.some.injEq] at htb; subst htb
        exact hhost_le a ha ta hta⟩
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, xs, CallsEv.below, HostEv.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, aw, xs, CallsEv.above, HostEv.above, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      refine forall₂_append hRel.kept.up ?_
      simp only [xs, ups, ev, he, CallsEv.up, HostEv.up, List.flatMap_singleton]
      exact .cons (Or.inl ⟨.portInUse, trivial, rfl⟩) .nil
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [xs, downs, ev, he, CallsEv.down, HostEv.down])
  have hrm_mp : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hm =>
    { hm with
      in_names := by rw [hnames]; exact hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc]; exact a4, a5,
          by rw [hthl, subLog_snoc_non_conn _ _ he hnc]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc]; exact b5, b6, b7⟩ }
  have hrm_mpr : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hm =>
    { hm with
      in_names := by rw [← hnames]; exact hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc] at a4; exact a4, a5,
          by rw [hthl, subLog_snoc_non_conn _ _ he hnc] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc] at b5; exact b5, b6, b7⟩ }
  have hact_mp : ∀ i r0 c0, ActiveRowInc mem laws s1 cs (l ++ [ev]) i r0 c0 →
      ActiveRowInc mem laws s cs l i r0 c0 := fun i r0 c0 ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s1 (l ++ [ev]) n c0 := fun n c0 ⟨i, r0, h1, h2, h3, h4⟩ =>
    ⟨i, r0, h1, h2, h3, hrm_mp _ _ _ h4⟩
  have hrows' : RowsInv mem laws config key s1 cs (l ++ [ev]) :=
        { count_ok := hrows.count_ok
          gen_mono := fun i r0 g hs hmem => hrows.gen_mono i r0 g hs (by rwa [hnames] at hmem)
          cold_mask_sound := hrows.cold_mask_sound
          live_no_reset := hrows.live_no_reset
          live_no_close_report := hrows.live_no_close_report
          est_fin_none := hrows.est_fin_none
          est_recv_fin := hrows.est_recv_fin
          rx_shift_eq := hrows.rx_shift_eq
          retrans_limits_wf := hrows.retrans_limits_wf
          syn_una_iss_sync := hrows.syn_una_iss_sync
          ts_offset_sync := hrows.ts_offset_sync
          receive_shift_sync := hrows.receive_shift_sync
          pre_sync_clean := hrows.pre_sync_clean
          send_max_le_buf := hrows.send_max_le_buf
          reopen_no_syn_data := fun n hn => hrows.reopen_no_syn_data n (by rwa [hnames] at hn)
          all_syns_ws := fun n hn => hrows.all_syns_ws n (by rwa [hnames] at hn)
          listen_start_clean := fun n hn => hrows.listen_start_clean n (by rwa [hnames] at hn)
          slot_wf := fun i r0 hs => by
            have hwf := hrows.slot_wf i r0 hs
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
            · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
              exact ⟨hw, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
            · intro hft
              rcases hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                 a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n (by rwa [hnames] at hn) c0 hc0
              (fun ho => hna (hown_mpr n c0 ho))
            have hn_old : n ∈ names (toHostLog l) := by rwa [hnames] at hn
            exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest hreads'
              (hrows.reopen_no_syn_data n hn_old) (hrows.listen_start_clean n hn_old)
              (hrows.all_syns_ws n hn_old c0 hc0)
              (host_time_le_latest_snoc hhost_le rfl hlat_eq) hrec' hn hc0 hend⟩
          unique_tcb := hrows.unique_tcb
          unique_listen := hrows.unique_listen
          reopen_saved_sync := fun i r0 c0 ha => hrows.reopen_saved_sync i r0 c0 (hact_mp i r0 c0 ha) }
  have hRel' : TcpTopRel mem laws config key s1 (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.nonConn (by intro _ _ equal; simp [he] at equal))
        no_rtt_cleared := by
          rw [hthl]
          exact hRel.no_rtt_cleared.append (NoRttClearLog.nonConn (by intro _ _ equal; simp [he] at equal))
        open_first := by
          rw [hthl]
          exact hRel.open_first.append (NoActiveOpen.nonConn (by intro _ _ equal; simp [he] at equal))
        clock_inv :=
          { key_eq := hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := hclk_eq
            host_time_le := fun e he' ta hta => by
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · simp only [he, HostEv.time, Option.some.injEq] at hta; subst hta
                change t ≤ eff.val; rw [hclk_eq, hlat_eq]
            owed_cap_pos := hRel.clock_inv.owed_cap_pos
            owed_cap_ok := hRel.clock_inv.owed_cap_ok
            owed_len_le := hRel.clock_inv.owed_len_le
            owed_start_lt := hRel.clock_inv.owed_start_lt
            turn_bound := hRel.clock_inv.turn_bound
            deferred_clock := fun hne => Nat.le_trans (hRel.clock_inv.deferred_clock hne) hclk_le
            row_now_le := fun i r0 hs => Nat.le_trans (hRel.clock_inv.row_now_le i r0 hs) hclk_le
            row_ecn_hold_clock := fun i r0 hs =>
              (hRel.clock_inv.row_ecn_hold_clock i r0 hs).clock_mono hclk_le
            row_fresh_isn := fun i r0 hs =>
              (hRel.clock_inv.row_fresh_isn i r0 hs).clock_mono hclk_le }
        host_queue :=
          { owed_match := by rw [howed_eq]; exact hRel.host_queue.owed_match
            deferred_rows_sync := hRel.host_queue.deferred_rows_sync
            deferred_row_logged := fun i r0 hs hne hcd =>
              List.mem_append_left _ (hRel.host_queue.deferred_row_logged i r0 hs hne hcd)
            deferred_tw_live := fun i r0 hs hne hcd =>
              (hRel.host_queue.deferred_tw_live i r0 hs hne hcd)
            deferred_owed_imp := hRel.host_queue.deferred_owed_imp
            deferred_mask_bits := hRel.host_queue.deferred_mask_bits
            deferred_at_far := hRel.host_queue.deferred_at_far
            reports_owed_sound := hRel.host_queue.reports_owed_sound
            advice_owed_sound := hRel.host_queue.advice_owed_sound
            pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
        witness := ⟨cs, hreads', hrows', ?_, ?_⟩ }
    · exact
        { rto_floor := fun i r0 c0 ha => hnb.rto_floor i r0 c0 (hact_mp i r0 c0 ha)
          persist_floor := fun i r0 c0 ha => hnb.persist_floor i r0 c0 (hact_mp i r0 c0 ha)
          persist_at_una := fun i r0 c0 ha =>
            (hnb.persist_at_una i r0 c0 (hact_mp i r0 c0 ha)).clock_mono hclk_le
          time_wait_exact := fun i r0 c0 ha => hnb.time_wait_exact i r0 c0 (hact_mp i r0 c0 ha)
          time_wait_only := hnb.time_wait_only
          user_timeout_valid := hnb.user_timeout_valid
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          idle_deadlines_exact := hnb.idle_deadlines_exact
          rtt_min_floor := hnb.rtt_min_floor
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        { owed_conn_replies := fun i r0 c0 ha => hdue.owed_conn_replies i r0 c0 (hact_mp i r0 c0 ha)
          active_open_syn_due := fun i r0 c0 ha hss hnx =>
            (hdue.active_open_syn_due i r0 c0 (hact_mp i r0 c0 ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s1]; omega)⟩)
          fin_queued_ready := fun i r0 c0 ha => hdue.fin_queued_ready i r0 c0 (hact_mp i r0 c0 ha)
          ack_deadline_armed := fun i r0 c0 idx rx ha hidx hna hno => by
            obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed i r0 c0 idx rx (hact_mp i r0 c0 ha) hidx hna hno
            refine ⟨a1, a2, a3, ?_⟩
            rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b, by dsimp only [s1]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
            · exact Or.inr (Or.inr d3)
          unacked_rto_armed := fun i r0 c0 t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i r0 c0 t0 (hact_mp i r0 c0 ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by dsimp only [s1]; exact d3.clock_mono (by omega)))
          unacked_retransmit_armed := fun i r0 c0 ha hlt => by
            rcases hdue.unacked_retransmit_armed i r0 c0 (hact_mp i r0 c0 ha) hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl (by dsimp only [s1]; exact d2.clock_mono (by omega)))
            · exact Or.inr (Or.inr d3)
          zwp_armed := fun i r0 c0 b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i r0 c0 b (hact_mp i r0 c0 ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with d1 | d2 | hrt_zwp | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (by dsimp only [s1]; exact d3.clock_mono (by omega))))
            · rcases h2 hlt with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s1]; exact d3.clock_mono (by omega)))
          fin_queued_progress := fun i r0 c0 ha hq => by
            rcases hdue.fin_queued_progress i r0 c0 (hact_mp i r0 c0 ha) hq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by dsimp only [s1]; omega)))
          unsent_progress := fun i r0 c0 ha hft hns hpos hum => by
            rcases hdue.unsent_progress i r0 c0 (hact_mp i r0 c0 ha) hft hns hpos hum with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i r0 c0 ha => hdue.pending_report_pullable i r0 c0 (hact_mp i r0 c0 ha) }
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev, he, CallsEv.time, HostEv.time,
      Option.some.injEq] at ht'
    exact ht'.symm
  have hOT : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hreads hrows hRel'.clock_inv hRel'.host_queue hreads' hrows'
      (fun _ member => List.mem_append_left _ member) ht_ge (Nat.le_of_eq hlat_eq)
    · intro j rj c0 active
      exact Or.inl ⟨rfl, (hact_mp j rj c0 active).2.2.2.in_names⟩
    · intro n hn c0 hc0 hna
      exact Or.inl ⟨by rwa [hnames] at hn, hc0, fun ho => hna (hown_mpr n c0 ho)⟩
    · exact hRel'.kept.allowed.2.2.2.2.1
  exact ⟨(.Refused .PortInUse, out), s1, [ev], hcall, hRel', hAt, hOT⟩

end TcpLayerTopHandshakeOpen
