import TcpLayer.Lemmas.Flight.Core
import TcpLayer.Effect.Flight.Oversized
import TcpLayer.Effect.Flight.RetryAt
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Output.NextPathRetryHole
import TcpLayer.Effect.Output.PlanPathRetry
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Seq.Max64
import Library

/-! # Totality and postconditions for flight query and path-retry planning

Proves totality and exact bounds for:
- `flight.Flight.oversized`
- `output.next_path_retry_hole`
- `output.Conn.plan_path_retry` (plus pure properties without `FlightWf`)

All proofs read translated functions exclusively through `TcpLayer.Effect.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

theorem flight_oversized_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (from_ una_ mss : U64) :
    ∃ out : Option assemble.Run,
      flight.Flight.oversized eR eM f from_ una_ mss = ok out ∧
      ∀ pkt, out = some pkt →
        una_.val ≤ pkt.start.val ∧ from_.val ≤ pkt.start.val ∧
        pkt.start.val < pkt.end.val ∧ pkt.end.val ≤ f.retry_end.val ∧
        pkt.end.val ≤ maxBound ∧ pkt.end.val ≤ textBound := by
  have h1u : (1#usize).val = 1 := rfl
  have hlim64 : seq.LIMIT.val + 1073741826 ≤ UScalar.max .U64 := by
    rw [seq.LIMIT_val, u64_max_eq]; omega
  set cursor := greater from_ una_
  have hcur_ok : seq.max64 from_ una_ = ok cursor := max64_eq from_ una_
  have hcurv : cursor.val = max from_.val una_.val := greater_val from_ una_
  obtain ⟨off0, hoff0, hoff0_le, _, hoff0_gt⟩ := flight_first_after_total hwf hlim cursor
  suffices hloop : ∀ (d : Nat) (offset : Usize), f.len.val - offset.val ≤ d →
      offset.val ≤ f.len.val →
      (∀ i, offset.val ≤ i → i < f.len.val → cursor.val < (flightGroupAt lw f i).2.1) →
      ∃ out : Option assemble.Run,
        Loop.LoopWhile (OversizedStep eR eM f una_ mss cursor)
          (OversizedDone eR eM f una_ mss cursor) offset out ∧
        ∀ pkt, out = some pkt →
          una_.val ≤ pkt.start.val ∧ from_.val ≤ pkt.start.val ∧
          pkt.start.val < pkt.end.val ∧ pkt.end.val ≤ f.retry_end.val ∧
          pkt.end.val ≤ maxBound ∧ pkt.end.val ≤ textBound by
    obtain ⟨out, hrun, hpost⟩ := hloop f.len.val off0 (by omega) hoff0_le hoff0_gt
    exact ⟨out, (flight_oversized_effect eR eM f from_ una_ mss out).mpr (.mk hcur_ok hoff0 hrun),
      hpost⟩
  intro d
  induction d with
  | zero =>
    intro offset hd hle _
    have hge : ¬ offset < f.len := by change ¬ offset.val < f.len.val; omega
    exact ⟨none, .done (.past_end hge), fun _ h => by cases h⟩
  | succ d ih =>
    intro offset hd hle hgt_all
    by_cases hlt : offset < f.len
    · have hltv : offset.val < f.len.val := hlt
      obtain ⟨g, hgrp, hgv⟩ := flight_group_total hwf hlim offset hltv
      have hgw := hwf.groups_wf offset.val hltv
      rw [← hgv] at hgw
      dsimp only [PacketGroupWf] at hgw
      obtain ⟨hplen_pos, hplen_le, hstart_lt, hdiv_len, hend_le, htext_le⟩ := hgw
      have hcur_lt_end : cursor.val < g.end.val := by
        have h := hgt_all offset.val (le_refl _) hltv
        rw [← hgv] at h; exact h
      obtain ⟨pkt, hpkt, hpkt_ge, hpkt_lt, hpkt_end, _, _, _, _⟩ :=
        packet_run_packet_total g cursor hplen_pos hplen_le hstart_lt hdiv_len (by omega) hcur_lt_end
      set en := lesser pkt.end f.retry_end
      have hen_ok : seq.min64 pkt.end f.retry_end = ok en := min64_eq pkt.end f.retry_end
      have henv : en.val = min pkt.end.val f.retry_end.val := lesser_val pkt.end f.retry_end
      set st := greater pkt.start una_
      have hst_ok : seq.max64 pkt.start una_ = ok st := max64_eq pkt.start una_
      have hstv : st.val = max pkt.start.val una_.val := greater_val pkt.start una_
      by_cases hle_c : en ≤ cursor
      · exact ⟨none, .done (.past_retry hlt hgrp hpkt hen_ok hst_ok (Or.inl hle_c)),
          fun _ h => by cases h⟩
      · by_cases hle_s : en ≤ st
        · exact ⟨none, .done (.past_retry hlt hgrp hpkt hen_ok hst_ok (Or.inr hle_s)),
            fun _ h => by cases h⟩
        · have hgt_cv : cursor.val < en.val := by change ¬ en.val ≤ cursor.val at hle_c; omega
          have hgt_sv : st.val < en.val := by change ¬ en.val ≤ st.val at hle_s; omega
          obtain ⟨len, hsub, _⟩ := Library.sub_ok en st (by omega)
          by_cases hover : len > mss
          · set os := greater st cursor
            have hos_ok : seq.max64 st cursor = ok os := max64_eq st cursor
            have hosv : os.val = max st.val cursor.val := greater_val st cursor
            refine ⟨some { start := os, «end» := en },
              .done (.hit_first_oversized hlt hgrp hpkt hen_ok hst_ok hle_c hle_s hsub hover hos_ok),
              fun p hp => ?_⟩
            cases hp; dsimp only; omega
          · by_cases hpend : pkt.end = f.pending_packet_end
            · set os := greater st cursor
              have hos_ok : seq.max64 st cursor = ok os := max64_eq st cursor
              have hosv : os.val = max st.val cursor.val := greater_val st cursor
              refine ⟨some { start := os, «end» := en },
                .done (.hit_first_pending hlt hgrp hpkt hen_ok hst_ok hle_c hle_s hsub hover
                  hpend hos_ok),
                fun p hp => ?_⟩
              cases hp; dsimp only; omega
            · have hflen := usize_le_max f.len
              obtain ⟨off1, hoff1, hoff1v⟩ := Library.usize_add_ok offset 1#usize (by omega)
              by_cases hnext : pkt.end < g.end
              · obtain ⟨nhi, hnhi, _⟩ := Library.add_ok pkt.end g.packet_len (by omega)
                set ncap := lesser nhi g.end
                have hncap_ok : seq.min64 nhi g.end = ok ncap := min64_eq nhi g.end
                have hncapv : ncap.val = min nhi.val g.end.val := lesser_val nhi g.end
                set ne := lesser ncap f.retry_end
                have hne_ok : seq.min64 ncap f.retry_end = ok ne := min64_eq ncap f.retry_end
                have hnev : ne.val = min ncap.val f.retry_end.val := lesser_val ncap f.retry_end
                by_cases hnover : core.num.U64.saturating_sub ne pkt.end > mss
                · have hsat : (core.num.U64.saturating_sub ne pkt.end).val = ne.val - pkt.end.val :=
                    Library.u64_saturating_sub_val ne pkt.end
                  have hgt_ne : mss.val < ne.val - pkt.end.val := by
                    change mss.val < (core.num.U64.saturating_sub ne pkt.end).val at hnover; omega
                  refine ⟨some { start := pkt.end, «end» := ne },
                    .done (.hit_next_oversized hlt hgrp hpkt hen_ok hst_ok hle_c hle_s hsub hover
                      hpend hnext hnhi hncap_ok hne_ok hnover),
                    fun p hp => ?_⟩
                  cases hp; dsimp only; omega
                · by_cases hnpend : ne > pkt.end ∧ ne = f.pending_packet_end
                  · have hgt_ne : pkt.end.val < ne.val := hnpend.1
                    refine ⟨some { start := pkt.end, «end» := ne },
                      .done (.hit_next_pending hlt hgrp hpkt hen_ok hst_ok hle_c hle_s hsub hover
                        hpend hnext hnhi hncap_ok hne_ok hnover hnpend.1 hnpend.2),
                      fun p hp => ?_⟩
                    cases hp; dsimp only; omega
                  · obtain ⟨out, hrest, hpost⟩ := ih off1 (by omega) (by omega)
                      (fun i hi hlti => hgt_all i (by omega) hlti)
                    exact ⟨out, .step (.skip_next hlt hgrp hpkt hen_ok hst_ok hle_c hle_s hsub
                      hover hpend hnext hnhi hncap_ok hne_ok hnover hnpend hoff1) hrest, hpost⟩
              · obtain ⟨out, hrest, hpost⟩ := ih off1 (by omega) (by omega)
                  (fun i hi hlti => hgt_all i (by omega) hlti)
                exact ⟨out, .step (.skip_last hlt hgrp hpkt hen_ok hst_ok hle_c hle_s hsub
                  hover hpend hnext hoff1) hrest, hpost⟩
    · exact ⟨none, .done (.past_end hlt), fun _ h => by cases h⟩

private theorem first_hole_loop_total_bounds (rows : Slice assemble.Run) (len : Usize)
    (hlen : len.val ≤ rows.length) (max : U64) :
    ∀ (d : Nat) (cur : U64) (i : Usize), len.val - i.val ≤ d → i.val ≤ len.val →
      cur.val < max.val →
      ∃ hs he : U64, FirstHoleLoopRun rows len max (cur, i) (hs, he) ∧
        (hs.val < he.val → cur.val ≤ hs.val ∧ he.val ≤ max.val) := by
  have h1u : (1#usize).val = 1 := rfl
  intro d
  induction d with
  | zero =>
    intro cur i hd hi _
    have hge : ¬ i < len := by change ¬ i.val < len.val; omega
    exact ⟨cur, max, .done (.past hge), fun _ => ⟨le_refl _, le_refl _⟩⟩
  | succ d ih =>
    intro cur i hd hi hcur_lt
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      have hlen_u := usize_le_max len
      have hi_len : i.val < rows.val.length := by simpa [Slice.length] using hltv.trans_le hlen
      obtain ⟨run, hread, _⟩ := Library.ok_of_spec (Slice.index_usize_spec rows i hi_len)
      obtain ⟨i1, hi1, hi1v⟩ := Library.usize_add_ok i 1#usize (by omega)
      by_cases hbeh : run.end ≤ cur
      · obtain ⟨hs, he, hrest, hpost⟩ := ih cur i1 (by omega) (by omega) hcur_lt
        exact ⟨hs, he, .step (.skip hlt hread hbeh hi1) hrest, hpost⟩
      · by_cases hgap : run.start > cur
        · set m := lesser run.start max
          have hm_ok : seq.min64 run.start max = ok m := min64_eq run.start max
          have hmv : m.val = min run.start.val max.val := lesser_val run.start max
          exact ⟨cur, m, .done (.gap hlt hread hbeh hgap hm_ok), fun _ => ⟨le_refl _, by omega⟩⟩
        · by_cases hmax : run.end ≥ max
          · exact ⟨max, max, .done (.covered hlt hread hbeh hgap hmax), fun h => by omega⟩
          · have hrun_gt : cur.val < run.end.val := by change ¬ run.end.val ≤ cur.val at hbeh; omega
            have hrun_lt : run.end.val < max.val := by change ¬ max.val ≤ run.end.val at hmax; omega
            obtain ⟨hs, he, hrest, hpost⟩ := ih run.end i1 (by omega) (by omega) hrun_lt
            exact ⟨hs, he, .step (.advance hlt hread hbeh hgap hmax hi1) hrest,
              fun hlt2 => by have := hpost hlt2; omega⟩
    · exact ⟨cur, max, .done (.past hlt), fun _ => ⟨le_refl _, le_refl _⟩⟩

private theorem runs_first_hole_total_bounds {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (hlen : r.len.val ≤ (lw.view r.rows).length) (frm mx : U64) :
    ∃ hs he : U64, assemble.Runs.first_hole eR eM r frm mx = ok (hs, he) ∧
      (hs.val < he.val → frm.val ≤ hs.val ∧ he.val ≤ mx.val) := by
  by_cases hge : frm ≥ mx
  · exact ⟨frm, frm,
      (runs_first_hole_effect eR eM r frm mx (frm, frm)).mpr
        (.mk (lw.as_ref r.rows) ((first_hole_effect (lw.view r.rows) r.len frm mx (frm, frm)).mpr
          (.empty hge))),
      fun h => by omega⟩
  · have hlt : frm.val < mx.val := by change ¬ mx.val ≤ frm.val at hge; omega
    obtain ⟨hs, he, hloop, hpost⟩ :=
      first_hole_loop_total_bounds (lw.view r.rows) r.len hlen mx r.len.val frm 0#usize
        (by simp) (by simp) hlt
    exact ⟨hs, he,
      (runs_first_hole_effect eR eM r frm mx (hs, he)).mpr
        (.mk (lw.as_ref r.rows) ((first_hole_effect (lw.view r.rows) r.len frm mx (hs, he)).mpr
          (.scan hge hloop))),
      hpost⟩

theorem next_path_retry_hole_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E} {sacked : assemble.Runs E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (hsack : sacked.len.val ≤ (lw.view sacked.rows).length)
    (una_ edge mss : U64) :
    ∃ out : Option (U64 × U64),
      output.next_path_retry_hole eR eM f sacked una_ edge mss = ok out ∧
      ∀ st en, out = some (st, en) →
        una_.val ≤ st.val ∧ st.val < en.val ∧ en.val ≤ f.retry_end.val ∧
        en.val ≤ edge.val ∧ en.val ≤ maxBound ∧ en.val ≤ textBound := by
  suffices hloop : ∀ (d : Nat) (cursor : U64), f.retry_end.val - cursor.val ≤ d →
      ∃ out : Option (U64 × U64),
        Loop.LoopWhile (PathRetryHoleStep eR eM f sacked una_ edge mss) PathRetryHoleDone
          (cursor, true, none) out ∧
        ∀ st en, out = some (st, en) →
          una_.val ≤ st.val ∧ st.val < en.val ∧ en.val ≤ f.retry_end.val ∧
          en.val ≤ edge.val ∧ en.val ≤ maxBound ∧ en.val ≤ textBound by
    obtain ⟨out, hrun, hpost⟩ := hloop f.retry_end.val f.retry_at (by omega)
    exact ⟨out,
      (next_path_retry_hole_effect eR eM f sacked una_ edge mss out).mpr
        (.mk (flight_retry_at_eq f) hrun),
      hpost⟩
  intro d
  induction d with
  | zero =>
    intro cursor hd
    obtain ⟨o, hover, ho_post⟩ := flight_oversized_total hwf hlim cursor una_ mss
    cases o with
    | none =>
      exact ⟨none, .step (.no_packet hover) (.done .mk), fun _ _ h => by cases h⟩
    | some pkt =>
      have hp := ho_post pkt rfl
      omega
  | succ d ih =>
    intro cursor hd
    obtain ⟨o, hover, ho_post⟩ := flight_oversized_total hwf hlim cursor una_ mss
    cases o with
    | none =>
      exact ⟨none, .step (.no_packet hover) (.done .mk), fun _ _ h => by cases h⟩
    | some pkt =>
      obtain ⟨huna_p, hcur_p, hlt_p, hret_p, hmax_p, htext_p⟩ := ho_post pkt rfl
      set lim := lesser pkt.end edge
      have hlim_ok : seq.min64 pkt.end edge = ok lim := min64_eq pkt.end edge
      have hlimv : lim.val = min pkt.end.val edge.val := lesser_val pkt.end edge
      obtain ⟨hs, he, hhole, hhole_post⟩ :=
        runs_first_hole_total_bounds lw sacked hsack pkt.start lim
      by_cases hlt : hs < he
      · have hltv : hs.val < he.val := hlt
        obtain ⟨hge_hs, hle_he⟩ := hhole_post hltv
        refine ⟨some (hs, he), .step (.hit hover hlim_ok hhole hlt) (.done .mk), fun st en h => ?_⟩
        cases h; omega
      · by_cases hscan : pkt.end < edge
        · have hdec : decide (pkt.end < edge) = true := decide_eq_true hscan
          obtain ⟨out, hrest, hpost⟩ := ih pkt.end (by omega)
          rw [← hdec] at hrest
          exact ⟨out, .step (.skip hover hlim_ok hhole hlt) hrest, hpost⟩
        · have hdec : decide (pkt.end < edge) = false := decide_eq_false hscan
          have hdone : Loop.LoopWhile (PathRetryHoleStep eR eM f sacked una_ edge mss)
              PathRetryHoleDone (pkt.end, decide (pkt.end < edge), none) none := by
            rw [hdec]; exact .done .mk
          exact ⟨none, .step (.skip hover hlim_ok hhole hlt) hdone, fun _ _ h => by cases h⟩

private theorem data_mss_total_local {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ m : U64, output.Conn.data_mss bR bM eR eM row = ok m ∧
      m.val ≤ row.incarnation.agreed.send_mss.val := by
  by_cases hc : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · exact ⟨row.incarnation.agreed.send_mss, data_mss_hot bR bM eR eM row hc, le_refl _⟩
  · rw [data_mss_cold_eq bR bM eR eM row hc]
    by_cases hz : sackBlocksCapNat row true = 0
    · exact ⟨row.incarnation.agreed.send_mss,
        data_mss_cold_of_run bR bM eR eM (.no_blocks hz), le_refl _⟩
    · have hk4 := sackBlocksCapNat_le4 row true
      let k := sackBlocksCapNat row true
      have hlt_u64 : (match row.incarnation.agreed.stamps with | .On => 8 * k | .Off => 4 + 8 * k) <
          2 ^ UScalarTy.U64.numBits := by
        cases row.incarnation.agreed.stamps <;> (simp only [UScalarTy.numBits]; omega)
      let extra : U64 := UScalar.ofNatCore
        (match row.incarnation.agreed.stamps with | .On => 8 * k | .Off => 4 + 8 * k) hlt_u64
      have hex : extra.val = match row.incarnation.agreed.stamps with
          | .On => 8 * k
          | .Off => 4 + 8 * k := UScalar.ofNatCore_val_eq _
      obtain ⟨m, hm, hmv⟩ := sub0_exists row.incarnation.agreed.send_mss extra
      exact ⟨m, data_mss_cold_of_run bR bM eR eM (.with_blocks hz hex hm), by omega⟩

private theorem plan_again_total_local {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (start text : U64)
    (hsum : start.val + text.val ≤ UScalar.max .U64) :
    ∃ p : output.Plan, output.Conn.plan_again bR bM eR eM row start text = ok p ∧
      p.seq = start ∧ p.text = text := by
  cases hsf : row.incarnation.send.fin with
  | None =>
    exact ⟨_, (plan_again_effect bR bM eR eM row start text _).mpr
      (.not_sent (fun _ hf => by rw [hsf] at hf; cases hf)), rfl, rfl⟩
  | Queued =>
    exact ⟨_, (plan_again_effect bR bM eR eM row start text _).mpr
      (.not_sent (fun _ hf => by rw [hsf] at hf; cases hf)), rfl, rfl⟩
  | Sent finAt =>
    obtain ⟨s, hs, _⟩ := Library.add_ok start text hsum
    exact ⟨_, (plan_again_effect bR bM eR eM row start text _).mpr (.sent hsf hs), rfl, rfl⟩

/-- Pure bounds on the packet returned by `Flight::oversized` (no `FlightWf` required). -/
theorem flight_oversized_some_bounds {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f : flight.Flight E} {cursor una mss : U64} {pkt : assemble.Run}
    (h : flight.Flight.oversized eR eM f cursor una mss = ok (some pkt)) :
    cursor.val ≤ pkt.start.val ∧ una.val ≤ pkt.start.val ∧
      pkt.start.val < pkt.end.val ∧ pkt.end.val ≤ f.retry_end.val := by
  match (flight_oversized_effect eR eM f cursor una mss (some pkt)).mp h with
  | .mk (cursor := cur) (cursor_ok := hcur) (loop_run := hloop) .. =>
    have hcurv : cur.val = max cursor.val una.val := by
      rw [max64_eq, Result.ok.injEq] at hcur; rw [← hcur]; exact greater_val cursor una
    have hinv : ∀ {o : Usize} {r : Option assemble.Run},
        Loop.LoopWhile (OversizedStep eR eM f una mss cur) (OversizedDone eR eM f una mss cur) o r →
        r = some pkt →
        cur.val ≤ pkt.start.val ∧ pkt.start.val < pkt.end.val ∧ pkt.end.val ≤ f.retry_end.val := by
      intro o r hr
      induction hr with
      | step _ _ ih => exact ih
      | done stop =>
        intro hres
        match stop with
        | .hit_first_oversized (packet := pkt0) («end» := en) (start := st)
            (end_ok := hend) (start_ok := hst) (gt_cursor := hgc) (gt_start := hgs)
            (out_start_ok := hout) .. =>
          cases hres; dsimp only
          rw [min64_eq, Result.ok.injEq] at hend
          rw [max64_eq, Result.ok.injEq] at hst hout
          have he := lesser_val pkt0.end f.retry_end
          have h1 := greater_val pkt0.start una
          have h2 := greater_val st cur
          change ¬ (en.val ≤ cur.val) at hgc
          change ¬ (en.val ≤ st.val) at hgs
          rw [hend] at he; rw [hst] at h1; rw [hout] at h2; omega
        | .hit_first_pending (packet := pkt0) («end» := en) (start := st)
            (end_ok := hend) (start_ok := hst) (gt_cursor := hgc) (gt_start := hgs)
            (out_start_ok := hout) .. =>
          cases hres; dsimp only
          rw [min64_eq, Result.ok.injEq] at hend
          rw [max64_eq, Result.ok.injEq] at hst hout
          have he := lesser_val pkt0.end f.retry_end
          have h1 := greater_val pkt0.start una
          have h2 := greater_val st cur
          change ¬ (en.val ≤ cur.val) at hgc
          change ¬ (en.val ≤ st.val) at hgs
          rw [hend] at he; rw [hst] at h1; rw [hout] at h2; omega
        | .hit_next_oversized (packet := pkt0) («end» := en) (next_cap := ncap) (next_end := ne)
            (end_ok := hend) (gt_cursor := hgc) (next_end_ok := hne) (next_over := hno) .. =>
          cases hres; dsimp only
          rw [min64_eq, Result.ok.injEq] at hend hne
          have he := lesser_val pkt0.end f.retry_end
          have hne_v := lesser_val ncap f.retry_end
          have hsub := Library.u64_saturating_sub_val ne pkt0.end
          change ¬ (en.val ≤ cur.val) at hgc
          change mss.val < (core.num.U64.saturating_sub ne pkt0.end).val at hno
          rw [hend] at he; rw [hne] at hne_v; omega
        | .hit_next_pending (packet := pkt0) («end» := en) (next_cap := ncap) (next_end := ne)
            (end_ok := hend) (gt_cursor := hgc) (next_end_ok := hne) (next_gt := hngt) .. =>
          cases hres; dsimp only
          rw [min64_eq, Result.ok.injEq] at hend hne
          have he := lesser_val pkt0.end f.retry_end
          have hne_v := lesser_val ncap f.retry_end
          change ¬ (en.val ≤ cur.val) at hgc
          change pkt0.end.val < ne.val at hngt
          rw [hend] at he; rw [hne] at hne_v; omega
        | .past_end .. | .past_retry .. => cases hres
    obtain ⟨h1, h2, h3⟩ := hinv hloop rfl
    exact ⟨by omega, by omega, h2, h3⟩

/-- Pure lower bound on the packet returned by `Flight::oversized` (no `FlightWf` required). -/
theorem flight_oversized_some_una_le {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f : flight.Flight E} {cursor una mss : U64} {pkt : assemble.Run}
    (h : flight.Flight.oversized eR eM f cursor una mss = ok (some pkt)) :
    una.val ≤ pkt.start.val :=
  (flight_oversized_some_bounds h).2.1

/-- Pure bounds on any non-empty hole returned by `assemble::Runs::first_hole` (no `Lawful` required). -/
theorem runs_first_hole_pure_bounds {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {sacked : assemble.Runs E} {from_ hi st en : U64}
    (h : assemble.Runs.first_hole eR eM sacked from_ hi = ok (st, en))
    (hlt : st.val < en.val) :
    from_.val ≤ st.val ∧ en.val ≤ hi.val := by
  cases (runs_first_hole_effect eR eM sacked from_ hi (st, en)).mp h with
  | @mk sr _ _ hfh =>
    cases (first_hole_effect sr sacked.len from_ hi (st, en)).mp hfh with
    | empty _ => omega
    | scan _ hloop =>
      have hinv : ∀ {p : U64 × Usize} {out : U64 × U64},
          FirstHoleLoopRun sr sacked.len hi p out →
          from_.val ≤ p.1.val → out.1.val < out.2.val →
          from_.val ≤ out.1.val ∧ out.2.val ≤ hi.val := by
        intro p out hrun
        induction hrun with
        | done stop =>
          intro hge hlt'
          cases stop with
          | past _ => exact ⟨hge, le_refl _⟩
          | @gap cur hi_ i run _ _ _ _ hcl =>
            rw [min64_eq, Result.ok.injEq] at hcl
            have hm := lesser_val run.start hi
            have hhi : hi_.val = min run.start.val hi.val := by rw [← hcl]; exact hm
            dsimp only at hge hlt' ⊢
            exact ⟨hge, by omega⟩
          | covered _ _ _ _ _ => dsimp only at hlt'; omega
        | step stp _ ih =>
          intro hge hlt'
          cases stp with
          | skip _ _ _ _ => exact ih hge hlt'
          | @advance cur i i1 run _ _ hre _ _ _ =>
            change ¬ (run.end.val ≤ cur.val) at hre
            dsimp only at hge
            exact ih (by show from_.val ≤ run.end.val; omega) hlt'
      exact hinv hloop (le_refl _) hlt

/-- The successful hole or plan lies within a specific native oversized query result. -/
def PathRetryPacketOrigin {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (stored : flight.Flight E) (una mss : U64) (start finish : Nat) : Prop :=
  ∃ (cursor : U64) (packet : assemble.Run), flight.Flight.oversized eR eM stored cursor una mss = ok (some packet) ∧
    packet.start.val ≤ start ∧ finish ≤ packet.end.val

/-- Pure bounds on `output::next_path_retry_hole` returning `some (st, en)` (no `FlightWf` or `Lawful` required). -/
theorem next_path_retry_hole_some_source {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f : flight.Flight E} {sacked : assemble.Runs E} {una edge mss st en : U64}
    (h : output.next_path_retry_hole eR eM f sacked una edge mss = ok (some (st, en))) :
    f.retry_at.val ≤ st.val ∧ una.val ≤ st.val ∧ st.val < en.val ∧
      en.val ≤ edge.val ∧ en.val ≤ f.retry_end.val ∧
      PathRetryPacketOrigin eR eM f una mss st.val en.val := by
  cases (next_path_retry_hole_effect eR eM f sacked una edge mss (some (st, en))).mp h with
  | mk hret hloop =>
    rw [flight_retry_at_eq, Result.ok.injEq] at hret
    have hinv : ∀ {s : PathRetryHoleState} {out : Option (U64 × U64)},
        Loop.LoopWhile (PathRetryHoleStep eR eM f sacked una edge mss) PathRetryHoleDone s out →
        f.retry_at.val ≤ s.1.val →
        (∀ a b, s.2.2 = some (a, b) →
          f.retry_at.val ≤ a.val ∧ una.val ≤ a.val ∧ a.val < b.val ∧
            b.val ≤ edge.val ∧ b.val ≤ f.retry_end.val ∧
            PathRetryPacketOrigin eR eM f una mss a.val b.val) →
        ∀ a b, out = some (a, b) →
          f.retry_at.val ≤ a.val ∧ una.val ≤ a.val ∧ a.val < b.val ∧
            b.val ≤ edge.val ∧ b.val ≤ f.retry_end.val ∧
            PathRetryPacketOrigin eR eM f una mss a.val b.val := by
      intro s out hrun
      induction hrun with
      | done stop =>
        intro _ hcur a b hout
        cases stop; exact hcur a b hout
      | step stp _ ih =>
        intro hcur_ge hcur a b hout
        match stp with
        | .no_packet .. => exact ih hcur_ge hcur a b hout
        | .skip (oversized_some := hover) .. =>
          obtain ⟨h1, _, h3, _⟩ := flight_oversized_some_bounds hover
          dsimp only at hcur_ge
          exact ih (by dsimp only; omega) hcur a b hout
        | .hit (cursor := cursor) (packet := pkt) (lim := lim) (oversized_some := hover)
            (min_ok := hmin) (hole_ok := hhole) (non_empty := hlt) .. =>
          dsimp only at hcur_ge
          refine ih hcur_ge (fun x y hxy => ?_) a b hout
          cases hxy
          obtain ⟨hfrom, huna, _, hret_end⟩ := flight_oversized_some_bounds hover
          have hlim : lim.val ≤ edge.val ∧ lim.val ≤ pkt.end.val := by
            rw [min64_eq, Result.ok.injEq] at hmin
            have hv := lesser_val pkt.end edge; rw [← hmin]; omega
          obtain ⟨h1, h2⟩ := runs_first_hole_pure_bounds hhole hlt
          exact ⟨by omega, le_trans huna h1, hlt, le_trans h2 hlim.1, by omega,
            cursor, pkt, hover, h1, h2.trans hlim.2⟩
    exact hinv hloop (by rw [hret]) (fun _ _ h => by cases h) st en rfl

/-- Pure bounds on `output::next_path_retry_hole` returning `some (st, en)` (no `FlightWf` or `Lawful` required). -/
theorem next_path_retry_hole_some_bounds {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f : flight.Flight E} {sacked : assemble.Runs E} {una edge mss st en : U64}
    (h : output.next_path_retry_hole eR eM f sacked una edge mss = ok (some (st, en))) :
    una.val ≤ st.val ∧ st.val < en.val ∧ en.val ≤ edge.val :=
  let ⟨_, h2, h3, h4, _, _⟩ := next_path_retry_hole_some_source h
  ⟨h2, h3, h4⟩

theorem path_retry_data_seq (fin : Option U64) (p : output.Plan) :
    (pathRetryDataPlan fin p).seq = p.seq := by
  cases fin <;> rfl

theorem path_retry_data_text (fin : Option U64) (p : output.Plan) :
    (pathRetryDataPlan fin p).text = p.text := by
  cases fin <;> rfl

private theorem path_retry_fin_candidate_total {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (row : conn.Conn B E) (edge : U64)
    (sack : row.sacked.len.val ≤ (lw.view row.sacked.rows).length) :
    ∃ selected, pathRetryFinCandidate eR eM row edge = ok selected := by
  cases fin : row.incarnation.send.fin with
  | None | Queued => exact ⟨none, by simp only [pathRetryFinCandidate, fin]⟩
  | Sent position =>
    simp only [pathRetryFinCandidate, fin]
    split
    · split
      · split
        · split
          · rename_i within
            have beforeEdge : position.val < edge.val := within
            have bounded : edge.val ≤ UScalar.max .U64 := by scalar_tac
            have one : (1#u64 : U64).val = 1 := rfl
            obtain ⟨past, added, _⟩ := Library.add_ok position 1#u64 (by omega)
            obtain ⟨start, stop, hole, _⟩ := runs_first_hole_total_bounds lw row.sacked sack position past
            rw [added, bind_ok, hole, bind_ok, uncurry_apply_pair]
            exact ⟨if start < stop then some position else none, by split <;> rfl⟩
          · exact ⟨none, rfl⟩
        · exact ⟨none, rfl⟩
      · exact ⟨none, rfl⟩
    · exact ⟨none, rfl⟩

/-- What an eligible FIN candidate of a path retry reads of the row. -/
structure PathRetryFinCandidateReads {B E : Type} (row : conn.Conn B E)
    (edge position : U64) : Prop where
  sent : row.incarnation.send.fin = .Sent position
  pending : row.flight.retry_fin = true
  cursor : row.flight.retry_at ≤ position
  una : row.incarnation.send.una ≤ position
  within : position < edge

theorem path_retry_fin_candidate_some {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {edge position : U64}
    (run : pathRetryFinCandidate eR eM row edge = ok (some position)) :
    PathRetryFinCandidateReads row edge position := by
  cases fin : row.incarnation.send.fin with
  | None | Queued => simp [pathRetryFinCandidate, fin] at run
  | Sent old =>
    simp only [pathRetryFinCandidate, fin] at run
    split at run
    · rename_i pending
      split at run
      · rename_i cursor
        split at run
        · rename_i una
          split at run
          · rename_i within
            obtain ⟨past, _, h⟩ := Library.bind_ok_inv run
            obtain ⟨⟨start, stop⟩, _, h⟩ := Library.bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            split at h
            · have same := Option.some.inj (Library.ok_inj h)
              subst position
              exact ⟨fin, pending, cursor, una, within⟩
            · simp at h
          · simp at run
        · simp at run
      · simp at run
    · simp at run

theorem path_retry_fin_only_some {B E : Type} {row : conn.Conn B E}
    {fin : Option U64} {p : output.Plan} (run : pathRetryFinOnly row fin = some p) :
    ∃ position, fin = some position ∧
      p = { seq := position, text := 0#u64, flags := arrive.ACK ||| arrive.FIN } ∧
      (row.incarnation.send.una ≤ row.incarnation.congestion.recover →
        position = row.incarnation.send.una) := by
  cases fin with
  | none => cases run
  | some position =>
    simp only [pathRetryFinOnly] at run
    by_cases order : row.incarnation.send.una ≤ row.incarnation.congestion.recover
    · by_cases atUna : position = row.incarnation.send.una
      · simp [order, atUna] at run
        exact ⟨position, rfl, by simpa [atUna] using run.symm, fun _ => atUna⟩
      · simp [order, bne_iff_ne.mpr atUna] at run
    · simp [order] at run
      exact ⟨position, rfl, run.symm, fun observed => (order observed).elim⟩

/-- `Conn::plan_path_retry` returns `none` in `Recovery::Fast`. -/
theorem plan_path_retry_not_fast {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p)) :
    row.incarnation.congestion.recovery ≠ .Fast := by
  match (plan_path_retry_effect bR bM eR eM row (some p)).mp h with
  | .planned (not_fast := hnf) .. | .no_hole (not_fast := hnf) .. => exact hnf

private theorem plan_path_retry_edge_bounds {B E : Type} {row : conn.Conn B E} {edge edge1 : U64}
    (h : PlanPathRetryEdge row edge edge1) :
    edge1.val ≤ edge.val ∧
    (row.incarnation.congestion.recovery = .Timeout →
      edge1.val ≤ max row.incarnation.send.una.val row.incarnation.send_cold.timer_resent_end.val) := by
  match h with
  | .none_rec (rec_none := hrec) =>
    exact ⟨Nat.le_refl _, fun ht => by rw [hrec] at ht; cases ht⟩
  | .timeout_rec (cap := cap) (cap_ok := hcap) (clamp_ok := hclamp) .. =>
    rw [max64_eq, Result.ok.injEq] at hcap
    rw [min64_eq, Result.ok.injEq] at hclamp
    have hcv : cap.val = max row.incarnation.send.una.val row.incarnation.send_cold.timer_resent_end.val := by
      have := greater_val row.incarnation.send.una row.incarnation.send_cold.timer_resent_end
      rw [hcap] at this; exact this
    have hlv := lesser_val edge cap
    rw [hclamp] at hlv
    exact ⟨by omega, fun _ => by omega⟩

private theorem path_retry_window_bounds {B E : Type} {row : conn.Conn B E}
    {allowed edge edge1 : U64}
    (allowedOk : seq.min64 row.incarnation.send.window row.incarnation.congestion.cwnd = ok allowed)
    (edgeOk : seq.min64 (core.num.U64.saturating_add row.incarnation.send.una allowed)
      row.incarnation.send.max = ok edge)
    (clamped : PlanPathRetryEdge row edge edge1) :
    edge1.val ≤ row.incarnation.send.una.val + row.incarnation.send.window.val ∧
    edge1.val ≤ row.incarnation.send.una.val + row.incarnation.congestion.cwnd.val ∧
    edge1.val ≤ row.incarnation.send.max.val := by
  obtain ⟨edgeLe, _⟩ := plan_path_retry_edge_bounds clamped
  have allowedVal := min64_val allowedOk
  have edgeVal := min64_val edgeOk
  have saturates := Library.u64_saturating_add_val row.incarnation.send.una allowed
  omega

/-- Retry-cursor and send-buffer bounds on `Conn::plan_path_retry` returning `some p` (no `FlightWf` required). -/
theorem plan_path_retry_retry_source {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p))
    (payload : 0 < p.text.val) :
    row.flight.retry_end ≠ 0#u64 ∧
    row.flight.retry_at.val ≤ p.seq.val ∧
    row.incarnation.send.una.val ≤ p.seq.val ∧
    0 < p.text.val ∧
    p.seq.val + p.text.val ≤ row.flight.retry_end.val ∧
    (p.seq.val - row.incarnation.send.una.val) + p.text.val ≤ row.send_buffer.len.val ∧
    row.incarnation.send.window > 0#u64 ∧
    row.incarnation.congestion.recovery ≠ .Fast ∧
    (row.incarnation.congestion.recovery = .Timeout →
      p.seq.val + p.text.val ≤
        max row.incarnation.send.una.val row.incarnation.send_cold.timer_resent_end.val) ∧
    PathRetryPacketOrigin eR eM row.flight row.send.una row.agreed.send_mss
      p.seq.val (p.seq.val + p.text.val) := by
  match (plan_path_retry_effect bR bM eR eM row (some p)).mp h with
  | .no_hole (fin_plan := selected) .. =>
    obtain ⟨_, _, rfl, _⟩ := path_retry_fin_only_some selected
    exact (Nat.lt_irrefl 0 payload).elim
  | .planned (allowed := al) (edge := ed) (edge1 := ed1) (start := st) («end» := en) (off := off) (held := held)
      (span := sp) (avail := av) (dmss := dm) (text := tx)
      (not_fast := hnf) (allowed_ok := hall) (edge_ok := hedge) (edge1_ok := hedge1) (hole_some := hhole)
      (off_ok := hoff) (held_ok := hheld) (sub_ok := hsub) (avail_ok := hav)
      (min_ok := hmin) (text_pos := hpos) (plan_ok := hpl) .. =>
    obtain ⟨hseq, htx⟩ := plan_again_fields bR bM eR eM hpl
    simp only [path_retry_data_seq, path_retry_data_text]
    obtain ⟨hed1_le, hed1_to⟩ := plan_path_retry_edge_bounds hedge1
    have hspv := Library.sub_val hsub
    have hoffv := sub0_val hoff
    have hheldv := sub0_val hheld
    have hcast : (UScalar.cast UScalarTy.U64 row.send_buffer.len).val = row.send_buffer.len.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      have hb := row.send_buffer.len.hBounds
      simp only [UScalarTy.numBits] at hb ⊢
      rcases System.Platform.numBits_eq with e | e <;> simp [e] at hb <;> omega
    have havv : av.val = min sp.val held.val := by
      rw [min64_eq, Result.ok.injEq] at hav; rw [← hav]; exact lesser_val sp held
    have hminv : tx.val = min av.val dm.val := by
      rw [min64_eq, Result.ok.injEq] at hmin; rw [← hmin]; exact lesser_val av dm
    have htx_pos : 0 < tx.val := by
      by_contra hle; exact hpos (UScalar.eq_of_val_eq (by change tx.val = 0; omega))
    obtain ⟨hrat, huna, hst_en, hen_ed1, hen_ret, source⟩ := next_path_retry_hole_some_source hhole
    have hall_v : al.val = min row.incarnation.send.window.val row.incarnation.congestion.cwnd.val := by
      rw [min64_eq, Result.ok.injEq] at hall; rw [← hall]; exact lesser_val _ _
    have hed_v : ed.val ≤ row.incarnation.send.una.val + row.incarnation.send.window.val := by
      rw [min64_eq, Result.ok.injEq] at hedge
      have hv := lesser_val (core.num.U64.saturating_add row.incarnation.send.una al)
        row.incarnation.send.max
      have hs := Library.u64_saturating_add_val row.incarnation.send.una al
      rw [← hedge]; omega
    have hret_ne : row.flight.retry_end ≠ 0#u64 := by
      intro hz; have : row.flight.retry_end.val = 0 := by rw [hz]; rfl
      omega
    have hwin_pos : row.incarnation.send.window > 0#u64 := by
      change (0#u64 : U64).val < row.incarnation.send.window.val
      have : (0#u64 : U64).val = 0 := rfl; omega
    refine ⟨hret_ne, by rw [hseq]; exact hrat, by rw [hseq]; exact huna,
      by rw [htx]; exact htx_pos, by rw [hseq, htx]; omega, by rw [hseq, htx]; omega,
      hwin_pos, hnf, (fun hto => by have := hed1_to hto; rw [hseq, htx]; omega), ?_⟩
    obtain ⟨cursor, packet, oversized, starts, ends⟩ := source
    rw [hseq, htx]
    exact ⟨cursor, packet, oversized, starts, by omega⟩

/-- Retry-cursor and send-buffer bounds on `Conn::plan_path_retry` returning `some p` (no `FlightWf` required). -/
theorem plan_path_retry_retry_bounds {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p))
    (payload : 0 < p.text.val) :
    row.flight.retry_end ≠ 0#u64 ∧
    row.flight.retry_at.val ≤ p.seq.val ∧
    row.incarnation.send.una.val ≤ p.seq.val ∧
    0 < p.text.val ∧
    p.seq.val + p.text.val ≤ row.flight.retry_end.val ∧
    (p.seq.val - row.incarnation.send.una.val) + p.text.val ≤ row.send_buffer.len.val ∧
    row.incarnation.send.window > 0#u64 ∧
    row.incarnation.congestion.recovery ≠ .Fast ∧
    (row.incarnation.congestion.recovery = .Timeout →
      p.seq.val + p.text.val ≤
        max row.incarnation.send.una.val row.incarnation.send_cold.timer_resent_end.val) := by
  obtain ⟨retry, cursor, una, text, endBound, held, window, recovery, timeout, _⟩ :=
    plan_path_retry_retry_source h payload
  exact ⟨retry, cursor, una, text, endBound, held, window, recovery, timeout⟩

/-- `Conn::plan_path_retry` returning `some p` implies `retransmissions < R1_RETRANSMISSIONS`. -/
theorem plan_path_retry_below_r1 {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p)) :
    row.incarnation.retrans.retransmissions.val < conn.R1_RETRANSMISSIONS.val := by
  match (plan_path_retry_effect bR bM eR eM row (some p)).mp h with
  | .planned (below_r1 := hr1) .. | .no_hole (below_r1 := hr1) .. =>
    have hge : ¬ (conn.R1_RETRANSMISSIONS.val ≤ row.incarnation.retrans.retransmissions.val) := hr1
    omega

/-- `Conn::plan_path_retry` returning `some p` stays within `SND.UNA + cwnd` (RFC 5681 section 2). -/
theorem plan_path_retry_cwnd_bound {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p)) :
    p.seq.val + p.text.val ≤ row.incarnation.send.una.val + row.incarnation.congestion.cwnd.val := by
  match (plan_path_retry_effect bR bM eR eM row (some p)).mp h with
  | .no_hole (allowed_ok := allowed) (edge_ok := edge) (edge1_ok := clamped)
      (fin_ok := fin) (fin_plan := selected) .. =>
    obtain ⟨position, rfl, rfl, _⟩ := path_retry_fin_only_some selected
    have reads := path_retry_fin_candidate_some fin
    obtain ⟨_, bound, _⟩ := path_retry_window_bounds allowed edge clamped
    have before : position.val < _ := reads.within
    change position.val + 0 ≤ _
    omega
  | .planned (allowed := al) (edge := ed) (edge1 := ed1) (start := st) («end» := en) (held := hd)
      (span := sp) (avail := av) (dmss := dm) (text := tx)
      (allowed_ok := hall) (edge_ok := hedge) (edge1_ok := hedge1) (hole_some := hhole)
      (sub_ok := hsub) (avail_ok := hav) (min_ok := hmin) (plan_ok := hpl) .. =>
    obtain ⟨hseq, htx⟩ := plan_again_fields bR bM eR eM hpl
    obtain ⟨hed1_le, _⟩ := plan_path_retry_edge_bounds hedge1
    have hspv := Library.sub_val hsub
    have havv : av.val ≤ sp.val := by
      rw [min64_eq, Result.ok.injEq] at hav; rw [← hav]; have hv := lesser_val sp hd; omega
    have hminv : tx.val = min av.val dm.val := by
      rw [min64_eq, Result.ok.injEq] at hmin; rw [← hmin]; exact lesser_val av dm
    obtain ⟨_, hst_en, hen_ed1⟩ := next_path_retry_hole_some_bounds hhole
    have hall_v : al.val = min row.incarnation.send.window.val row.incarnation.congestion.cwnd.val := by
      rw [min64_eq, Result.ok.injEq] at hall; rw [← hall]; exact lesser_val _ _
    have hed_v : ed.val ≤ row.incarnation.send.una.val + row.incarnation.congestion.cwnd.val := by
      rw [min64_eq, Result.ok.injEq] at hedge
      have hv := lesser_val (core.num.U64.saturating_add row.incarnation.send.una al)
        row.incarnation.send.max
      have hs := Library.u64_saturating_add_val row.incarnation.send.una al
      rw [← hedge]; omega
    simp only [path_retry_data_seq, path_retry_data_text, hseq, htx]
    omega

/-- `Conn::plan_path_retry` returning `some p` enforces `p.seq = SND.UNA` when `SND.UNA ≤ recover`
(RFC 6675 section 5.1). -/
theorem plan_path_retry_post_rto_order {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p))
    (hle : row.incarnation.send.una ≤ row.incarnation.congestion.recover) :
    p.seq = row.incarnation.send.una := by
  match (plan_path_retry_effect bR bM eR eM row (some p)).mp h with
  | .no_hole (fin_plan := selected) .. =>
    obtain ⟨_, _, rfl, order⟩ := path_retry_fin_only_some selected
    exact order hle
  | .planned (order_ok := hord) (plan_ok := hpl) .. =>
    obtain ⟨hseq, _⟩ := plan_again_fields bR bM eR eM hpl
    rw [path_retry_data_seq, hseq]
    exact hord hle

/-- Whether a selected retry carries buffered data or repairs only the outstanding FIN. -/
inductive PathRetryPayload {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (p : output.Plan) : Prop where
  | data {fin : Option U64} {raw : output.Plan}
      (positive : 0 < p.text.val)
      (again : output.Conn.plan_again bR bM eR eM row p.seq p.text = ok raw)
      (result : p = pathRetryDataPlan fin raw)
  | fin (pending : row.flight.retry_fin = true)
      (after_cursor : row.flight.retry_at ≤ p.seq)
      (sent : row.incarnation.send.fin = .Sent p.seq)
      (no_text : p.text = 0#u64)
      (flags : p.flags = arrive.ACK ||| arrive.FIN)
      (before_max : p.seq.val < row.incarnation.send.max.val)
      (window_open : row.incarnation.send.window > 0#u64)
      (after_timeout : row.incarnation.congestion.recovery = .Timeout →
        p.seq.val + p.text.val ≤
          max row.incarnation.send.una.val row.incarnation.send_cold.timer_resent_end.val)

/-- Pure properties of `Conn::plan_path_retry` returning `some p` (no `FlightWf` or `Lawful` required). -/
theorem plan_path_retry_some_pure {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p)) :
    row.incarnation.send.next = row.incarnation.send.max ∧
    row.incarnation.ecn.timer_hold = false ∧
    row.incarnation.send.una.val ≤ p.seq.val ∧
    p.text.val ≤ row.incarnation.agreed.send_mss.val ∧
    p.seq.val + p.text.val ≤ row.incarnation.send.una.val + row.incarnation.send.window.val ∧
    p.seq.val + p.text.val ≤ row.incarnation.send.max.val ∧
    PathRetryPayload bR bM eR eM row p := by
  match (plan_path_retry_effect bR bM eR eM row (some p)).mp h with
  | .no_hole (at_max := atMax) (no_hold := noHold) (allowed_ok := allowed)
      (edge_ok := edge) (edge1_ok := clamped) (fin_ok := fin) (fin_plan := selected) .. =>
    obtain ⟨position, rfl, rfl, _⟩ := path_retry_fin_only_some selected
    have reads := path_retry_fin_candidate_some fin
    obtain ⟨wnd, _, maximum⟩ := path_retry_window_bounds allowed edge clamped
    have before : position.val < _ := reads.within
    have aboveUna : row.incarnation.send.una.val ≤ position.val := reads.una
    obtain ⟨_, timeoutBound⟩ := plan_path_retry_edge_bounds clamped
    exact ⟨atMax, noHold, aboveUna, Nat.zero_le _, by change position.val + 0 ≤ _; omega,
      by change position.val + 0 ≤ _; omega,
      .fin reads.pending reads.cursor reads.sent rfl rfl (by change position.val < _; omega)
        (by change 0 < row.incarnation.send.window.val; omega)
        (fun timeout => by have := timeoutBound timeout; change position.val + 0 ≤ _; omega)⟩
  | .planned (allowed := al) (edge := ed) (edge1 := ed1) (start := st) («end» := en) (held := hd)
      (span := sp) (avail := av) (dmss := dm) (text := tx)
      (at_max := hnm) (no_hold := hhold) (allowed_ok := hall) (edge_ok := hedge) (edge1_ok := hedge1) (hole_some := hhole)
      (sub_ok := hsub) (avail_ok := hav)
      (data_mss_ok := hdm) (min_ok := hmin) (text_pos := hpos) (plan_ok := hpl) .. =>
    obtain ⟨hseq, htx⟩ := plan_again_fields bR bM eR eM hpl
    obtain ⟨hed1_le, _⟩ := plan_path_retry_edge_bounds hedge1
    obtain ⟨dm', hdm', hdm_le⟩ := data_mss_total_local bR bM eR eM row
    rw [hdm', Result.ok.injEq] at hdm; subst hdm
    have hspv := Library.sub_val hsub
    have havv : av.val ≤ sp.val := by
      rw [min64_eq, Result.ok.injEq] at hav; rw [← hav]
      have hv := lesser_val sp hd; omega
    have hminv : tx.val = min av.val dm'.val := by
      rw [min64_eq, Result.ok.injEq] at hmin; rw [← hmin]; exact lesser_val av dm'
    have htx_pos : 0 < tx.val := by
      by_contra hle
      exact hpos (UScalar.eq_of_val_eq (by change tx.val = 0; omega))
    obtain ⟨huna_st, hst_en, hen_ed1⟩ := next_path_retry_hole_some_bounds hhole
    have hall_v : al.val = min row.incarnation.send.window.val row.incarnation.congestion.cwnd.val := by
      rw [min64_eq, Result.ok.injEq] at hall; rw [← hall]; exact lesser_val _ _
    have hed_v : ed.val ≤ row.incarnation.send.una.val + row.incarnation.send.window.val ∧
        ed.val ≤ row.incarnation.send.max.val := by
      rw [min64_eq, Result.ok.injEq] at hedge
      have hv := lesser_val (core.num.U64.saturating_add row.incarnation.send.una al)
        row.incarnation.send.max
      have hs := Library.u64_saturating_add_val row.incarnation.send.una al
      rw [← hedge]; omega
    refine ⟨hnm, hhold, ?_, ?_, ?_, ?_, .data ?_ ?_ rfl⟩
    · simpa only [path_retry_data_seq, hseq] using huna_st
    · simp only [path_retry_data_text, htx]; omega
    · simp only [path_retry_data_seq, path_retry_data_text, hseq, htx]; omega
    · simp only [path_retry_data_seq, path_retry_data_text, hseq, htx]; omega
    · simpa only [path_retry_data_text, htx] using htx_pos
    · simpa only [path_retry_data_seq, path_retry_data_text, hseq, htx] using hpl

theorem plan_path_retry_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    {maxBound textBound : Nat}
    (hwf : FlightWf lw row.flight row.incarnation.send.iss.val row.incarnation.send.una.val
      maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (hsack : row.sacked.len.val ≤ (lw.view row.sacked.rows).length) :
    ∃ out : Option output.Plan,
      output.Conn.plan_path_retry bR bM eR eM row = ok out := by
  by_cases hnm : row.incarnation.send.next = row.incarnation.send.max
  · cases hhold : row.incarnation.ecn.timer_hold with
    | true =>
      exact ⟨none, (plan_path_retry_effect bR bM eR eM row none).mpr (.ecn_hold hnm hhold)⟩
    | false =>
      by_cases hr1 : row.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS
      · exact ⟨none, (plan_path_retry_effect bR bM eR eM row none).mpr (.r1_reached hnm hhold hr1)⟩
      · by_cases hfast : row.incarnation.congestion.recovery = .Fast
        · exact ⟨none, (plan_path_retry_effect bR bM eR eM row none).mpr (.fast_recovery hnm hhold hr1 hfast)⟩
        · set allowed := lesser row.incarnation.send.window row.incarnation.congestion.cwnd
          have hall_ok : seq.min64 row.incarnation.send.window row.incarnation.congestion.cwnd = ok allowed :=
            min64_eq _ _
          set wndEdge := core.num.U64.saturating_add row.incarnation.send.una allowed
          set edge := lesser wndEdge row.incarnation.send.max
          have hedge_ok : seq.min64 wndEdge row.incarnation.send.max = ok edge := min64_eq _ _
          obtain ⟨edge1, hedge1, _⟩ : ∃ edge1, PlanPathRetryEdge row edge edge1 ∧ edge1.val ≤ edge.val := by
            cases hrec : row.incarnation.congestion.recovery with
            | Fast => exact absurd hrec hfast
            | None => exact ⟨edge, .none_rec hrec, Nat.le_refl _⟩
            | Timeout =>
              set cap := greater row.incarnation.send.una row.incarnation.send_cold.timer_resent_end
              have hcap : seq.max64 row.incarnation.send.una row.incarnation.send_cold.timer_resent_end = ok cap :=
                max64_eq _ _
              set edge1 := lesser edge cap
              have hclamp : seq.min64 edge cap = ok edge1 := min64_eq _ _
              have hlv : edge1.val = min edge.val cap.val := lesser_val edge cap
              exact ⟨edge1, .timeout_rec hrec hcap hclamp, by omega⟩
          obtain ⟨fin, selected⟩ := path_retry_fin_candidate_total lw row edge1 hsack
          obtain ⟨ho, hhole, hhole_post⟩ := next_path_retry_hole_total hwf hlim hsack
            row.incarnation.send.una edge1 row.incarnation.agreed.send_mss
          cases ho with
          | none =>
            exact ⟨pathRetryFinOnly row fin, (plan_path_retry_effect bR bM eR eM row _).mpr
              (.no_hole hnm hhold hr1 hfast hall_ok hedge_ok hedge1 selected hhole rfl)⟩
          | some pr =>
            rcases pr with ⟨st, en⟩
            obtain ⟨_, hst_lt, _, _, hen_max, _⟩ := hhole_post st en rfl
            by_cases hskip : row.incarnation.send.una ≤ row.incarnation.congestion.recover ∧
                st ≠ row.incarnation.send.una
            · exact ⟨none, (plan_path_retry_effect bR bM eR eM row none).mpr
                (.post_rto_skip hnm hhold hr1 hfast hall_ok hedge_ok hedge1 selected hhole hskip.1 hskip.2)⟩
            · have hord : row.incarnation.send.una ≤ row.incarnation.congestion.recover →
                  st = row.incarnation.send.una := by
                intro hle
                by_contra hne
                exact hskip ⟨hle, hne⟩
              obtain ⟨off, hoff, _⟩ := sub0_exists st row.incarnation.send.una
              obtain ⟨held, hheld, _⟩ := sub0_exists (UScalar.cast .U64 row.send_buffer.len) off
              obtain ⟨span, hsub, hspanv⟩ := Library.sub_ok en st (by omega)
              set av := lesser span held
              have hav_ok : seq.min64 span held = ok av := min64_eq span held
              have havv : av.val = min span.val held.val := lesser_val span held
              obtain ⟨dm, hdm, _⟩ := data_mss_total_local bR bM eR eM row
              set tx := lesser av dm
              have hmin_ok : seq.min64 av dm = ok tx := min64_eq av dm
              have htxv : tx.val = min av.val dm.val := lesser_val av dm
              by_cases htz : tx = 0#u64
              · rw [htz] at hmin_ok
                exact ⟨none, (plan_path_retry_effect bR bM eR eM row none).mpr
                  (.zero_text hnm hhold hr1 hfast hall_ok hedge_ok hedge1 selected hhole hord hoff hheld hsub hav_ok hdm hmin_ok)⟩
              · have hlim64 : seq.LIMIT.val ≤ UScalar.max .U64 := by rw [seq.LIMIT_val, u64_max_eq]; omega
                obtain ⟨p, hpl, _, _⟩ := plan_again_total_local bR bM eR eM row st tx (by omega)
                exact ⟨some (pathRetryDataPlan fin p), (plan_path_retry_effect bR bM eR eM row _).mpr
                  (.planned hnm hhold hr1 hfast hall_ok hedge_ok hedge1 selected hhole hord hoff hheld
                    hsub hav_ok hdm hmin_ok htz hpl)⟩
  · exact ⟨none, (plan_path_retry_effect bR bM eR eM row none).mpr (.rewound hnm)⟩

end TcpLayerFlight
