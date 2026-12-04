import FictionetLayerTcp
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpSegmentRfc
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import Sockets.Spec.Core
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerSackEcn

/-- Abstract real-arithmetic `TcpProtoSpec.Cubic.State` view of a `conn.Conn`'s
congestion and CUBIC fields. Written as a local notation so no theorem signature
mentions a package-local definition (required by `#rfc_acceptance`). -/
local notation "cubicState⟦" c "⟧" =>
  ({ cwnd := ((congestion.Congestion.cwnd (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     ssthresh := ((congestion.Congestion.ssthresh (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     smss := ((congestion.Congestion.mss (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     wMax := ((congestion.Cubic.w_max (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndPrior := ((congestion.Cubic.cwnd_prior (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndEpoch := ((congestion.Cubic.cwnd_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     wEst := ((congestion.Cubic.w_est (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     k := ((congestion.Cubic.k_ms (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     tEpoch := ((congestion.Cubic.t_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     epochActive := congestion.Cubic.epoch_active (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     fastConvergence := congestion.Cubic.fast_convergence (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     inTimeout := match congestion.Congestion.recovery (conn.Incarnation.congestion (conn.Conn.incarnation c)) with
       | congestion.Recovery.Timeout => true | _ => false } :
    TcpProtoSpec.Cubic.State)

/-- Row `i` of a list of rows of a run table; a place past the list reads as
the empty run. A local notation, so no theorem signature mentions a
package-local definition (required by `#rfc_acceptance`). -/
local notation "row⟦" l ", " i "⟧" =>
  (Option.getD (l[i]?) ({ start := 0#u64, «end» := 0#u64 } : assemble.Run))

private theorem fill_sack_loop0_aux
    (fuel : Nat)
    (recent : Array U64 4#usize)
    (rows : Slice assemble.Run)
    (opts opts' : fictionet_proto_tcp.segment.Summary)
    (max_blocks len : Usize)
    (used used' : Array Usize 4#usize)
    (out out' r rlen : Usize)
    (hfuel : 4 - r.val ≤ fuel)
    (_hmax4 : max_blocks.val ≤ 4)
    (hout_le : out.val ≤ max_blocks.val)
    (hused_lt : ∀ p < out.val, ∀ v, used.val[p]? = some v → v.val < len.val)
    (hused_dist : ∀ p q, p < out.val → q < out.val → p ≠ q →
      ∀ vp vq, used.val[p]? = some vp → used.val[q]? = some vq → vp.val ≠ vq.val)
    (hruns : SackRuns rows.val len.val opts.sack.val out.val)
    (h : output.Conn.fill_sack_loop0 recent opts max_blocks rows len used out r rlen =
      ok (opts', used', out')) :
    out.val ≤ out'.val ∧ out'.val ≤ max_blocks.val ∧
    (∀ p < out'.val, ∀ v, used'.val[p]? = some v → v.val < len.val) ∧
    (∀ p q, p < out'.val → q < out'.val → p ≠ q →
      ∀ vp vq, used'.val[p]? = some vp → used'.val[q]? = some vq → vp.val ≠ vq.val) ∧
    (1 ≤ out.val → opts'.sack.val[0]? = opts.sack.val[0]?) ∧
    SackRuns rows.val len.val opts'.sack.val out'.val := by
  induction fuel generalizing opts used out r with
  | zero =>
    unfold output.Conn.fill_sack_loop0 at h
    have hcond : ¬ (((r < rlen) && (r < 4#usize)) && (out < max_blocks)) := by
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have : r.val < 4 := hc.1.2
      omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨Nat.le_refl _, hout_le, hused_lt, hused_dist, fun _ => rfl, hruns⟩
  | succ fuel ih =>
    unfold output.Conn.fill_sack_loop0 at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hr4 : r.val < 4 := hcond.1.2
      have hout_lt : out.val < max_blocks.val := hcond.2
      obtain ⟨pos, -, h⟩ := bind_ok_inv h
      obtain ⟨j, -, h⟩ := bind_ok_inv h
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      obtain ⟨⟨opts1, used1, out1⟩, hstep, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
      have hr1v : r1.val = r.val + 1 := add_ok r 1#usize r1 hr1
      split at hstep
      · rename_i hadd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hadd
        have hj_lt : j.val < len.val := hadd.1.1
        have hbf : b = false := by cases b; rfl; simp at hadd
        rw [hbf] at hb
        have hnot_in := used_contains_false_inv used out j hb
        obtain ⟨run, hrun, hstep⟩ := bind_ok_inv hstep
        obtain ⟨l_w, hl_w, hstep⟩ := bind_ok_inv hstep
        obtain ⟨r_w, hr_w, hstep⟩ := bind_ok_inv hstep
        obtain ⟨a1, ha1, hstep⟩ := bind_ok_inv hstep
        have ⟨hout4, ha1val⟩ := array_update_ok opts.sack a1 out { left := l_w, right := r_w } ha1
        have hruns1 : SackRuns rows.val len.val a1.val (out.val + 1) := by
          rw [ha1val]
          exact sackRuns_set hruns (by have := opts.sack.property; omega) hj_lt
            (slice_index_get rows j run hrun).2 (wire_val hl_w) (wire_val hr_w)
        obtain ⟨a2, ha2, hstep⟩ := bind_ok_inv hstep
        have ⟨_, ha2val⟩ := array_update_ok used a2 out j ha2
        obtain ⟨out2, hout2, hstep⟩ := bind_ok_inv hstep
        have hout2v : out2.val = out.val + 1 := add_ok out 1#usize out2 hout2
        have hstep_eq := Prod.mk.inj (ok_inj hstep)
        have hopts1_eq : opts1 = { opts with sack := a1 } := hstep_eq.1.symm
        have hused1_eq : used1 = a2 := (Prod.mk.inj hstep_eq.2).1.symm
        have hout1_eq : out1 = out2 := (Prod.mk.inj hstep_eq.2).2.symm
        rw [hopts1_eq, hused1_eq, hout1_eq] at h
        have hlt' : ∀ p < out2.val, ∀ v, a2.val[p]? = some v → v.val < len.val := by
          intro p hp v hv
          rw [ha2val] at hv
          by_cases hpeq : p = out.val
          · subst hpeq
            rw [List.getElem?_set_self (by have := used.property; omega)] at hv
            cases hv; exact hj_lt
          · rw [List.getElem?_set_ne (Ne.symm hpeq)] at hv
            exact hused_lt p (by omega) v hv
        have hdist' : ∀ p q, p < out2.val → q < out2.val → p ≠ q →
            ∀ vp vq, a2.val[p]? = some vp → a2.val[q]? = some vq → vp.val ≠ vq.val := by
          intro p q hp hq hpq vp vq hvp hvq
          rw [ha2val] at hvp hvq
          by_cases hpo : p = out.val
          · subst hpo
            rw [List.getElem?_set_self (by have := used.property; omega)] at hvp
            cases hvp
            rw [List.getElem?_set_ne hpq] at hvq
            intro heq
            have : vq = j := UScalar.eq_of_val_eq heq.symm
            subst this; exact hnot_in q (by omega) hvq
          · by_cases hqo : q = out.val
            · subst hqo
              rw [List.getElem?_set_self (by have := used.property; omega)] at hvq
              cases hvq
              rw [List.getElem?_set_ne (Ne.symm hpo)] at hvp
              intro heq
              have : vp = j := UScalar.eq_of_val_eq heq
              subst this; exact hnot_in p (by omega) hvp
            · rw [List.getElem?_set_ne (Ne.symm hpo)] at hvp
              rw [List.getElem?_set_ne (Ne.symm hqo)] at hvq
              exact hused_dist p q (by omega) (by omega) hpq vp vq hvp hvq
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih { opts with sack := a1 } a2 out2 r1
          (by omega) (by omega) hlt' hdist' (by rw [hout2v]; exact hruns1) h
        refine ⟨by omega, h2, h3, h4, fun hge1 => ?_, h6⟩
        have h0 : a1.val[0]? = opts.sack.val[0]? := by
          rw [ha1val, List.getElem?_set_ne (by omega)]
        exact (h5 (by omega)).trans h0
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
        exact ih opts used out r1 (by omega) hout_le hused_lt hused_dist hruns h
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨Nat.le_refl _, hout_le, hused_lt, hused_dist, fun _ => rfl, hruns⟩

private theorem fill_sack_loop1_aux
    (fuel : Nat)
    (rows : Slice assemble.Run)
    (opts opts' : fictionet_proto_tcp.segment.Summary)
    (max_blocks len : Usize)
    (used : Array Usize 4#usize)
    (out out' i : Usize)
    (hfuel : len.val - i.val ≤ fuel)
    (hmax4 : max_blocks.val ≤ 4)
    (hout_le : out.val ≤ max_blocks.val)
    (hused_lt : ∀ p < out.val, ∀ v, used.val[p]? = some v → v.val < len.val)
    (hused_dist : ∀ p q, p < out.val → q < out.val → p ≠ q →
      ∀ vp vq, used.val[p]? = some vp → used.val[q]? = some vq → vp.val ≠ vq.val)
    (hruns : SackRuns rows.val len.val opts.sack.val out.val)
    (h : output.Conn.fill_sack_loop1 opts max_blocks rows len used out i =
      ok (opts', out')) :
    out.val ≤ out'.val ∧ out'.val ≤ max_blocks.val ∧ out'.val ≤ len.val ∧
    (1 ≤ out.val → opts'.sack.val[0]? = opts.sack.val[0]?) ∧
    SackRuns rows.val len.val opts'.sack.val out'.val := by
  induction fuel generalizing opts used out i with
  | zero =>
    unfold output.Conn.fill_sack_loop1 at h
    have hcond : ¬ ((i < len) && (out < max_blocks)) := by
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have : i.val < len.val := hc.1
      omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨Nat.le_refl _, hout_le, used_distinct_le_len used out len (by omega) hused_lt hused_dist,
      fun _ => rfl, hruns⟩
  | succ fuel ih =>
    unfold output.Conn.fill_sack_loop1 at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hi_lt : i.val < len.val := hcond.1
      have hout_lt : out.val < max_blocks.val := hcond.2
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      obtain ⟨⟨opts1, used1, out1⟩, hstep, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
      split at hstep
      · rename_i hadd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hadd
        have hbf : b = false := by cases b; rfl; simp at hadd
        rw [hbf] at hb
        have hnot_in := used_contains_false_inv used out i hb
        obtain ⟨run, hrun, hstep⟩ := bind_ok_inv hstep
        obtain ⟨l_w, hl_w, hstep⟩ := bind_ok_inv hstep
        obtain ⟨r_w, hr_w, hstep⟩ := bind_ok_inv hstep
        obtain ⟨a1, ha1, hstep⟩ := bind_ok_inv hstep
        have ⟨hout4, ha1val⟩ := array_update_ok opts.sack a1 out { left := l_w, right := r_w } ha1
        have hruns1 : SackRuns rows.val len.val a1.val (out.val + 1) := by
          rw [ha1val]
          exact sackRuns_set hruns (by have := opts.sack.property; omega) hi_lt
            (slice_index_get rows i run hrun).2 (wire_val hl_w) (wire_val hr_w)
        obtain ⟨a2, ha2, hstep⟩ := bind_ok_inv hstep
        have ⟨_, ha2val⟩ := array_update_ok used a2 out i ha2
        obtain ⟨out2, hout2, hstep⟩ := bind_ok_inv hstep
        have hout2v : out2.val = out.val + 1 := add_ok out 1#usize out2 hout2
        have hstep_eq := Prod.mk.inj (ok_inj hstep)
        have hopts1_eq : opts1 = { opts with sack := a1 } := hstep_eq.1.symm
        have hused1_eq : used1 = a2 := (Prod.mk.inj hstep_eq.2).1.symm
        have hout1_eq : out1 = out2 := (Prod.mk.inj hstep_eq.2).2.symm
        rw [hopts1_eq, hused1_eq, hout1_eq] at h
        have hlt' : ∀ p < out2.val, ∀ v, a2.val[p]? = some v → v.val < len.val := by
          intro p hp v hv
          rw [ha2val] at hv
          by_cases hpeq : p = out.val
          · subst hpeq
            rw [List.getElem?_set_self (by have := used.property; omega)] at hv
            cases hv; exact hi_lt
          · rw [List.getElem?_set_ne (Ne.symm hpeq)] at hv
            exact hused_lt p (by omega) v hv
        have hdist' : ∀ p q, p < out2.val → q < out2.val → p ≠ q →
            ∀ vp vq, a2.val[p]? = some vp → a2.val[q]? = some vq → vp.val ≠ vq.val := by
          intro p q hp hq hpq vp vq hvp hvq
          rw [ha2val] at hvp hvq
          by_cases hpo : p = out.val
          · subst hpo
            rw [List.getElem?_set_self (by have := used.property; omega)] at hvp
            cases hvp
            rw [List.getElem?_set_ne hpq] at hvq
            intro heq
            have : vq = i := UScalar.eq_of_val_eq heq.symm
            subst this; exact hnot_in q (by omega) hvq
          · by_cases hqo : q = out.val
            · subst hqo
              rw [List.getElem?_set_self (by have := used.property; omega)] at hvq
              cases hvq
              rw [List.getElem?_set_ne (Ne.symm hpo)] at hvp
              intro heq
              have : vp = i := UScalar.eq_of_val_eq heq
              subst this; exact hnot_in p (by omega) hvp
            · rw [List.getElem?_set_ne (Ne.symm hpo)] at hvp
              rw [List.getElem?_set_ne (Ne.symm hqo)] at hvq
              exact hused_dist p q (by omega) (by omega) hpq vp vq hvp hvq
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih { opts with sack := a1 } a2 out2 i1
          (by omega) (by omega) hlt' hdist' (by rw [hout2v]; exact hruns1) h
        refine ⟨by omega, h2, h3, fun hge1 => ?_, h5⟩
        have h0 : a1.val[0]? = opts.sack.val[0]? := by
          rw [ha1val, List.getElem?_set_ne (by omega)]
        exact (h4 (by omega)).trans h0
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
        exact ih opts used out i1 (by omega) hout_le hused_lt hused_dist hruns h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨Nat.le_refl _, hout_le, used_distinct_le_len used out len (by omega) hused_lt hused_dist,
        fun _ => rfl, hruns⟩

/-- RFC 2018 §4: `output.Conn.fill_sack` emits at most 3 SACK blocks when
Timestamps are enabled or 4 otherwise, never more than `c.early.len`, and
whenever `c.early.len > 0` emits at least 1 block whose first entry
`opts'.sack.val[0]?` is the wire encoding of the triggering block at
`c.incarnation.recv_cold.early_last` (or index `0` when `early_last ≥ len`). The rows are
read through the storage, whose law is `lw`. -/
theorem fill_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (opts opts' : fictionet_proto_tcp.segment.Summary) (max_blocks : Usize)
    (hmax_pos : 0 < max_blocks.val) (hmax_le : max_blocks.val ≤ 4)
    (h : output.Conn.fill_sack iR iM eR eM c opts max_blocks = ok opts') :
    opts'.sack_len.val ≤ max_blocks.val ∧
    opts'.sack_len.val ≤ c.early.len.val ∧
    (0 < c.early.len.val →
      1 ≤ opts'.sack_len.val ∧
      ∃ blk, opts'.sack.val[0]? = some blk ∧
        blk.left.val =
          (row⟦(lw.view c.early.rows).val,
            if c.incarnation.recv_cold.early_last.val < c.early.len.val
            then c.incarnation.recv_cold.early_last.val else 0⟧.start).val % 4294967296 ∧
        blk.right.val =
          (row⟦(lw.view c.early.rows).val,
            if c.incarnation.recv_cold.early_last.val < c.early.len.val
            then c.incarnation.recv_cold.early_last.val else 0⟧.end).val % 4294967296) ∧
    SackRuns (lw.view c.early.rows).val c.early.len.val opts'.sack.val opts'.sack_len.val := by
  unfold output.Conn.fill_sack at h
  have hmax_ne0 : ¬ (max_blocks = 0#usize) := by
    intro h0; subst h0; simp at hmax_pos
  simp only [hmax_ne0, ↓reduceIte] at h
  obtain ⟨rows, hrows, h⟩ := bind_ok_inv h
  rw [lw.as_ref] at hrows
  have hrows_eq := ok_inj hrows
  subst hrows_eq
  obtain ⟨first, hfirst, h⟩ := bind_ok_inv h
  have hfirst_val : first.val =
      if c.incarnation.recv_cold.early_last.val < c.early.len.val
      then c.incarnation.recv_cold.early_last.val else 0 := by
    split at hfirst
    · rename_i hlt
      have hltv : c.incarnation.recv_cold.early_last.val < c.early.len.val := hlt
      simp only [hltv, ↓reduceIte]; rw [← ok_inj hfirst]
    · rename_i hge
      have hgev : ¬ (c.incarnation.recv_cold.early_last.val < c.early.len.val) := hge
      simp only [hgev, ↓reduceIte]; rw [← ok_inj hfirst]; rfl
  obtain ⟨⟨opts1, used1, out⟩, hinit, h⟩ := bind_ok_inv h
  obtain ⟨⟨opts2, used2, out1⟩, hloop0, h⟩ := bind_ok_inv h
  obtain ⟨⟨opts3, out2⟩, hloop1, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  have hopts' := ok_inj h
  have hcast : ∀ v : Usize, v.val ≤ 4 → (UScalar.cast .U8 v).val = v.val := fun v hv => by
    have hc : (UScalar.cast .U8 v).val = v.val % 2 ^ 8 := by
      simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]; rfl
    rw [hc]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hlen0 : c.early.len.val = 0
  · have hnotlt : ¬ (first < c.early.len) := by
      intro hlt; have : first.val < c.early.len.val := hlt; omega
    simp only [hnotlt, ↓reduceIte] at hinit
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj hinit)
    obtain ⟨_, hout1_le, hlt1, hdist1, _, hruns1⟩ := fill_sack_loop0_aux 4
      c.incarnation.recv_cold.sack_recent
      (lw.view c.early.rows) opts opts2 max_blocks c.early.len
      (Array.repeat 4#usize c.early.len) used2 0#usize out1 0#usize c.incarnation.recv_cold.sack_recent_len
      (by simp) hmax_le (by simp) (fun p hp => by simp at hp) (fun p _ hp => by simp at hp)
      (fun k hk => by simp at hk) hloop0
    obtain ⟨_, hout2_le, hout2_len, _, hruns2⟩ := fill_sack_loop1_aux c.early.len.val
      (lw.view c.early.rows) opts2 opts3 max_blocks c.early.len
      used2 out1 out2 0#usize (by simp) hmax_le hout1_le hlt1 hdist1 hruns1 hloop1
    subst hopts'
    dsimp only
    rw [hcast out2 (by omega)]
    exact ⟨hout2_le, hout2_len, fun hpos => by omega, hruns2⟩
  · have hfirst_lt : first.val < c.early.len.val := by
      rw [hfirst_val]; split <;> omega
    have hlt_b : first < c.early.len := hfirst_lt
    simp only [hlt_b, ↓reduceIte] at hinit
    obtain ⟨r0, hr0, hinit⟩ := bind_ok_inv hinit
    have hr0eq := row_of_get (slice_index_get (lw.view c.early.rows) first r0 hr0).2
    obtain ⟨w0, hw0, hinit⟩ := bind_ok_inv hinit
    have hw0v := wire_val hw0
    obtain ⟨w1, hw1, hinit⟩ := bind_ok_inv hinit
    have hw1v := wire_val hw1
    obtain ⟨a0, ha0, hinit⟩ := bind_ok_inv hinit
    have ⟨_, ha0val⟩ := array_update_ok opts.sack a0 0#usize { left := w0, right := w1 } ha0
    obtain ⟨u0, hu0, hinit⟩ := bind_ok_inv hinit
    have ⟨_, hu0val⟩ := array_update_ok (Array.repeat 4#usize c.early.len) u0 0#usize first hu0
    have hinit_eq := Prod.mk.inj (ok_inj hinit)
    have hopts1_eq : opts1 = { opts with sack := a0 } := hinit_eq.1.symm
    have hused1_eq : used1 = u0 := (Prod.mk.inj hinit_eq.2).1.symm
    have hout_eq : out = 1#usize := (Prod.mk.inj hinit_eq.2).2.symm
    rw [hopts1_eq, hused1_eq, hout_eq] at hloop0
    have hu0_lt : ∀ p < (1#usize : Usize).val, ∀ v, u0.val[p]? = some v → v.val < c.early.len.val := by
      intro p hp v hv
      have hp0 : p = 0 := by change p < 1 at hp; omega
      subst hp0
      have h0eq : (0#usize : Usize).val = 0 := rfl
      rw [hu0val, h0eq, List.getElem?_set_self (by simp)] at hv
      cases hv; exact hfirst_lt
    have hu0_dist : ∀ p q, p < (1#usize : Usize).val → q < (1#usize : Usize).val → p ≠ q →
        ∀ vp vq, u0.val[p]? = some vp → u0.val[q]? = some vq → vp.val ≠ vq.val := by
      intro p q hp hq hpq
      change p < 1 at hp; change q < 1 at hq; omega
    have hruns0 : SackRuns (lw.view c.early.rows).val c.early.len.val a0.val 1 := by
      have hslen : opts.sack.val.length = 4 := opts.sack.property
      change a0.val = opts.sack.val.set 0 { left := w0, right := w1 } at ha0val
      rw [ha0val]
      exact sackRuns_set (out := 0) (fun k hk => absurd hk (Nat.not_lt_zero k)) (by omega)
        hfirst_lt (slice_index_get (lw.view c.early.rows) first r0 hr0).2 hw0v hw1v
    obtain ⟨hout1_ge, hout1_le, hlt1, hdist1, hsack0_0, hruns1⟩ := fill_sack_loop0_aux 4
      c.incarnation.recv_cold.sack_recent
      (lw.view c.early.rows) { opts with sack := a0 } opts2 max_blocks c.early.len
      u0 used2 1#usize out1 0#usize c.incarnation.recv_cold.sack_recent_len
      (by simp) hmax_le (by change 1 ≤ max_blocks.val; omega) hu0_lt hu0_dist hruns0 hloop0
    obtain ⟨hout2_ge, hout2_le, hout2_len, hsack0_1, hruns2⟩ := fill_sack_loop1_aux c.early.len.val
      (lw.view c.early.rows) opts2 opts3 max_blocks c.early.len
      used2 out1 out2 0#usize (by simp) hmax_le hout1_le hlt1 hdist1 hruns1 hloop1
    subst hopts'
    dsimp only
    rw [hcast out2 (by omega), hsack0_1 (by change 1 ≤ out1.val at hout1_ge; omega),
      hsack0_0 (by decide)]
    dsimp only
    have hslen4 : opts.sack.val.length = 4 := opts.sack.property
    change a0.val = opts.sack.val.set 0 { left := w0, right := w1 } at ha0val
    have hblk0 : a0.val[0]? = some { left := w0, right := w1 } := by
      rw [ha0val, List.getElem?_set_self (by omega)]
    rw [hblk0]
    refine ⟨hout2_le, hout2_len,
      fun _ => ⟨by change 1 ≤ out1.val at hout1_ge; omega, { left := w0, right := w1 }, rfl,
        by dsimp only; rw [hw0v, ← hr0eq, hfirst_val],
        by dsimp only; rw [hw1v, ← hr0eq, hfirst_val]⟩, hruns2⟩

private theorem hold_early_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (pos : U64)
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨rfl, rfl⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_ecn_eq iR iM eR eM _ c1 _ _ hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
        rw [hm]; exact h1
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_ecn_eq iR iM eR eM _ c1 _ _ hc1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨inserted, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases inserted with
      | none =>
        dsimp only at h
        obtain ⟨snapshot, snapshotRun, h⟩ := bind_ok_inv h
        obtain ⟨c2, evict, snapshotRun⟩ := bind_ok_inv snapshotRun
        have h2 := evict_highest_run_ecn_eq iR iM eR eM _ c2 evict
        obtain ⟨⟨added, _⟩, -, snapshotRun⟩ := bind_ok_inv snapshotRun
        simp only [uncurry_apply_pair] at snapshotRun
        rw [← ok_inj snapshotRun] at h
        cases added with
        | none => rw [← ok_inj h]; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
        | some idx =>
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
          have h3 := record_sack_recent_ecn_eq iR iM eR eM _ c3 _ _ hc3
          obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
          rw [hm]
          exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_ecn_eq iR iM eR eM _ c2 _ _ hc2
        obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
        rw [hm]; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem take_text_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64) (w : Bool)
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen.from_tw = c.reopen.from_tw := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_ecn_eq iR iM eR eM c c1 _ _ _ _ hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact ⟨h1.1, by rw [h1.2]⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : c1.incarnation.ecn = c.incarnation.ecn ∧ c1.reopen.from_tw = c.reopen.from_tw := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair, lift, bind_ok] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨rfl, rfl⟩
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_ecn_eq iR iM eR eM c c2 _ _ hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : c3.incarnation.ecn = c2.incarnation.ecn ∧ c3.reopen.from_tw = c2.reopen.from_tw := by
            split at hc3
            · rw [← ok_inj hc3]; exact ⟨rfl, rfl⟩
            · have hj := join_early_held_ecn_eq iR iM eR eM _ c3 hc3; exact hj
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact ⟨h3.1.trans h2.1, h3.2.trans (by rw [h2.2])⟩
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_ecn_eq iR iM eR eM _ c2 hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact ⟨h2.1.trans h1.1, (by rw [h2.2]; exact h1.2)⟩

/-- Text processing preserves ECN on a row without a saved TIME-WAIT incarnation. -/
theorem arrive_text_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hno_tw : c.reopen.from_tw = false)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : c1.incarnation.ecn = c.incarnation.ecn ∧ c1.reopen = c.reopen := by
    split at hc1
    · have hnu := note_urgent_ecn_eq iR iM eR eM _ c1 _ _ hc1; exact hnu
    · rw [← ok_inj hc1]; exact ⟨rfl, rfl⟩
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : c2.incarnation.ecn = c1.incarnation.ecn ∧ c2.reopen.from_tw = c1.reopen.from_tw := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_ecn_eq iR iM eR eM c1 c3 _ _ _ _ hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, rfl⟩
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, rfl⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, rfl⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : c3.incarnation.ecn = c2.incarnation.ecn ∧ c3.reopen.from_tw = c2.reopen.from_tw := by
    split at hc3
    · split at hc3
      · exact arrive_fin_ecn_eq iR iM eR eM c2 c3 hc3
      · rw [← ok_inj hc3]; exact ⟨rfl, rfl⟩
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hc3
        exact ⟨rfl, rfl⟩
      · rw [← ok_inj hc3]; exact ⟨rfl, rfl⟩
  have hftw : c3.reopen.from_tw = false := by rw [h3.2, h2.2, h1.2, hno_tw]
  split at h
  · unfold arrive.Conn.reset at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair, hftw, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
    have h4 : c4.incarnation.ecn = c3.incarnation.ecn := by
      split at hc4
      · simp only [lift, bind_ok] at hc4
        obtain ⟨c_la, hla, hc4⟩ := bind_ok_inv hc4
        have hla_ecn : c_la.incarnation.ecn = c3.incarnation.ecn := by
          unfold arrive.Conn.listen_again at hla
          obtain ⟨_, -, hla⟩ := bind_ok_inv hla
          obtain ⟨_, -, hla⟩ := bind_ok_inv hla
          obtain ⟨_, -, hla⟩ := bind_ok_inv hla
          obtain ⟨_, -, hla⟩ := bind_ok_inv hla
          simp only [lift, bind_ok] at hla
          rw [← ok_inj hla]
        split at hc4 <;> (rw [← ok_inj hc4]; exact hla_ecn)
      · obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
        obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
        obtain ⟨c_cl, hc_cl, hc4⟩ := bind_ok_inv hc4
        have hcl_ecn : c_cl.ecn = c3.incarnation.ecn := by
          unfold arrive.Conn.close_row at hc_cl
          simp only [lift, bind_ok] at hc_cl
          obtain ⟨⟨_, _⟩, -, hc_cl⟩ := bind_ok_inv hc_cl
          rw [← ok_inj hc_cl]
        obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
        obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
        obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
        obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
        rw [← ok_inj hc4]; exact hcl_ecn
    obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
    obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM c4 c5 hc5
    rw [← ok_inj h, hm, h4, h3.1, h2.1, h1.1]
  · rw [← ok_inj h, h3.1, h2.1, h1.1]

end TcpLayerSackEcn
