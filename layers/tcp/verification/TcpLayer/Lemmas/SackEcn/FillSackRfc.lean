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
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Output.FillSack
import TcpLayer.Effect.Output.UsedContains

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

private theorem fill_sack_recent_aux
    (recent : Array U64 4#usize)
    (rows : Slice assemble.Run)
    (rlen max_blocks len : Usize)
    (st0 st1 : fictionet_proto_tcp.segment.Summary × Array Usize 4#usize × Usize)
    (r : Usize)
    (hfold : Loop.LoopFold (TcpEffect.fillSackRecentLimit rlen)
      (TcpEffect.FillSackRecentStep recent max_blocks rows len) r st0 st1) :
    let (opts0, used0, out0) := st0
    let (opts', used', out') := st1
    out0.val ≤ max_blocks.val →
    (∀ p < out0.val, ∀ v, used0.val[p]? = some v → v.val < len.val) →
    (∀ p q, p < out0.val → q < out0.val → p ≠ q →
      ∀ vp vq, used0.val[p]? = some vp → used0.val[q]? = some vq → vp.val ≠ vq.val) →
    SackRuns rows.val len.val opts0.sack.val out0.val →
    out0.val ≤ out'.val ∧ out'.val ≤ max_blocks.val ∧
    (∀ p < out'.val, ∀ v, used'.val[p]? = some v → v.val < len.val) ∧
    (∀ p q, p < out'.val → q < out'.val → p ≠ q →
      ∀ vp vq, used'.val[p]? = some vp → used'.val[q]? = some vq → vp.val ≠ vq.val) ∧
    (1 ≤ out0.val → opts'.sack.val[0]? = opts0.sack.val[0]?) ∧
    SackRuns rows.val len.val opts'.sack.val out'.val := by
  induction hfold with
  | done _ =>
    intro hout_le hused_lt hused_dist hruns
    exact ⟨Nat.le_refl _, hout_le, hused_lt, hused_dist, fun _ => rfl, hruns⟩
  | @step _ _ acc _ _ _ st _ _ ih =>
    rcases acc with ⟨opts, used, out⟩
    intro hout_le_0 hused_lt_0 hused_dist_0 hruns_0
    have hout_le : out.val ≤ max_blocks.val := hout_le_0
    have hused_lt : ∀ p < out.val, ∀ v, used.val[p]? = some v → v.val < len.val := hused_lt_0
    have hused_dist : ∀ p q, p < out.val → q < out.val → p ≠ q →
        ∀ vp vq, used.val[p]? = some vp → used.val[q]? = some vq → vp.val ≠ vq.val := hused_dist_0
    have hruns : SackRuns rows.val len.val opts.sack.val out.val := hruns_0
    match st with
    | .full .. => exact ih hout_le hused_lt hused_dist hruns
    | .skip .. => exact ih hout_le hused_lt hused_dist hruns
    | .add (out1 := out1) (j := j) (in_bounds := hj_lt) (fresh := hfresh)
        (push := hpush) (inc_out := hout2) .. =>
      have hb : output.used_contains used out j = ok false := by
        rw [TcpEffect.used_contains_eq, hfresh]
      have hnot_in := used_contains_false_inv used out j hb
      match hpush with
      | .mk (run := run) (left := l_w) (right := r_w) (sack1 := a1) (used1 := a2)
          (read_run := hrun) (wire_start := hl_w) (wire_end := hr_w)
          (update_sack := ha1) (update_used := ha2) =>
        have ⟨_, ha1val⟩ := array_update_ok opts.sack a1 out { left := l_w, right := r_w } ha1
        have hruns1 : SackRuns rows.val len.val a1.val (out.val + 1) := by
          rw [ha1val]
          exact sackRuns_set hruns (by have := opts.sack.property; omega) hj_lt
            (slice_index_get rows j run hrun).2 (wire_val hl_w) (wire_val hr_w)
        have ⟨_, ha2val⟩ := array_update_ok used a2 out j ha2
        have hout2v : out1.val = out.val + 1 := add_ok out 1#usize out1 hout2
        have hlt' : ∀ p < out1.val, ∀ v, a2.val[p]? = some v → v.val < len.val := by
          intro p hp v hv
          rw [ha2val] at hv
          by_cases hpeq : p = out.val
          · subst hpeq
            rw [List.getElem?_set_self (by have := used.property; omega)] at hv
            cases hv; exact hj_lt
          · rw [List.getElem?_set_ne (Ne.symm hpeq)] at hv
            exact hused_lt p (by omega) v hv
        have hdist' : ∀ p q, p < out1.val → q < out1.val → p ≠ q →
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
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by omega) hlt' hdist' (by rw [hout2v]; exact hruns1)
        refine ⟨by omega, h2, h3, h4, fun hge1 => ?_, h6⟩
        have h0 : a1.val[0]? = opts.sack.val[0]? := by
          rw [ha1val, List.getElem?_set_ne (by omega)]
        exact (h5 (by omega)).trans h0

private theorem fill_sack_rest_aux
    (rows : Slice assemble.Run)
    (max_blocks len : Usize)
    (st0 st1 : fictionet_proto_tcp.segment.Summary × Array Usize 4#usize × Usize)
    (i : Usize)
    (hfold : Loop.LoopFold len (TcpEffect.FillSackRestStep max_blocks rows) i st0 st1) :
    let (opts0, used0, out0) := st0
    let (opts', _used', out') := st1
    max_blocks.val ≤ 4 →
    out0.val ≤ max_blocks.val →
    (∀ p < out0.val, ∀ v, used0.val[p]? = some v → v.val < len.val) →
    (∀ p q, p < out0.val → q < out0.val → p ≠ q →
      ∀ vp vq, used0.val[p]? = some vp → used0.val[q]? = some vq → vp.val ≠ vq.val) →
    SackRuns rows.val len.val opts0.sack.val out0.val →
    out0.val ≤ out'.val ∧ out'.val ≤ max_blocks.val ∧ out'.val ≤ len.val ∧
    (1 ≤ out0.val → opts'.sack.val[0]? = opts0.sack.val[0]?) ∧
    SackRuns rows.val len.val opts'.sack.val out'.val := by
  induction hfold with
  | @done _ acc _ =>
    rcases acc with ⟨opts, used, out⟩
    intro hmax4 hout_le hused_lt hused_dist hruns
    exact ⟨Nat.le_refl _, hout_le, used_distinct_le_len used out len (by omega) hused_lt hused_dist,
      fun _ => rfl, hruns⟩
  | @step j _ acc _ _ hj_lt st _ _ ih =>
    rcases acc with ⟨opts, used, out⟩
    intro hmax4 hout_le_0 hused_lt_0 hused_dist_0 hruns_0
    have hout_le : out.val ≤ max_blocks.val := hout_le_0
    have hused_lt : ∀ p < out.val, ∀ v, used.val[p]? = some v → v.val < len.val := hused_lt_0
    have hused_dist : ∀ p q, p < out.val → q < out.val → p ≠ q →
        ∀ vp vq, used.val[p]? = some vp → used.val[q]? = some vq → vp.val ≠ vq.val := hused_dist_0
    have hruns : SackRuns rows.val len.val opts.sack.val out.val := hruns_0
    match st with
    | .full .. => exact ih hmax4 hout_le hused_lt hused_dist hruns
    | .skip .. => exact ih hmax4 hout_le hused_lt hused_dist hruns
    | .add (out1 := out1) (fresh := hfresh) (push := hpush) (inc_out := hout2) .. =>
      have hb : output.used_contains used out j = ok false := by
        rw [TcpEffect.used_contains_eq, hfresh]
      have hnot_in := used_contains_false_inv used out j hb
      match hpush with
      | .mk (run := run) (left := l_w) (right := r_w) (sack1 := a1) (used1 := a2)
          (read_run := hrun) (wire_start := hl_w) (wire_end := hr_w)
          (update_sack := ha1) (update_used := ha2) =>
        have ⟨_, ha1val⟩ := array_update_ok opts.sack a1 out { left := l_w, right := r_w } ha1
        have hruns1 : SackRuns rows.val len.val a1.val (out.val + 1) := by
          rw [ha1val]
          exact sackRuns_set hruns (by have := opts.sack.property; omega) hj_lt
            (slice_index_get rows j run hrun).2 (wire_val hl_w) (wire_val hr_w)
        have ⟨_, ha2val⟩ := array_update_ok used a2 out j ha2
        have hout2v : out1.val = out.val + 1 := add_ok out 1#usize out1 hout2
        have hlt' : ∀ p < out1.val, ∀ v, a2.val[p]? = some v → v.val < len.val := by
          intro p hp v hv
          rw [ha2val] at hv
          by_cases hpeq : p = out.val
          · subst hpeq
            rw [List.getElem?_set_self (by have := used.property; omega)] at hv
            cases hv; exact hj_lt
          · rw [List.getElem?_set_ne (Ne.symm hpeq)] at hv
            exact hused_lt p (by omega) v hv
        have hdist' : ∀ p q, p < out1.val → q < out1.val → p ≠ q →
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
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih hmax4 (by omega) hlt' hdist' (by rw [hout2v]; exact hruns1)
        refine ⟨by omega, h2, h3, fun hge1 => ?_, h5⟩
        have h0 : a1.val[0]? = opts.sack.val[0]? := by
          rw [ha1val, List.getElem?_set_ne (by omega)]
        exact (h4 (by omega)).trans h0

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
  have hmax_ne0 : max_blocks ≠ 0#usize := by
    intro h0; subst h0; simp at hmax_pos
  have hcast : ∀ v : Usize, v.val ≤ 4 → (UScalar.cast .U8 v).val = v.val := fun v hv => by
    have hc : (UScalar.cast .U8 v).val = v.val % 2 ^ 8 := by
      simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]; rfl
    rw [hc]; exact Nat.mod_eq_of_lt (by omega)
  have hfirst_val : (TcpEffect.fillSackFirst c).val =
      if c.incarnation.recv_cold.early_last.val < c.early.len.val
      then c.incarnation.recv_cold.early_last.val else 0 := by
    unfold TcpEffect.fillSackFirst
    split
    · rename_i hlt; have hltv : c.incarnation.recv_cold.early_last.val < c.early.len.val := hlt
      simp only [hltv, ↓reduceIte]
    · rename_i hge; have hgev : ¬ (c.incarnation.recv_cold.early_last.val < c.early.len.val) := hge
      simp only [hgev, ↓reduceIte]; rfl
  match (TcpEffect.fill_sack_effect iR iM eR eM c opts max_blocks opts').mp h with
  | .zero (cap_zero := h0) => exact absurd h0 hmax_ne0
  | .fill (rows := rows) (options2 := opts2) (options3 := opts3)
      (used2 := used2) (used3 := used3) (out2 := out1) (out3 := out2)
      (rows_ok := hrows) (first_run := hinit) (recent_run := hloop0) (rest_run := hloop1) .. =>
    rw [lw.as_ref] at hrows
    have hrows_eq := ok_inj hrows
    subst hrows_eq
    match hinit with
    | .none (out_of_bounds := hle0) =>
      have hlen0 : c.early.len.val = 0 := by
        rw [hfirst_val] at hle0
        split at hle0 <;> omega
      obtain ⟨_, hout1_le, hlt1, hdist1, _, hruns1⟩ := fill_sack_recent_aux
        c.incarnation.recv_cold.sack_recent (lw.view c.early.rows)
        c.incarnation.recv_cold.sack_recent_len max_blocks c.early.len
        (opts, Array.repeat 4#usize c.early.len, 0#usize) (opts2, used2, out1) 0#usize
        hloop0 (by simp) (fun p hp => by simp at hp) (fun p _ hp => by simp at hp)
        (fun k hk => by simp at hk)
      obtain ⟨_, hout2_le, hout2_len, _, hruns2⟩ := fill_sack_rest_aux
        (lw.view c.early.rows) max_blocks c.early.len
        (opts2, used2, out1) (opts3, used3, out2) 0#usize
        hloop1 hmax_le hout1_le hlt1 hdist1 hruns1
      dsimp only
      rw [hcast out2 (by omega)]
      exact ⟨hout2_le, hout2_len, fun hpos => by omega, hruns2⟩
    | .some (in_bounds := hfirst_lt) (push := hpush0) .. =>
      match hpush0 with
      | .mk (run := r0) (left := w0) (right := w1) (sack1 := a0) (used1 := u0)
          (read_run := hr0) (wire_start := hw0) (wire_end := hw1)
          (update_sack := ha0) (update_used := hu0) =>
        have hr0eq := row_of_get (slice_index_get (lw.view c.early.rows) (TcpEffect.fillSackFirst c) r0 hr0).2
        have hw0v := wire_val hw0
        have hw1v := wire_val hw1
        have ⟨_, ha0val⟩ := array_update_ok opts.sack a0 0#usize { left := w0, right := w1 } ha0
        have ⟨_, hu0val⟩ := array_update_ok (Array.repeat 4#usize c.early.len) u0 0#usize (TcpEffect.fillSackFirst c) hu0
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
            hfirst_lt (slice_index_get (lw.view c.early.rows) (TcpEffect.fillSackFirst c) r0 hr0).2 hw0v hw1v
        obtain ⟨hout1_ge, hout1_le, hlt1, hdist1, hsack0_0, hruns1⟩ := fill_sack_recent_aux
          c.incarnation.recv_cold.sack_recent (lw.view c.early.rows)
          c.incarnation.recv_cold.sack_recent_len max_blocks c.early.len
          ({ opts with sack := a0 }, u0, 1#usize) (opts2, used2, out1) 0#usize
          hloop0 (by change 1 ≤ max_blocks.val; omega) hu0_lt hu0_dist hruns0
        obtain ⟨hout2_ge, hout2_le, hout2_len, hsack0_1, hruns2⟩ := fill_sack_rest_aux
          (lw.view c.early.rows) max_blocks c.early.len
          (opts2, used2, out1) (opts3, used3, out2) 0#usize
          hloop1 hmax_le hout1_le hlt1 hdist1 hruns1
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
  cases (TcpEffect.arrive_text_effect iR iM eR eM c seg bytes c').mp h with
  | @run _ _ _ _ c1 c2 c3 _ _ _ _ urgent text finStep limit =>
  have h1 : c1.incarnation.ecn = c.incarnation.ecn ∧ c1.reopen = c.reopen := by
    cases urgent with
    | noted _ _ _ note => exact note_urgent_ecn_eq iR iM eR eM _ c1 _ _ note
    | kept => exact ⟨rfl, rfl⟩
  have h2 : c2.incarnation.ecn = c1.incarnation.ecn ∧ c2.reopen.from_tw = c1.reopen.from_tw := by
    cases text with
    | taken _ _ _ _ take => exact take_text_ecn_eq iR iM eR eM c1 c2 _ _ _ _ take
    | shut | atNext | away | ignored => exact ⟨rfl, rfl⟩
  have h3 : c3.incarnation.ecn = c2.incarnation.ecn ∧ c3.reopen.from_tw = c2.reopen.from_tw := by
    cases finStep with
    | arrived _ _ _ arrive => exact arrive_fin_ecn_eq iR iM eR eM c2 c3 arrive
    | acked | kept => exact ⟨rfl, rfl⟩
    | held _ _ _ _ hold =>
      obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hold
      exact ⟨rfl, rfl⟩
  have hftw : c3.reopen.from_tw = false := by rw [h3.2, h2.2, h1.2, hno_tw]
  cases limit with
  | reset _ h =>
    unfold arrive.Conn.reset at h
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
  | below => rw [h3.1, h2.1, h1.1]

end TcpLayerSackEcn
