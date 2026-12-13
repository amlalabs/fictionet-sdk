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
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Arrive.NoteTimestamp
import TcpLayer.Effect.Assemble.PruneBelow
import TcpLayer.Effect.Assemble.Remove
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Effect.Tcp.TransportNetwork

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

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem sub_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

/-- Row `i` of a list of rows of a run table; a place past the list reads as
the empty run. A local notation, so no theorem signature mentions a
package-local definition (required by `#rfc_acceptance`). -/
local notation "row⟦" l ", " i "⟧" =>
  (Option.getD (l[i]?) ({ start := 0#u64, «end» := 0#u64 } : assemble.Run))

private theorem slice_index_ok {α : Type} [Inhabited α]
    (s : Slice α) (i : Usize) (v : α)
    (h : Slice.index_usize s i = ok v) :
    i.val < s.val.length ∧ v = s.val[i.val]! := by
  unfold Slice.index_usize at h
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok v at h
  by_cases hi : i.val < s.val.length
  · rw [List.getElem?_eq_getElem hi] at h
    have hv := ok_inj h
    refine ⟨hi, ?_⟩
    rw [← hv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h fail_not_ok

private theorem slice_update_ok {α : Type}
    (s s' : Slice α) (i : Usize) (x : α)
    (h : Slice.update s i x = ok s') :
    i.val < s.val.length ∧ s'.val = s.val.set i.val x := by
  unfold Slice.update at h
  by_cases hi : i.val < s.val.length
  · rw [List.getElem?_eq_getElem hi] at h
    have hs := ok_inj h
    refine ⟨hi, ?_⟩
    subst hs
    exact Slice.from_val _ _
  · rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h fail_not_ok

private theorem row_set_self (l : List assemble.Run) (i : Nat) (x : assemble.Run)
    (hi : i < l.length) : row⟦l.set i x, i⟧ = x := by
  rw [List.getElem?_set_self hi]; rfl

private theorem row_set_ne (l : List assemble.Run) (i j : Nat) (x : assemble.Run)
    (hne : i ≠ j) : row⟦l.set i x, j⟧ = row⟦l, j⟧ := by
  rw [List.getElem?_set_ne hne]

/-! ## 1. `early_prune_below_spec` (RFC 2018 / RFC 6675) -/

private theorem prune_below_loop_aux
    (rows : Slice assemble.Run) (len : Usize) (ack : U64) (p out : Usize × U64)
    (hrun : TcpEffect.PruneBelowLoopRun rows len ack p out) :
    p.1.val ≤ len.val →
    (∀ m, m < p.1.val → (row⟦rows.val, m⟧.start).val ≤ ack.val) →
    p.1.val ≤ out.1.val ∧ out.1.val ≤ len.val ∧
    (∀ m, m < out.1.val → (row⟦rows.val, m⟧.start).val ≤ ack.val) ∧
    (out.1.val < len.val → ack.val < (row⟦rows.val, out.1.val⟧.start).val) := by
  induction hrun with
  | done stop =>
    intro hdrop hprev
    cases stop with
    | @past drop _ hge =>
      dsimp only at hdrop hprev ⊢
      have hgev : ¬ (drop.val < len.val) := hge
      exact ⟨Nat.le_refl _, hdrop, hprev, fun hlt => by omega⟩
    | @above drop _ r _ hr hgt =>
      dsimp only at hdrop hprev ⊢
      have hreq := row_of_get (slice_index_get rows drop r hr).2
      have hgtv : ack.val < r.start.val := by
        have : ¬ (r.start.val ≤ ack.val) := hgt; omega
      exact ⟨Nat.le_refl _, hdrop, hprev, fun _ => by rw [hreq]; exact hgtv⟩
  | step next _ ih =>
    intro hdrop hprev
    cases next with
    | @mk drop drop1 _ r hlt hr hle hdrop1 =>
      dsimp only at hdrop hprev ih ⊢
      have hltv : drop.val < len.val := hlt
      have hreq := row_of_get (slice_index_get rows drop r hr).2
      have hlev : r.start.val ≤ ack.val := hle
      have hd1v : drop1.val = drop.val + 1 := add_ok drop 1#usize drop1 hdrop1
      have hprev' : ∀ m, m < drop1.val → (row⟦rows.val, m⟧.start).val ≤ ack.val := by
        intro m hm
        by_cases hmd : m < drop.val
        · exact hprev m hmd
        · have hmeq : m = drop.val := by omega
          rw [hmeq, hreq]; exact hlev
      obtain ⟨hle1, hle2, hall, hgt⟩ := ih (by omega) hprev'
      exact ⟨by omega, hle2, hall, hgt⟩

private theorem remove_loop_aux
    (len count : Usize) (p : Slice assemble.Run × Usize) (rows' : Slice assemble.Run)
    (hrun : Loop.LoopWhile (TcpEffect.RemoveShiftStep len count)
      (TcpEffect.RemoveShiftDone len count) p rows') :
    (∀ j, j < p.2.val → row⟦rows'.val, j⟧ = row⟦p.1.val, j⟧) ∧
    (∀ j, p.2.val ≤ j → j + count.val < len.val →
      row⟦rows'.val, j⟧ = row⟦p.1.val, j + count.val⟧) := by
  induction hrun with
  | done stop =>
    cases stop with
    | @mk _ k idx hidx hge =>
      dsimp only
      have hidxv := add_ok k count idx hidx
      have hgev : ¬ (idx.val < len.val) := hge
      exact ⟨fun _ _ => rfl, fun j hj hlt => by omega⟩
  | step next _ ih =>
    cases next with
    | @mk rows s k idx k1 r hidx _ hr hs hk1 =>
      dsimp only at ih ⊢
      have hidxv := add_ok k count idx hidx
      have hreq := row_of_get (slice_index_get rows idx r hr).2
      have ⟨hk_lt, hsval⟩ := slice_update_ok rows s k r hs
      have hk1v : k1.val = k.val + 1 := add_ok k 1#usize k1 hk1
      obtain ⟨hlow, hhigh⟩ := ih
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj1 : j < k1.val := by omega
        rw [hlow j hj1, hsval, row_set_ne _ _ _ _ (by omega)]
      · intro j hj hjlt
        by_cases hjk : j = k.val
        · subst hjk
          have hj1 : k.val < k1.val := by omega
          rw [hlow k.val hj1, hsval, row_set_self _ _ _ hk_lt, ← hidxv]
          exact hreq.symm
        · have hj1 : k1.val ≤ j := by omega
          rw [hhigh j hj1 hjlt, hsval, row_set_ne _ _ _ _ (by omega)]

private theorem remove_spec
    (rows rows' : Slice assemble.Run) (len i count left : Usize)
    (h : assemble.remove rows len i count = ok (left, rows')) :
    left.val = len.val - count.val ∧
    (∀ j, j < i.val → row⟦rows'.val, j⟧ = row⟦rows.val, j⟧) ∧
    (∀ j, i.val ≤ j → j + count.val < len.val →
      row⟦rows'.val, j⟧ = row⟦rows.val, j + count.val⟧) := by
  match (TcpEffect.remove_effect rows len i count (left, rows')).mp h with
  | .zero (isZero := hz) =>
    have hzv : count.val = 0 := by simp [hz]
    exact ⟨by omega, fun _ _ => rfl, fun j _ _ => by simp [hzv]⟩
  | .shifted (nonZero := _) (shift := hloop) (sub := hlen1) =>
    obtain ⟨hlow, hhigh⟩ := remove_loop_aux len count (rows, i) rows' hloop
    dsimp only at hlow hhigh
    exact ⟨(sub_ok len count left hlen1).2, hlow, hhigh⟩

/-- RFC 2018 / RFC 6675, RFC 2883: `assemble.prune_below rows len una`, over the
`len` runs of `rows`, drops every SACKed range that starts at or below `una` (a
range below the cumulative ACK marks nothing past it) and keeps the rest as they
were, in order, so every surviving range lies strictly above `una`. It answers the
count `left` of the runs that stay, the end `cut` of a dropped range that ends
past `una` (or 0), and the rows `rows'` holding the runs that stay. -/
theorem early_prune_below_spec
    (rows rows' : Slice assemble.Run) (len left : Usize) (una cut : U64)
    (hvalid : ∀ i, i < len.val →
      (row⟦rows.val, i⟧.start).val < (row⟦rows.val, i⟧.end).val)
    (hsorted : ∀ i j, i < j → j < len.val →
      (row⟦rows.val, i⟧.end).val ≤ (row⟦rows.val, j⟧.start).val)
    (h : assemble.prune_below rows len una = ok ((left, cut), rows')) :
    left.val ≤ len.val ∧
    (∀ i, i < left.val →
      una.val < (row⟦rows'.val, i⟧.start).val ∧
      (row⟦rows'.val, i⟧.start).val < (row⟦rows'.val, i⟧.end).val ∧
      row⟦rows'.val, i⟧ = row⟦rows.val, i + (len.val - left.val)⟧) ∧
    (∀ i j, i < j → j < left.val →
      (row⟦rows'.val, i⟧.end).val ≤ (row⟦rows'.val, j⟧.start).val) := by
  match (TcpEffect.prune_below_effect rows len una ((left, cut), rows')).mp h with
  | .mk (drop := drop) (loop := hloop) (removed := hrem) =>
    obtain ⟨-, hdrop_le, -, hdrop_gt⟩ :=
      prune_below_loop_aux rows len una (0#usize, 0#u64) (drop, cut) hloop
        (by simp) (fun m hm => by dsimp only at hm; simp at hm)
    dsimp only at hdrop_le hdrop_gt
    obtain ⟨hleft1, -, hs1⟩ := remove_spec rows rows' len 0#usize drop left hrem
    have hs1' : ∀ i, i + drop.val < len.val →
        row⟦rows'.val, i⟧ = row⟦rows.val, i + drop.val⟧ :=
      fun i hi => hs1 i (by simp) hi
    have hdiff : len.val - left.val = drop.val := by omega
    refine ⟨by omega, fun i hi => ?_, fun i j hij hj => ?_⟩
    · have hidrop : i + drop.val < len.val := by omega
      rw [hdiff, hs1' i hidrop]
      have hv := hvalid (i + drop.val) hidrop
      have h0 := hdrop_gt (by omega)
      refine ⟨?_, hv, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0; simpa using h0
      · have hord := hsorted drop.val (i + drop.val) (by omega) hidrop
        have hv0 := hvalid drop.val (by omega)
        omega
    · rw [hs1' i (by omega), hs1' j (by omega)]
      exact hsorted (i + drop.val) (j + drop.val) (by omega) (by omega)

/-! ## 2. `early_first_hole_spec` (RFC 6675) -/

private theorem first_hole_loop_aux
    (rows : Slice assemble.Run) (len : Usize) (una max_seq : U64)
    (p : U64 × Usize) (out : U64 × U64)
    (hrun : TcpEffect.FirstHoleLoopRun rows len max_seq p out) :
    una.val ≤ p.1.val →
    p.1.val < max_seq.val →
    (∀ m, m < p.2.val → (row⟦rows.val, m⟧.end).val ≤ p.1.val) →
    una.val ≤ out.1.val ∧ out.1.val ≤ out.2.val ∧ out.2.val ≤ max_seq.val ∧
    ((∀ a, a < len.val → (row⟦rows.val, a⟧.start).val ≤ (row⟦rows.val, a⟧.end).val) →
     (∀ a b, a < b → b < len.val →
       (row⟦rows.val, a⟧.end).val ≤ (row⟦rows.val, b⟧.start).val) →
     out.1.val < out.2.val →
     ∀ k, k < len.val →
       (row⟦rows.val, k⟧.end).val ≤ out.1.val ∨ out.2.val ≤ (row⟦rows.val, k⟧.start).val) := by
  induction hrun with
  | done stop =>
    intro huna hcur hprev
    cases stop with
    | @past cur i hge =>
      dsimp only at huna hcur hprev ⊢
      have hgev : len.val ≤ i.val := by
        have : ¬ (i.val < len.val) := hge; omega
      refine ⟨huna, by omega, Nat.le_refl _, ?_⟩
      intro _ _ _ k hk
      exact Or.inl (hprev k (by omega))
    | @gap cur e1 i run hlt hrun _ hgt_s he1 =>
      dsimp only at huna hcur hprev ⊢
      have hltv : i.val < len.val := hlt
      have hreq := row_of_get (slice_index_get rows i run hrun).2
      have hgt_sv : cur.val < run.start.val := hgt_s
      have he1v := TcpEffect.min64_val he1
      refine ⟨huna, by omega, by omega, ?_⟩
      intro hvalid hsorted _ k hk
      by_cases hki : k < i.val
      · exact Or.inl (hprev k hki)
      · by_cases hkeq : k = i.val
        · subst hkeq; exact Or.inr (by rw [hreq]; omega)
        · have h1 := hvalid i.val hltv
          have h2 := hsorted i.val k (by omega) hk
          rw [hreq] at h1 h2
          exact Or.inr (by omega)
    | covered =>
      dsimp only at huna hcur hprev ⊢
      refine ⟨by omega, Nat.le_refl _, Nat.le_refl _, ?_⟩
      intro _ _ hlt_hh; omega
  | step next _ ih =>
    intro huna hcur hprev
    cases next with
    | @skip cur i i2 run _ hrun hle hi2 =>
      dsimp only at huna hcur hprev ih
      have hreq := row_of_get (slice_index_get rows i run hrun).2
      have hlev : run.end.val ≤ cur.val := hle
      have hi2v : i2.val = i.val + 1 := add_ok i 1#usize i2 hi2
      have hprev' : ∀ m, m < i2.val → (row⟦rows.val, m⟧.end).val ≤ cur.val := by
        intro m hm
        by_cases hmi : m < i.val
        · exact hprev m hmi
        · have hmeq : m = i.val := by omega
          rw [hmeq, hreq]; exact hlev
      exact ih huna hcur hprev'
    | @advance cur i i3 run _ hrun hgt _ hlt_m hi3 =>
      dsimp only at huna hcur hprev ih
      have hreq := row_of_get (slice_index_get rows i run hrun).2
      have hgtv : cur.val < run.end.val := by
        have : ¬ (run.end.val ≤ cur.val) := hgt; omega
      have hlt_mv : run.end.val < max_seq.val := by
        have : ¬ (max_seq.val ≤ run.end.val) := hlt_m; omega
      have hi3v : i3.val = i.val + 1 := add_ok i 1#usize i3 hi3
      have hprev' : ∀ m, m < i3.val → (row⟦rows.val, m⟧.end).val ≤ run.end.val := by
        intro m hm
        by_cases hmi : m < i.val
        · have := hprev m hmi; omega
        · have hmeq : m = i.val := by omega
          rw [hmeq, hreq]
      exact ih (by omega) hlt_mv hprev'

/-- RFC 6675: `assemble.first_hole rows len una max_seq`, over the `len` runs
of `rows`, returns `(h_start, h_end)` within `[una, max_seq]` (when
`una ≤ max_seq`), and whenever the runs are valid and sorted and
`h_start < h_end`, the entire hole `[h_start, h_end)` is disjoint from every
SACKed run (in particular `h_start` is not strictly covered by any run starting
at or below `una`). -/
theorem early_first_hole_spec
    (rows : Slice assemble.Run) (len : Usize) (una max_seq h_start h_end : U64)
    (hle : una.val ≤ max_seq.val)
    (h : assemble.first_hole rows len una max_seq = ok (h_start, h_end)) :
    una.val ≤ h_start.val ∧ h_start.val ≤ h_end.val ∧ h_end.val ≤ max_seq.val ∧
    ((∀ i, i < len.val → (row⟦rows.val, i⟧.start).val ≤ (row⟦rows.val, i⟧.end).val) →
     (∀ i j, i < j → j < len.val →
       (row⟦rows.val, i⟧.end).val ≤ (row⟦rows.val, j⟧.start).val) →
     h_start.val < h_end.val →
     ∀ k, k < len.val →
       (row⟦rows.val, k⟧.end).val ≤ h_start.val ∨ h_end.val ≤ (row⟦rows.val, k⟧.start).val) := by
  match (TcpEffect.first_hole_effect rows len una max_seq (h_start, h_end)).mp h with
  | .empty (ge := _) =>
    refine ⟨Nat.le_refl _, Nat.le_refl _, hle, ?_⟩
    intro _ _ hlt; omega
  | .scan (lt := hlt) (loop := hloop) =>
    have hltv : una.val < max_seq.val := by
      have : ¬ (max_seq.val ≤ una.val) := hlt; omega
    have hspec := first_hole_loop_aux rows len una max_seq (una, 0#usize) (h_start, h_end) hloop
      (Nat.le_refl _) hltv (fun m hm => by dsimp only at hm; simp at hm)
    dsimp only at hspec
    exact hspec

/-! ## 8. `ce_of_spec` (RFC 3168 §5) -/

private theorem u8_shr4_val (x y : U8) (h : x >>> 4#i32 = ok y) :
    y.val = x.val / 16 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec x 4#i32 (by decide) (by decide))
  rw [hz] at h
  rw [← ok_inj h, hzv, Nat.shiftRight_eq_div_pow]
  rfl

private theorem u8_and15_shl4_val (x y : U8) (h : (x &&& 15#u8) <<< 4#i32 = ok y) :
    y.val = (x.val % 16) * 16 := by
  obtain ⟨z, hz, hzv, -⟩ :=
    ok_of_spec (UScalar.ShiftLeft_IScalar_spec (x &&& 15#u8) 4#i32 (UScalar.size .U8) (by decide) (by decide) rfl)
  rw [hz] at h
  have ha : (x &&& 15#u8).val = x.val % 16 := by
    rw [UScalar.val_and]
    have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := by decide
    rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  rw [← ok_inj h, hzv, Nat.shiftLeft_eq, ha]
  have hlt : (x.val % 16) * 2 ^ 4 < 2 ^ 8 := by omega
  have hsize : UScalar.size .U8 = 2 ^ 8 := by simp [UScalar.size, U8.size, U8.numBits]
  rw [hsize]
  exact Nat.mod_eq_of_lt hlt

private theorem u8_and3_val (x : U8) : (x &&& 3#u8).val = x.val % 4 := by
  rw [UScalar.val_and]
  have h3 : (3#u8 : U8).val = 2 ^ 2 - 1 := by decide
  rw [h3, Nat.and_two_pow_sub_one_eq_mod]

private theorem u8_disjoint_or_val (a b : U8) (ha : a.val % 16 = 0) (hb : b.val < 16) :
    (a ||| b).val = a.val + b.val := by
  rw [UScalar.val_or]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  have ha_eq : a.val = (a.val / 16) * 16 := by omega
  by_cases hk : k < 4
  · have hpow : 16 = 2 ^ k * 2 ^ (4 - k) := by
      rw [← Nat.pow_add, show k + (4 - k) = 4 by omega]
    have h2 : 2 ^ (4 - k) = 2 * 2 ^ (3 - k) := by
      have : 4 - k = (3 - k) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have ha_mul : a.val = 2 ^ k * (2 * ((a.val / 16) * 2 ^ (3 - k))) := by
      calc a.val = (a.val / 16) * 16 := ha_eq
        _ = (a.val / 16) * (2 ^ k * (2 * 2 ^ (3 - k))) := by rw [hpow, h2]
        _ = 2 ^ k * (2 * ((a.val / 16) * 2 ^ (3 - k))) := by ring_nf
    have hat : a.val.testBit k = false := by
      have hdiv : a.val / 2 ^ k % 2 = 0 := by
        rw [ha_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
        exact Nat.mul_mod_right 2 _
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have hsum : (a.val + b.val) / 2 ^ k % 2 = b.val / 2 ^ k % 2 := by
      rw [ha_mul, Nat.mul_add_div (Nat.two_pow_pos k), Nat.mul_add_mod]
    rw [hat, Bool.false_or]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hsum]
  · have hbt : b.val.testBit k = false := by
      apply Nat.testBit_lt_two_pow
      have hle : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsum : (a.val + b.val) / 2 ^ k = a.val / 2 ^ k := by
      have hpow : 2 ^ k = 16 * 2 ^ (k - 4) := by
        have h4 : k = 4 + (k - 4) := by omega
        conv_lhs => rw [h4]
        rw [Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [hbt, Bool.or_false]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hsum]

/-- RFC 3168 §5: `ce_of network d` returns `true` iff the IP header in `d.packet` has
at least 2 octets and carries the ECN Congestion Experienced codepoint `0b11`
(`3`) in IPv6's Traffic Class field (for `Network.V6`) or IPv4's TOS octet
(byte 1, for `Network.V4`). -/
theorem ce_of_spec
    (network : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (b : Bool)
    (h : TcpEffect.dgCe d = b) :
    b = true ↔
      (2 ≤ d.packet.val.length ∧
       match (generalizing := false) network with
       | .V6 _ _ =>
         (((d.packet.val[0]!).val % 16) * 16 + (d.packet.val[1]!).val / 16) % 4 = 3
       | .V4 _ _ =>
         (d.packet.val[1]!).val % 4 = 3) := by
  cases network with
  | V4 _ _ =>
    simp only [TcpEffect.ce_of_eq] at h
    split at h
    · rename_i hlt
      have hltv : d.packet.val.length < 2 := hlt
      have hb := ok_inj h
      rw [← hb]
      simp only [Bool.false_eq_true, false_iff]
      omega
    · rename_i hge
      have hgev : 2 ≤ d.packet.val.length := by
        have : ¬ (d.packet.val.length < 2) := hge; omega
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      have ⟨_, hb1eq⟩ := slice_index_ok d.packet 1#usize b1 hb1
      change b1 = d.packet.val[1]! at hb1eq
      simp only [lift, bind_ok] at h
      have hb := ok_inj h
      rw [← hb]
      simp only [hgev, true_and, decide_eq_true_eq]
      constructor
      · intro heq
        have hv : (b1 &&& 3#u8).val = 3 := by rw [heq]; rfl
        rw [u8_and3_val, hb1eq] at hv
        exact hv
      · intro hmod
        apply UScalar.eq_of_val_eq
        rw [u8_and3_val, hb1eq]
        exact hmod
  | V6 _ _ =>
    simp only [TcpEffect.ce_of_eq] at h
    split at h
    · rename_i hlt
      have hltv : d.packet.val.length < 2 := hlt
      have hb := ok_inj h
      rw [← hb]
      simp only [Bool.false_eq_true, false_iff]
      omega
    · rename_i hge
      have hgev : 2 ≤ d.packet.val.length := by
        have : ¬ (d.packet.val.length < 2) := hge; omega
      obtain ⟨b0, hb0, h⟩ := bind_ok_inv h
      have ⟨_, hb0eq⟩ := slice_index_ok d.packet 0#usize b0 hb0
      change b0 = d.packet.val[0]! at hb0eq
      simp only [lift, bind_ok] at h
      obtain ⟨hi, hhi, h⟩ := bind_ok_inv h
      have hhiv := u8_and15_shl4_val b0 hi hhi
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      have ⟨_, hb1eq⟩ := slice_index_ok d.packet 1#usize b1 hb1
      change b1 = d.packet.val[1]! at hb1eq
      obtain ⟨lo, hlo, h⟩ := bind_ok_inv h
      have hlov := u8_shr4_val b1 lo hlo
      have hb := ok_inj h
      have htos_val : (hi ||| lo).val = (b0.val % 16) * 16 + b1.val / 16 := by
        have hlt16 : lo.val < 16 := by have : b1.val < 2 ^ 8 := b1.hBounds; rw [hlov]; omega
        rw [u8_disjoint_or_val hi lo (by rw [hhiv]; omega) hlt16, hhiv, hlov]
      rw [← hb]
      simp only [hgev, true_and, decide_eq_true_eq]
      constructor
      · intro heq
        have hv : ((hi ||| lo) &&& 3#u8).val = 3 := by rw [heq]; rfl
        rw [u8_and3_val, htos_val, hb0eq, hb1eq] at hv
        exact hv
      · intro hmod
        apply UScalar.eq_of_val_eq
        rw [u8_and3_val, htos_val, hb0eq, hb1eq]
        exact hmod

/-! ## 9. `ecn_syn_flags_rfc` (RFC 3168 §§6.1.1–6.1.2) -/

theorem u8_and_bit_ne_zero (f m : U8) (k : Nat) (hm : m.val = 2 ^ k) :
    (f &&& m != 0#u8) = f.val.testBit k := by
  by_cases h0 : f &&& m = 0#u8
  · have hv : (f &&& m).val = 0 := by rw [h0]; rfl
    rw [UScalar.val_and, hm, Nat.and_two_pow] at hv
    simp only [h0, bne_self_eq_false]
    cases hb : f.val.testBit k
    · rfl
    · simp [hb] at hv
  · have hv : (f &&& m).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    rw [UScalar.val_and, hm, Nat.and_two_pow] at hv
    have hbne : (f &&& m != 0#u8) = true := by simp [h0]
    rw [hbne]
    cases hb : f.val.testBit k
    · simp [hb] at hv
    · rfl

theorem u8_and_bit_eq_zero (f m : U8) (k : Nat) (hm : m.val = 2 ^ k) :
    decide (f &&& m = 0#u8) = !f.val.testBit k := by
  have h := u8_and_bit_ne_zero f m k hm
  cases htb : f.val.testBit k <;> rw [htb] at h
  · have : f &&& m = 0#u8 := by simpa using h
    simp [this]
  · have : f &&& m ≠ 0#u8 := by simpa using h
    simp [this]

theorem testBit_or_u8 (a b : U8) (k : Nat) :
    (a ||| b).val.testBit k = (a.val.testBit k || b.val.testBit k) := by
  rw [UScalar.val_or, Nat.testBit_or]

theorem flags_ofNat_syn (x : U8) : (TcpProtoSpec.Flags.ofNat x.val).syn = x.val.testBit 1 := rfl
theorem flags_ofNat_ack (x : U8) : (TcpProtoSpec.Flags.ofNat x.val).ack = x.val.testBit 4 := rfl
theorem flags_ofNat_ece (x : U8) : (TcpProtoSpec.Flags.ofNat x.val).ece = x.val.testBit 6 := rfl
theorem flags_ofNat_cwr (x : U8) : (TcpProtoSpec.Flags.ofNat x.val).cwr = x.val.testBit 7 := rfl

theorem urg_preserves_ecn_syn_ack (f : U8) :
    ((f ||| arrive.URG).val.testBit 1 = f.val.testBit 1) ∧
    ((f ||| arrive.URG).val.testBit 4 = f.val.testBit 4) ∧
    ((f ||| arrive.URG).val.testBit 6 = f.val.testBit 6) ∧
    ((f ||| arrive.URG).val.testBit 7 = f.val.testBit 7) := by
  have h1 : arrive.URG.val.testBit 1 = false := by simp [arrive.URG_eq]; decide
  have h4 : arrive.URG.val.testBit 4 = false := by simp [arrive.URG_eq]; decide
  have h6 : arrive.URG.val.testBit 6 = false := by simp [arrive.URG_eq]; decide
  have h7 : arrive.URG.val.testBit 7 = false := by simp [arrive.URG_eq]; decide
  simp only [testBit_or_u8, h1, h4, h6, h7, Bool.or_false, and_self]

theorem heard_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64) (h : alive.Conn.heard iR iM eR eM c now = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.agreed = c.incarnation.agreed ∧ c'.reopen = c.reopen := by
  cases (TcpLayerHeard.heard_effect _ _ _ _ _ _ _).mp h with
  | on _ h => have h1 := arm_idle_ecn_eq iR iM eR eM _ c' h; exact h1
  | off => exact ⟨rfl, rfl, rfl⟩

theorem note_timestamp_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (seg : arrive.Seg) (h : arrive.Conn.note_timestamp iR iM eR eM c seg = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.agreed = c.incarnation.agreed ∧ c'.reopen = c.reopen := by
  cases (TcpEffect.note_timestamp_effect iR iM eR eM c seg c').mp h <;> exact ⟨rfl, rfl, rfl⟩

/-- The SYN-RECEIVED row whose SYN,ACK has not gone is in SYN-RECEIVED with
SND.UNA = SND.MAX. -/
theorem syn_ack_unsent_true
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (h : user.Conn.syn_ack_unsent iR iM eR eM c = ok true) :
    c.incarnation.state = .SynReceived ∧ c.incarnation.send.una = c.incarnation.send.max := by
  simp only [TcpEffect.syn_ack_unsent_eq, TcpEffect.synAckUnsent] at h
  cases hs : c.incarnation.state <;> simp [hs] at h
  exact ⟨rfl, h.2.trans h.1.symm⟩

/-- Taking the options of a crossed segment without SYN leaves the ECN state
as it was. -/
theorem crossing_syn_ack_ecn
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (sg : arrive.Seg)
    (hno_syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM c sg = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn := by
  unfold arrive.Conn.crossing_syn_ack at h
  cases hc : c.incarnation.send_cold.crossing <;>
    simp only [hc, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
  · rw [← ok_inj h]
  · rw [← ok_inj h]
  · have hsyn : arrive.has sg.flags arrive.SYN = ok false := by
      rw [TcpLayerHas.has_eq]
      have hb : (sg.flags &&& arrive.SYN != 0#u8) = sg.flags.val.testBit 1 :=
        u8_and_bit_ne_zero sg.flags arrive.SYN 1 (by simp [arrive.SYN_eq])
      have hbit : sg.flags.val.testBit 1 = false := hno_syn
      rw [hb, hbit]
    rw [hsyn, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ c' h
    rw [hm]

/-- Without the `Arrived` mark, taking a crossed SYN,ACK's options changes
nothing. -/
theorem crossing_syn_ack_unmarked
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg)
    (unmarked : c.incarnation.send_cold.crossing ≠ .Arrived) :
    arrive.Conn.crossing_syn_ack iR iM eR eM c sg = ok c := by
  unfold arrive.Conn.crossing_syn_ack
  cases hc : c.incarnation.send_cold.crossing
  case Arrived => exact absurd hc unmarked
  all_goals
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← hc]

/-- An awaited crossing has its crossing `Awaited`. -/
theorem crossing_awaited_true
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (h : arrive.Conn.crossing_awaited iR iM eR eM c = ok true) :
    c.incarnation.send_cold.crossing = .Awaited := by
  unfold arrive.Conn.crossing_awaited at h
  cases hs : c.incarnation.state <;> cases hc : c.incarnation.send_cold.crossing <;>
    simp [hs, hc] at h ⊢

end TcpLayerSackEcn
