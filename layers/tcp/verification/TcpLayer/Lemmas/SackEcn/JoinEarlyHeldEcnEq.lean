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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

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

/-! # SACK (RFC 2018 / RFC 6675) and ECN (RFC 3168 / RFC 9438) against `rfc/tcp`

Formal verification of Gap 7 in `layers/tcp` directly against `TcpProtoSpec`,
`TcpProtoSpec.Endpoint`, and `TcpProtoSpec.Cubic`:

The run table (`assemble.Runs E`) keeps its rows (`assemble.Run`, a `start`
and an `end`) on storage the caller gives. Each algorithm is a function over the
row slice and the count of runs, proved here with no assumption about the
storage; a theorem about a `Conn` method that reads the table through the
storage takes the storage law `PoolProofs.Lawful` (`base/core/verification/Pool.lean`)
and speaks of the rows the storage shows (`lw.view`). Row `i` of a list of rows
is written `row⟦l, i⟧`.

* `early_prune_below_spec`: `assemble.prune_below` drops every SACKed range
  that starts at or below `SND.UNA` and keeps the rest as they were, so every
  surviving range lies strictly above `SND.UNA` (RFC 2018 / RFC 6675, RFC 2883).
* `early_first_hole_spec`: `assemble.first_hole` returns an interval
  within `[una, max_seq]` that is completely disjoint from every sorted SACKed
  range when non-empty (RFC 6675 selective retransmission).
* `fill_sack_rfc`: `output.Conn.fill_sack` emits at most 3 SACK blocks with
  Timestamps or 4 without, bounded by `recv.early.len`, and places the
  triggering block (`early_last`, or index `0` if out of range) first
  (RFC 2018 §4).
* `plan_resend_sack_rfc`: `output.Conn.plan_first` retransmits at most one
  `send_mss` within `[una, max]`, and with recorded SACK blocks and an unsacked
  hole at or after `max una (min rxt max)`, selectively retransmits from that
  hole (RFC 5681 §3.2, RFC 6582 §3.2, RFC 6675).
* `plan_resend_rfc`: `output.Conn.plan_resend` is `output.Conn.plan_lost` when
  the lost segments are owed (`Resend.Lost`, RFC 6675 §5 step C) and otherwise
  the segment of `output.Conn.plan_first`.
* `retransmit_timeout_clears_sack_rfc`: `output.Conn.retransmit_timeout`
  clears the SACK scoreboard (`sacked.len = 0`) on every RTO
  (RFC 2018 §5.1 / RFC 6675 §5.1 `TimeoutResendOk`), and unless R2 aborts the
  connection, also clears Karn RTT tracking (`karn.active = false`, RFC 6298
  §3), releases any ECN timer hold (`ecn.timer_hold = false`, RFC 3168 §6.1.2),
  resets `send.next` to `una`/`iss`, and marks `cwr_owed` when ECN is on.
* `tx_tos_ecn_rfc`: `conn.Conn.tx_tos` leaves `tos` unchanged when ECN is off,
  preserves the 6-bit Diffserv field when ECN is on, and sets ECT(0) (`0b10`)
  iff the segment carries fresh non-SYN, non-RST data (`text > 0`, no SYN/RST,
  `seq ≥ send.max`), otherwise Not-ECT (`0b00`) (RFC 3168 §6.1.4).
* `handle_ece_rfc`: `arrive.Conn.handle_ece` enforces once-per-window ECN
  reduction (`una < reduced_until → c' = c`), otherwise sets `cwr_owed` and
  `reduced_until = send.max`, holds new data and restarts the retransmit timer
  when `cwnd ≤ mss` (`EceTimerOk`, RFC 3168 §6.1.2), and reduces `cwnd` and
  `ssthresh` via Reno (`TcpProtoSpec.lossThreshold`, RFC 5681 / RFC 3168) or
  CUBIC (`TcpProtoSpec.Cubic.EceDecreaseOk`, RFC 9438 §4.6).
* `ce_of_spec`: `ce_of` returns `true` iff the IPv4 TOS byte (byte 1) or IPv6
  Traffic Class field has ECN codepoint `0b11` (CE, RFC 3168 §5).
* `ecn_syn_flags_rfc`: `output.Conn.outgoing` sets `ECE | CWR` on active SYN
  when ECN is enabled, `ECE` (without `CWR`) on passive SYN-ACK when ECN is
  agreed, `ECE` on ACKs when `ece_owed`, and `CWR` on fresh non-probe data when
  `cwr_owed` (RFC 3168 §§6.1.1–6.1.2). -/

/-! ## Private Result, Scalar, Array, and Conn Helpers -/

private theorem ok_ne_vis {α : Type} (y : α) (e) (k) :
    (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem ok_ne_div {α : Type} (y : α) :
    (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem ok_inj {α : Type} {x y : α}
    (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = Result.ok y) :
    ∃ x, m = Result.ok x ∧ f x = Result.ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok y := h
    rw [bind_vis] at h'
    exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok y := h
    rw [bind_div] at h'
    exact absurd h'.symm (ok_ne_div _)

theorem add_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

private theorem mul_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x * y = ok z) :
    z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  have hm : x * y = UScalar.mul x y := rfl
  rw [← hm, h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem div_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x / y = ok z) :
    y.val ≠ 0 ∧ z.val = x.val / y.val := by
  have hnz : y.val ≠ 0 := by
    intro hz
    have hf : x / y = fail Error.divisionByZero := by
      change UScalar.div x y = fail Error.divisionByZero
      unfold UScalar.div
      have hy0 : y.bv = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
      simp [hy0]
    rw [hf] at h
    exact absurd h fail_not_ok
  obtain ⟨w, hw, hwv⟩ := UScalar.div_spec x hnz
  rw [hw] at h
  exact ⟨hnz, by rw [← ok_inj h, hwv]⟩

theorem sub0_val {a b c : U64} (h : seq.sub0 a b = ok c) :
    c.val = a.val - b.val := by
  unfold seq.sub0 at h
  have hc := ok_inj h
  rw [← hc]
  have ha : a.val < 2 ^ 64 := a.hBounds
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem min64_val {a b c : U64} (h : seq.min64 a b = ok c) :
    c.val = min a.val b.val := by
  unfold seq.min64 at h
  split at h
  · rename_i hlt
    have : a.val < b.val := hlt
    rw [← ok_inj h]; omega
  · rename_i hge
    have : ¬ (a.val < b.val) := hge
    rw [← ok_inj h]; omega

theorem max64_val {a b c : U64} (h : seq.max64 a b = ok c) :
    c.val = max a.val b.val := by
  unfold seq.max64 at h
  split at h
  · rename_i hlt
    have : a.val < b.val := hlt
    rw [← ok_inj h]; omega
  · rename_i hge
    have : ¬ (a.val < b.val) := hge
    rw [← ok_inj h]; omega

theorem wire_val {x : U64} {y : U32} (h : seq.wire x = ok y) :
    y.val = x.val % 4294967296 := by
  unfold seq.wire at h
  simp only [lift, bind_ok] at h
  have hy := ok_inj h
  subst hy
  have h1 : (UScalar.cast .U32 (x &&& 4294967295#u64)).val =
      (x &&& 4294967295#u64).val % 2 ^ 32 := by
    simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]; rfl
  rw [h1, UScalar.val_and]
  have hm : (4294967295#u64 : U64).val = 2 ^ 32 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  norm_num

/-- Row `i` of a list of rows of a run table; a place past the list reads as
the empty run. A local notation, so no theorem signature mentions a
package-local definition (required by `#rfc_acceptance`). -/
local notation "row⟦" l ", " i "⟧" =>
  (Option.getD (l[i]?) ({ start := 0#u64, «end» := 0#u64 } : assemble.Run))

theorem array_update_ok {α : Type} {n : Usize}
    (a a' : Array α n) (i : Usize) (x : α)
    (h : Array.update a i x = ok a') :
    i.val < n.val ∧ a'.val = a.val.set i.val x := by
  unfold Array.update at h
  by_cases hi : i.val < a.val.length
  · have hget : a[i]? = some a.val[i.val] := by
      change a.val[i.val]? = some a.val[i.val]
      exact List.getElem?_eq_getElem hi
    rw [hget] at h
    have ha := ok_inj h
    have hlen : a.val.length = n.val := a.property
    refine ⟨by omega, ?_⟩
    rw [← ha]
    exact Std.Array.from_val _ _
  · have hget : a[i]? = none := by
      change a.val[i.val]? = none
      exact List.getElem?_eq_none (by omega)
    rw [hget] at h
    exact absurd h fail_not_ok

theorem slice_index_get {α : Type}
    (s : Slice α) (i : Usize) (v : α)
    (h : Slice.index_usize s i = ok v) :
    i.val < s.val.length ∧ s.val[i.val]? = some v := by
  unfold Slice.index_usize at h
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok v at h
  by_cases hi : i.val < s.val.length
  · rw [List.getElem?_eq_getElem hi] at h
    have hv := ok_inj h
    refine ⟨hi, ?_⟩
    rw [List.getElem?_eq_getElem hi]
    exact congrArg some hv
  · rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h fail_not_ok

theorem row_of_get {l : List assemble.Run} {i : Nat} {v : assemble.Run}
    (h : l[i]? = some v) : row⟦l, i⟧ = v := by
  rw [h]; rfl

theorem refresh_cold_mask_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    ∃ m, c' = { c with incarnation := { c.incarnation with cold_mask := m } } := by
  exact TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h

theorem set_retransmit_spec
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (at_ : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM c at_ = ok c') :
    ∃ t, c' = { c with incarnation := { c.incarnation with timers := t } } ∧
      t.retransmit = at_ ∧ t.wake.val ≤ at_.val := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have hc' := ok_inj h
  unfold conn.Timers.settle at ht
  obtain ⟨f, hf, ht⟩ := bind_ok_inv ht
  obtain ⟨s, hs, ht⟩ := bind_ok_inv ht
  obtain ⟨fs, hfs, ht⟩ := bind_ok_inv ht
  obtain ⟨w, hw, ht⟩ := bind_ok_inv ht
  have ht' := ok_inj ht
  have hfv := min64_val hf
  dsimp only at hfv
  have hfsv := min64_val hfs
  have hwv := min64_val hw
  refine ⟨t, hc'.symm, ?_, ?_⟩
  · rw [← ht']
  · rw [← ht']; dsimp only; omega

theorem rto_ms_congr_rtt
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c1 c2 : conn.Conn B E) (hrtt : c1.incarnation.rtt = c2.incarnation.rtt) :
    conn.Conn.rto_ms iR iM eR eM c1 = conn.Conn.rto_ms iR iM eR eM c2 := by
  unfold conn.Conn.rto_ms
  rw [hrtt]

theorem loss_threshold_val (flight mss th : U64)
    (h : congestion.loss_threshold flight mss = ok th) :
    th.val = TcpProtoSpec.lossThreshold flight.val mss.val := by
  unfold congestion.loss_threshold at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hdiv := (div_ok flight 2#u64 i hi).2
  have hmul := mul_ok 2#u64 mss i1 hi1
  have hmax := max64_val h
  unfold TcpProtoSpec.lossThreshold
  rw [hmax, hdiv, hmul]
  rfl

/-! ## 3. `fill_sack_rfc` (RFC 2018 §4) -/

private theorem array_index_get {α : Type} {n : Usize}
    (a : Array α n) (i : Usize) (v : α)
    (h : Array.index_usize a i = ok v) :
    i.val < n.val ∧ a.val[i.val]? = some v := by
  unfold Array.index_usize at h
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok v at h
  cases hg : a.val[i.val]? with
  | none => rw [hg] at h; exact absurd h fail_not_ok
  | some x =>
    rw [hg] at h
    have hxv := ok_inj h
    subst hxv
    have hlen : a.val.length = n.val := a.property
    have hilt : i.val < a.val.length := (List.getElem?_eq_some_iff.mp hg).1
    exact ⟨by omega, rfl⟩

theorem used_contains_false_inv
    (used : Array Usize 4#usize) (out idx : Usize)
    (h : output.used_contains used out idx = ok false) :
    ∀ p < out.val, used.val[p]? ≠ some idx := by
  unfold output.used_contains at h
  obtain ⟨u0, hu0, h⟩ := bind_ok_inv h
  obtain ⟨u1, hu1, h⟩ := bind_ok_inv h
  obtain ⟨u2, hu2, h⟩ := bind_ok_inv h
  obtain ⟨u3, hu3, h⟩ := bind_ok_inv h
  have hf := ok_inj h
  have hlen : used.val.length = 4 := used.property
  have h0 : used.val[0]? = some u0 := (array_index_get used 0#usize u0 hu0).2
  have h1 : used.val[1]? = some u1 := (array_index_get used 1#usize u1 hu1).2
  have h2 : used.val[2]? = some u2 := (array_index_get used 2#usize u2 hu2).2
  have h3 : used.val[3]? = some u3 := (array_index_get used 3#usize u3 hu3).2
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
  intro p hp
  have hp4 : p < 4 ∨ 4 ≤ p := Nat.lt_or_ge p 4
  rcases hp4 with hp4 | hp4
  · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · rw [h0]; intro heq; cases heq
      rcases hf.1.1.1 with hnot | hne
      · exact hnot hp
      · exact hne rfl
    · rw [h1]; intro heq; cases heq
      rcases hf.1.1.2 with hnot | hne
      · exact hnot hp
      · exact hne rfl
    · rw [h2]; intro heq; cases heq
      rcases hf.1.2 with hnot | hne
      · exact hnot hp
      · exact hne rfl
    · rw [h3]; intro heq; cases heq
      rcases hf.2 with hnot | hne
      · exact hnot hp
      · exact hne rfl
  · rw [List.getElem?_eq_none (by omega)]; simp

theorem used_distinct_le_len
    (used : Array Usize 4#usize) (out len : Usize)
    (hout4 : out.val ≤ 4)
    (hlt : ∀ p < out.val, ∀ v, used.val[p]? = some v → v.val < len.val)
    (hdist : ∀ p q, p < out.val → q < out.val → p ≠ q →
      ∀ vp vq, used.val[p]? = some vp → used.val[q]? = some vq → vp.val ≠ vq.val) :
    out.val ≤ len.val := by
  have hlen : used.val.length = 4 := used.property
  have hget : ∀ p < 4, ∃ v, used.val[p]? = some v := fun p hp =>
    ⟨used.val[p]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨v0, hv0⟩ := hget 0 (by omega)
  obtain ⟨v1, hv1⟩ := hget 1 (by omega)
  obtain ⟨v2, hv2⟩ := hget 2 (by omega)
  obtain ⟨v3, hv3⟩ := hget 3 (by omega)
  rcases (by omega : out.val = 0 ∨ out.val = 1 ∨ out.val = 2 ∨ out.val = 3 ∨ out.val = 4) with
    h | h | h | h | h
  · omega
  · have := hlt 0 (by omega) v0 hv0; omega
  · have := hlt 0 (by omega) v0 hv0
    have := hlt 1 (by omega) v1 hv1
    have := hdist 0 1 (by omega) (by omega) (by omega) v0 v1 hv0 hv1
    omega
  · have := hlt 0 (by omega) v0 hv0
    have := hlt 1 (by omega) v1 hv1
    have := hlt 2 (by omega) v2 hv2
    have := hdist 0 1 (by omega) (by omega) (by omega) v0 v1 hv0 hv1
    have := hdist 0 2 (by omega) (by omega) (by omega) v0 v2 hv0 hv2
    have := hdist 1 2 (by omega) (by omega) (by omega) v1 v2 hv1 hv2
    omega
  · have := hlt 0 (by omega) v0 hv0
    have := hlt 1 (by omega) v1 hv1
    have := hlt 2 (by omega) v2 hv2
    have := hlt 3 (by omega) v3 hv3
    have := hdist 0 1 (by omega) (by omega) (by omega) v0 v1 hv0 hv1
    have := hdist 0 2 (by omega) (by omega) (by omega) v0 v2 hv0 hv2
    have := hdist 0 3 (by omega) (by omega) (by omega) v0 v3 hv0 hv3
    have := hdist 1 2 (by omega) (by omega) (by omega) v1 v2 hv1 hv2
    have := hdist 1 3 (by omega) (by omega) (by omega) v1 v3 hv1 hv3
    have := hdist 2 3 (by omega) (by omega) (by omega) v2 v3 hv2 hv3
    omega

/-- The first `out` SACK blocks of `sack` are the wire encodings of runs among the first `len`
of `rows`. -/
def SackRuns (rows : List assemble.Run) (len : Nat)
    (sack : List fictionet_proto_tcp.segment.SackBlock) (out : Nat) : Prop :=
  ∀ k < out, ∃ blk j r, sack[k]? = some blk ∧ j < len ∧ rows[j]? = some r ∧
    blk.left.val = r.start.val % 4294967296 ∧ blk.right.val = r.«end».val % 4294967296

/-- Writing the encoding of run `j` at index `out` extends `SackRuns` by one block. -/
theorem sackRuns_set {rows : List assemble.Run} {len j out : Nat}
    {sack : List fictionet_proto_tcp.segment.SackBlock} {r : assemble.Run} {lw rw : U32}
    (h : SackRuns rows len sack out) (hout : out < sack.length) (hj : j < len)
    (hr : rows[j]? = some r) (hlw : lw.val = r.start.val % 4294967296)
    (hrw : rw.val = r.«end».val % 4294967296) :
    SackRuns rows len (sack.set out { left := lw, right := rw }) (out + 1) := by
  intro k hk
  by_cases hko : k = out
  · subst hko
    exact ⟨_, j, r, List.getElem?_set_self hout, hj, hr, hlw, hrw⟩
  · rw [List.getElem?_set_ne (Ne.symm hko)]
    exact h k (by omega)

/-- RFC 6675 §5 step C / RFC 5681 §3.2: `output.Conn.plan_resend` is
`output.Conn.plan_lost` (`NextSeg` rule 1, which may have no segment to give)
when the lost segments are owed (`Resend.Lost`), and otherwise
`output.Conn.plan_first`. -/
theorem plan_resend_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    output.Conn.plan_resend iR iM eR eM c =
      (match c.incarnation.resend with
        | conn.Resend.Lost => output.Conn.plan_lost iR iM eR eM c
        | _ => output.Conn.plan_first iR iM eR eM c) := by
  have eta : ∀ r, c.incarnation.resend = r →
      ({ c with incarnation := { c.incarnation with resend := r } } : conn.Conn B E) = c := by
    intro r hr; subst hr; rfl
  unfold output.Conn.plan_resend
  cases hr : c.incarnation.resend <;> simp [eta _ hr]

/-! ## 6. `tx_tos_ecn_rfc` (RFC 3168 §6.1.4) -/

private theorem u8_and_252_or_2_and_252 (x : U8) :
    ((x &&& 252#u8) ||| 2#u8) &&& 252#u8 = x &&& 252#u8 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and, UScalar.val_or]
  rw [Nat.and_or_distrib_right, Nat.and_assoc]
  have h1 : (252#u8 : U8).val &&& (252#u8 : U8).val = (252#u8 : U8).val := by decide
  have h2 : (2#u8 : U8).val &&& (252#u8 : U8).val = 0 := by decide
  rw [h1, h2, Nat.or_zero]

private theorem u8_and_252_and_252 (x : U8) :
    (x &&& 252#u8) &&& 252#u8 = x &&& 252#u8 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and]
  rw [Nat.and_assoc]
  have h1 : (252#u8 : U8).val &&& (252#u8 : U8).val = (252#u8 : U8).val := by decide
  rw [h1]

private theorem u8_and_252_or_2_and_3 (x : U8) :
    ((x &&& 252#u8) ||| 2#u8) &&& 3#u8 = 2#u8 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and, UScalar.val_or]
  rw [Nat.and_or_distrib_right, Nat.and_assoc]
  have h1 : (252#u8 : U8).val &&& (3#u8 : U8).val = 0 := by decide
  have h2 : (2#u8 : U8).val &&& (3#u8 : U8).val = (2#u8 : U8).val := by decide
  rw [h1, Nat.and_zero, Nat.zero_or, h2]

private theorem u8_and_252_and_3 (x : U8) :
    (x &&& 252#u8) &&& 3#u8 = 0#u8 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and]
  rw [Nat.and_assoc]
  have h1 : (252#u8 : U8).val &&& (3#u8 : U8).val = 0 := by decide
  rw [h1, Nat.and_zero]; rfl

/-- RFC 3168 §6.1.4: `conn.Conn.tx_tos` leaves `c.settings.tos` unchanged when ECN is
off; when ECN is on, it preserves the 6-bit Diffserv field (`tos &&& 252`) and
marks ECT(0) (`tos &&& 3 = 2`) iff the segment carries fresh non-SYN, non-RST
data (`text > 0`, no SYN/RST, `seq ≥ send.max`, `send.window > 0`), otherwise
Not-ECT (`0`). -/
theorem tx_tos_ecn_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seq text : U64) (flags tos : U8)
    (h : conn.Conn.tx_tos iR iM eR eM c seq text flags = ok tos) :
    (c.incarnation.agreed.ecn = conn.Ecn.Off → tos = (c.settings.tos &&& 252#u8)) ∧
    (c.incarnation.agreed.ecn = conn.Ecn.On →
      (tos &&& 252#u8) = (c.settings.tos &&& 252#u8) ∧
      ((tos &&& 3#u8) = 2#u8 ↔
        (0 < text.val ∧
         (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
         c.incarnation.send.max.val ≤ seq.val ∧
         0 < c.incarnation.send.window.val)) ∧
      (¬ (0 < text.val ∧
          (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
          c.incarnation.send.max.val ≤ seq.val ∧
          0 < c.incarnation.send.window.val) →
        (tos &&& 3#u8) = 0#u8)) := by
  unfold conn.Conn.tx_tos at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases hecn : c.incarnation.agreed.ecn
  · rw [hecn] at hb
    have hb0 : b = false := (ok_inj hb).symm
    subst hb0
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    exact ⟨fun _ => (ok_inj h).symm, (fun hc => by cases hc)⟩
  · rw [hecn] at hb
    have hb1 : b = true := (ok_inj hb).symm
    subst hb1
    simp only [↓reduceIte, lift, bind_ok] at h
    refine ⟨(fun hc => by cases hc), fun _ => ?_⟩
    have hcond_iff :
        ((((text > 0#u64) && !(flags &&& (arrive.SYN ||| arrive.RST) != 0#u8)) &&
          (seq >= c.incarnation.send.max)) && (c.incarnation.send.window > 0#u64)) = true ↔
        (0 < text.val ∧ (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
          c.incarnation.send.max.val ≤ seq.val ∧ 0 < c.incarnation.send.window.val) := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq, decide_eq_true_eq]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    split at h
    · rename_i hfresh
      have hf := hcond_iff.mp hfresh
      have htos := ok_inj h
      rw [← htos]
      refine ⟨u8_and_252_or_2_and_252 c.settings.tos,
              ⟨fun _ => hf, fun _ => u8_and_252_or_2_and_3 c.settings.tos⟩,
              fun hnf => absurd hf hnf⟩
    · rename_i hnotfresh
      have hnf : ¬ (0 < text.val ∧ (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
          c.incarnation.send.max.val ≤ seq.val ∧ 0 < c.incarnation.send.window.val) := fun hf => hnotfresh (hcond_iff.mpr hf)
      have htos := ok_inj h
      rw [← htos]
      refine ⟨u8_and_252_and_252 c.settings.tos,
              ⟨fun h2 => by
                rw [u8_and_252_and_3] at h2
                exact absurd h2 (by decide),
               fun hf => absurd hf hnf⟩,
              fun _ => u8_and_252_and_3 c.settings.tos⟩

theorem arm_idle_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.agreed = c.incarnation.agreed ∧ c'.reopen = c.reopen := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem note_urgent_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
      rw [hm]; exact ⟨rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem write_uncovered_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pos : U64) (data : Slice U8)
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem record_sack_recent_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (s e : U64)
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem evict_highest_run_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (h : arrive.Conn.evict_highest_run iR iM eR eM c = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.evict_highest_run at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> rw [← ok_inj h] <;> exact ⟨rfl, rfl⟩

theorem arrive_fin_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen.from_tw = c.reopen.from_tw := by
  have hetw : ∀ (x y : conn.Conn B E) (t : U64), conn.Conn.enter_time_wait iR iM eR eM x t = ok y →
      y.ecn = x.ecn ∧ y.reopen.from_tw = x.reopen.from_tw := by
    intro x y t hx
    unfold conn.Conn.enter_time_wait at hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    simp only [lift, bind_ok] at hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    rw [← ok_inj hx]; exact ⟨rfl, rfl⟩
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := hetw _ c1 _ hc1
      rw [← ok_inj h]; exact h1
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ hc1
    rw [hm] at h
    cases hst : c.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact ⟨rfl, rfl⟩)
      | (have h1 := hetw _ c' _ h; exact h1)
      | (obtain ⟨_, -, h⟩ := bind_ok_inv h
         split at h
         · have h1 := arm_idle_ecn_eq iR iM eR eM _ c' h; exact ⟨h1.1, by rw [h1.2.2]⟩
         · rw [← ok_inj h]; exact ⟨rfl, rfl⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · have h1 := hetw _ c' _ h; exact h1
         · obtain ⟨_, -, h⟩ := bind_ok_inv h
           split at h
           · have h1 := arm_idle_ecn_eq iR iM eR eM _ c' h; exact ⟨h1.1, by rw [h1.2.2]⟩
           · rw [← ok_inj h]; exact ⟨rfl, rfl⟩)

theorem join_early_held_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen.from_tw = c.reopen.from_tw := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have e1 : c1.incarnation.ecn = c.incarnation.ecn ∧ c1.reopen.from_tw = c.reopen.from_tw := by
    split at hc1
    · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      simp only [lift, bind_ok] at hc1
      obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ hc1
      rw [hm]; exact ⟨rfl, rfl⟩
    · rw [← ok_inj hc1]; exact ⟨rfl, rfl⟩
  -- RCV.NXT at a FIN kept ahead of it: the FIN is taken.
  split at h
  · have e2 := arrive_fin_ecn_eq iR iM eR eM c1 c' h
    exact ⟨e2.1.trans e1.1, e2.2.trans e1.2⟩
  · rw [← ok_inj h]; exact e1

theorem text_taken_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (h : arrive.Conn.text_taken iR iM eR eM c = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, rfl⟩
      · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

/-- A SYN-RECEIVED row with nothing sent past SND.UNA never answers an ACK
with `Go`: SEG.ACK past SND.MAX is dropped, and one at or below SND.UNA = SND.MAX
is reset. -/
theorem arrive_ack_with_flat_not_go
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c2 : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (state : c.incarnation.state = .SynReceived) (flat : c.incarnation.send.una = c.incarnation.send.max)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2)) : False := by
  unfold arrive.Conn.arrive_ack_with at h
  obtain ⟨ack, -, h⟩ := bind_ok_inv h
  obtain ⟨low, -, h⟩ := bind_ok_inv h
  split at h
  · cases (Prod.mk.inj (ok_inj h)).1
  · rename_i inside
    simp only [state, bind_ok, uncurry_apply_pair, Bool.true_and] at h
    have below : ack ≤ c.incarnation.send.una := by
      rw [flat]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at inside
      exact le_of_not_gt inside.2
    simp only [below, decide_true, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1

/-- An ACK that reaches processing comes from a row outside the unsent SYN,ACK branch. -/
theorem syn_ack_unsent_false_of_ack_go
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c2 : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2)) :
    user.Conn.syn_ack_unsent iR iM eR eM c = ok false := by
  by_cases flat : c.incarnation.send.max = c.incarnation.send.iss ∧
      c.incarnation.send.una = c.incarnation.send.iss
  · have inactive : c.incarnation.state ≠ .SynReceived := fun state =>
      arrive_ack_with_flat_not_go iR iM eR eM c c2 seg sack sack_len state
        (flat.2.trans flat.1.symm) run
    unfold user.Conn.syn_ack_unsent
    cases state : c.incarnation.state <;> simp_all
  · unfold user.Conn.syn_ack_unsent
    by_cases maxIsIss : c.incarnation.send.max = c.incarnation.send.iss
    · have unaIsNotIss : c.incarnation.send.una ≠ c.incarnation.send.iss :=
        fun unaIsIss => flat ⟨maxIsIss, unaIsIss⟩
      cases state : c.incarnation.state <;> simp [state, unaIsNotIss]
    · cases state : c.incarnation.state <;> simp [state, maxIsIss]

end TcpLayerSackEcn
