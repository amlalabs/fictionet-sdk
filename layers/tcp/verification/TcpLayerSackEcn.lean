import FictionetLayerTcp
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import TcpLayerCubic
import Pool

/-! # SACK (RFC 2018 / RFC 6675) and ECN (RFC 3168 / RFC 9438) against `rfc/tcp`

Formal verification of Gap 7 in `layers/tcp` directly against `TcpProtoSpec`,
`TcpProtoSpec.Endpoint`, and `TcpProtoSpec.Cubic`:

The run table (`assemble.Runs E`) keeps its rows (`assemble.Run`, a `start`
and an `end`) on storage the caller gives. Each algorithm is a function over the
row slice and the count of runs, proved here with no assumption about the
storage; a theorem about a `Conn` method that reads the table through the
storage takes the storage law `PoolProofs.Lawful` (`core/verification/Pool.lean`)
and speaks of the rows the storage shows (`lw.view`). Row `i` of a list of rows
is written `row⟦l, i⟧`.

* `early_prune_below_spec`: `assemble.prune_below` drops or trims every
  SACKed range at or below `SND.UNA`, preserving range validity and order so
  every surviving range lies strictly above `SND.UNA` (RFC 2018 / RFC 6675).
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
  ({ cwnd := ((congestion.Congestion.cwnd (conn.Conn.congestion c)).val : ℝ),
     ssthresh := ((congestion.Congestion.ssthresh (conn.Conn.congestion c)).val : ℝ),
     smss := ((congestion.Congestion.mss (conn.Conn.congestion c)).val : ℝ),
     wMax := ((congestion.Cubic.w_max (conn.Cc.cubic (conn.Conn.cc c))).val : ℝ),
     cwndPrior := ((congestion.Cubic.cwnd_prior (conn.Cc.cubic (conn.Conn.cc c))).val : ℝ),
     cwndEpoch := ((congestion.Cubic.cwnd_epoch (conn.Cc.cubic (conn.Conn.cc c))).val : ℝ),
     wEst := ((congestion.Cubic.w_est (conn.Cc.cubic (conn.Conn.cc c))).val : ℝ),
     k := ((congestion.Cubic.k_ms (conn.Cc.cubic (conn.Conn.cc c))).val : ℝ) / 1000,
     tEpoch := ((congestion.Cubic.t_epoch (conn.Cc.cubic (conn.Conn.cc c))).val : ℝ) / 1000,
     epochActive := congestion.Cubic.epoch_active (conn.Cc.cubic (conn.Conn.cc c)),
     fastConvergence := congestion.Cubic.fast_convergence (conn.Cc.cubic (conn.Conn.cc c)),
     inTimeout := match congestion.Congestion.recovery (conn.Conn.congestion c) with
       | congestion.Recovery.Timeout => true | _ => false } :
    TcpProtoSpec.Cubic.State)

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

private theorem ok_inj {α : Type} {x y : α}
    (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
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

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem add_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

private theorem sub_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

private theorem mul_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x * y = ok z) :
    z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  have hm : x * y = UScalar.mul x y := rfl
  rw [← hm, h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

private theorem div_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x / y = ok z) :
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

private theorem sub0_val {a b c : U64} (h : seq.sub0 a b = ok c) :
    c.val = a.val - b.val := by
  unfold seq.sub0 at h
  have hc := ok_inj h
  rw [← hc]
  have ha : a.val < 2 ^ 64 := a.hBounds
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem min64_val {a b c : U64} (h : seq.min64 a b = ok c) :
    c.val = min a.val b.val := by
  unfold seq.min64 at h
  split at h
  · rename_i hlt
    have : a.val < b.val := hlt
    rw [← ok_inj h]; omega
  · rename_i hge
    have : ¬ (a.val < b.val) := hge
    rw [← ok_inj h]; omega

private theorem max64_val {a b c : U64} (h : seq.max64 a b = ok c) :
    c.val = max a.val b.val := by
  unfold seq.max64 at h
  split at h
  · rename_i hlt
    have : a.val < b.val := hlt
    rw [← ok_inj h]; omega
  · rename_i hge
    have : ¬ (a.val < b.val) := hge
    rw [← ok_inj h]; omega

private theorem wire_val {x : U64} {y : U32} (h : seq.wire x = ok y) :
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

private theorem array_update_ok {α : Type} {n : Usize}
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

private theorem slice_index_get {α : Type}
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

private theorem row_of_get {l : List assemble.Run} {i : Nat} {v : assemble.Run}
    (h : l[i]? = some v) : row⟦l, i⟧ = v := by
  rw [h]; rfl

private theorem row_set_self (l : List assemble.Run) (i : Nat) (x : assemble.Run)
    (hi : i < l.length) : row⟦l.set i x, i⟧ = x := by
  rw [List.getElem?_set_self hi]; rfl

private theorem row_set_ne (l : List assemble.Run) (i j : Nat) (x : assemble.Run)
    (hne : i ≠ j) : row⟦l.set i x, j⟧ = row⟦l, j⟧ := by
  rw [List.getElem?_set_ne hne]

private theorem refresh_cold_mask_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    ∃ m, c' = { c with cold_mask := m } := by
  unfold conn.Conn.refresh_cold_mask at h
  obtain ⟨⟨r, _⟩, hr, h⟩ := bind_ok_inv h
  obtain ⟨⟨o, b⟩, ho, h⟩ := bind_ok_inv h
  obtain ⟨⟨e, b1⟩, he, h⟩ := bind_ok_inv h
  obtain ⟨⟨e1, b2⟩, he1, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  obtain ⟨⟨a, b3⟩, ha, h⟩ := bind_ok_inv h
  obtain ⟨b4, -, h⟩ := bind_ok_inv h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨i, -, h⟩ := bind_ok_inv h
  obtain ⟨i1, -, h⟩ := bind_ok_inv h
  obtain ⟨i2, -, h⟩ := bind_ok_inv h
  obtain ⟨i3, -, h⟩ := bind_ok_inv h
  obtain ⟨i4, -, h⟩ := bind_ok_inv h
  obtain ⟨i5, -, h⟩ := bind_ok_inv h
  have hc' := ok_inj h
  have hr_eq : r = c.congestion.recovery := by
    cases hh : c.congestion.recovery <;> rw [hh] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
  have ho_eq : o = c.hop_limit := by
    cases hh : c.hop_limit <;> rw [hh] at ho <;> exact (Prod.mk.inj (ok_inj ho)).1.symm
  have he_eq : e = c.ecn.enabled := by
    cases hh : c.ecn.enabled <;> rw [hh] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  have he1_eq : e1 = c.agreed.ecn := by
    cases hh : c.agreed.ecn <;> rw [hh] at he1 <;> exact (Prod.mk.inj (ok_inj he1)).1.symm
  have hs_eq : s = c.state := by
    cases hh : c.state <;> rw [hh] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  have ha_eq : a = c.cc.algorithm := by
    cases hh : c.cc.algorithm <;> rw [hh] at ha <;> exact (Prod.mk.inj (ok_inj ha)).1.symm
  refine ⟨i5, ?_⟩
  rw [← hc', hr_eq, ho_eq, he_eq, he1_eq, hs_eq, ha_eq]

private theorem set_retransmit_spec
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (at_ : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM c at_ = ok c') :
    ∃ t, c' = { c with timers := t } ∧ t.retransmit = at_ ∧ t.wake.val ≤ at_.val := by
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

private theorem rto_ms_congr_rtt
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c1 c2 : conn.Conn B E) (hrtt : c1.rtt = c2.rtt) :
    conn.Conn.rto_ms iR iM eR eM c1 = conn.Conn.rto_ms iR iM eR eM c2 := by
  unfold conn.Conn.rto_ms
  rw [hrtt]

private theorem loss_threshold_val (flight mss th : U64)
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

/-! ## 1. `early_prune_below_spec` (RFC 2018 / RFC 6675) -/

private theorem prune_below_loop_aux
    (k : Nat) (rows : Slice assemble.Run) (len : Usize) (ack : U64) (drop d : Usize)
    (hfuel : len.val - drop.val ≤ k)
    (hdrop : drop.val ≤ len.val)
    (hprev : ∀ m, m < drop.val → (row⟦rows.val, m⟧.end).val ≤ ack.val)
    (h : assemble.prune_below_loop rows len ack drop = ok d) :
    drop.val ≤ d.val ∧ d.val ≤ len.val ∧
    (∀ m, m < d.val → (row⟦rows.val, m⟧.end).val ≤ ack.val) ∧
    (d.val < len.val → ack.val < (row⟦rows.val, d.val⟧.end).val) := by
  induction k generalizing drop with
  | zero =>
    unfold assemble.prune_below_loop at h
    have hge : ¬ (drop < len) := by
      intro hlt; have : drop.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    have hd := ok_inj h
    subst hd
    exact ⟨Nat.le_refl _, hdrop, hprev, fun hlt => by omega⟩
  | succ k ih =>
    unfold assemble.prune_below_loop at h
    split at h
    · rename_i hlt
      have hltv : drop.val < len.val := hlt
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      have hreq := row_of_get (slice_index_get rows drop r hr).2
      split at h
      · rename_i hle
        have hlev : r.end.val ≤ ack.val := hle
        obtain ⟨drop1, hdrop1, h⟩ := bind_ok_inv h
        have hd1v : drop1.val = drop.val + 1 := add_ok drop 1#usize drop1 hdrop1
        have hprev' : ∀ m, m < drop1.val → (row⟦rows.val, m⟧.end).val ≤ ack.val := by
          intro m hm
          by_cases hmd : m < drop.val
          · exact hprev m hmd
          · have hmeq : m = drop.val := by omega
            rw [hmeq, hreq]; exact hlev
        obtain ⟨hle1, hle2, hall, hgt⟩ := ih drop1 (by omega) (by omega) hprev' h
        exact ⟨by omega, hle2, hall, hgt⟩
      · rename_i hgt
        have hgtv : ack.val < r.end.val := by
          have : ¬ (r.end.val ≤ ack.val) := hgt; omega
        have hd := ok_inj h
        subst hd
        exact ⟨Nat.le_refl _, hdrop, hprev, fun _ => by rw [hreq]; exact hgtv⟩
    · rename_i hge
      have hgev : ¬ (drop.val < len.val) := hge
      have hd := ok_inj h
      subst hd
      exact ⟨Nat.le_refl _, hdrop, hprev, fun hlt => by omega⟩

private theorem remove_loop_aux
    (fuel : Nat) (rows rows' : Slice assemble.Run) (len count k : Usize)
    (hfuel : len.val - (k.val + count.val) ≤ fuel)
    (h : assemble.remove_loop rows len count k = ok rows') :
    (∀ j, j < k.val → row⟦rows'.val, j⟧ = row⟦rows.val, j⟧) ∧
    (∀ j, k.val ≤ j → j + count.val < len.val →
      row⟦rows'.val, j⟧ = row⟦rows.val, j + count.val⟧) := by
  induction fuel generalizing rows k with
  | zero =>
    unfold assemble.remove_loop at h
    obtain ⟨idx, hidx, h⟩ := bind_ok_inv h
    have hidxv := add_ok k count idx hidx
    have hge : ¬ (idx < len) := by
      intro hlt; have : idx.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    have hrows := ok_inj h
    subst hrows
    exact ⟨fun _ _ => rfl, fun j hj hlt => by omega⟩
  | succ fuel ih =>
    unfold assemble.remove_loop at h
    obtain ⟨idx, hidx, h⟩ := bind_ok_inv h
    have hidxv := add_ok k count idx hidx
    split at h
    · rename_i hlt
      have hltv : idx.val < len.val := hlt
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      have hreq := row_of_get (slice_index_get rows idx r hr).2
      obtain ⟨s, hs, h⟩ := bind_ok_inv h
      have ⟨hk_lt, hsval⟩ := slice_update_ok rows s k r hs
      obtain ⟨k1, hk1, h⟩ := bind_ok_inv h
      have hk1v : k1.val = k.val + 1 := add_ok k 1#usize k1 hk1
      obtain ⟨hlow, hhigh⟩ := ih s k1 (by omega) h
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
    · rename_i hge
      have hgev : ¬ (idx.val < len.val) := hge
      have hrows := ok_inj h
      subst hrows
      exact ⟨fun _ _ => rfl, fun j hj hlt => by omega⟩

private theorem remove_spec
    (rows rows' : Slice assemble.Run) (len i count left : Usize)
    (h : assemble.remove rows len i count = ok (left, rows')) :
    left.val = len.val - count.val ∧
    (∀ j, j < i.val → row⟦rows'.val, j⟧ = row⟦rows.val, j⟧) ∧
    (∀ j, i.val ≤ j → j + count.val < len.val →
      row⟦rows'.val, j⟧ = row⟦rows.val, j + count.val⟧) := by
  unfold assemble.remove at h
  split at h
  · rename_i hz
    have hzv : count.val = 0 := by simp [hz]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨by omega, fun _ _ => rfl, fun j _ _ => by simp [hzv]⟩
  · obtain ⟨rows1, hloop, h⟩ := bind_ok_inv h
    obtain ⟨len1, hlen1, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hlow, hhigh⟩ := remove_loop_aux len.val rows rows1 len count i (by omega) hloop
    exact ⟨(sub_ok len count len1 hlen1).2, hlow, hhigh⟩

/-- RFC 2018 / RFC 6675: `assemble.prune_below rows len una`, over the `len`
runs of `rows`, drops every SACKed range ending at or below `una` and trims the
first surviving range's start up to `una`, preserving range validity and order
so every surviving range lies strictly above `una`. It answers the count
`left` of the runs that stay and the rows `rows'` holding them. -/
theorem early_prune_below_spec
    (rows rows' : Slice assemble.Run) (len left : Usize) (una : U64)
    (hvalid : ∀ i, i < len.val →
      (row⟦rows.val, i⟧.start).val < (row⟦rows.val, i⟧.end).val)
    (hsorted : ∀ i j, i < j → j < len.val →
      (row⟦rows.val, i⟧.end).val ≤ (row⟦rows.val, j⟧.start).val)
    (h : assemble.prune_below rows len una = ok (left, rows')) :
    left.val ≤ len.val ∧
    (∀ i, i < left.val →
      una.val ≤ (row⟦rows'.val, i⟧.start).val ∧
      (row⟦rows'.val, i⟧.start).val < (row⟦rows'.val, i⟧.end).val ∧
      una.val < (row⟦rows'.val, i⟧.end).val ∧
      (row⟦rows'.val, i⟧.start).val =
        max una.val (row⟦rows.val, i + (len.val - left.val)⟧.start).val ∧
      (row⟦rows'.val, i⟧.end).val = (row⟦rows.val, i + (len.val - left.val)⟧.end).val) ∧
    (∀ i j, i < j → j < left.val →
      (row⟦rows'.val, i⟧.end).val ≤ (row⟦rows'.val, j⟧.start).val) := by
  unfold assemble.prune_below at h
  obtain ⟨drop, hloop, h⟩ := bind_ok_inv h
  obtain ⟨-, hdrop_le, -, hdrop_gt⟩ :=
    prune_below_loop_aux len.val rows len una 0#usize drop
      (by simp) (by simp) (fun m hm => by simp at hm) hloop
  obtain ⟨⟨left1, rows1⟩, hrem, h⟩ := bind_ok_inv h
  obtain ⟨hleft1, -, hs1⟩ := remove_spec rows rows1 len 0#usize drop left1 hrem
  have hs1' : ∀ i, i + drop.val < len.val →
      row⟦rows1.val, i⟧ = row⟦rows.val, i + drop.val⟧ :=
    fun i hi => hs1 i (by simp) hi
  change (if left1 > 0#usize then _ else _) = _ at h
  have htrim :
      left = left1 ∧
      (∀ i : Nat, (row⟦rows'.val, i⟧.end) = (row⟦rows1.val, i⟧.end)) ∧
      (∀ i, i < left1.val →
        (row⟦rows'.val, i⟧.start).val =
          if i = 0 then max una.val (row⟦rows1.val, 0⟧.start).val
          else (row⟦rows1.val, i⟧.start).val) := by
    split at h
    · obtain ⟨r, hr, h⟩ := bind_ok_inv h
      have ⟨h0lt, hr0⟩ := slice_index_get rows1 0#usize r hr
      have h0lt' : 0 < rows1.val.length := h0lt
      have hr0' : rows1.val[0]? = some r := hr0
      have hreq := row_of_get hr0'
      split at h
      · rename_i hlt0
        have hlt0v : r.start.val < una.val := hlt0
        obtain ⟨⟨r1, back⟩, hmut, h⟩ := bind_ok_inv h
        unfold Slice.index_mut_usize at hmut
        obtain ⟨x, hx, hmut⟩ := bind_ok_inv hmut
        rw [hr] at hx
        have hxr := ok_inj hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        subst hxr
        have hval : (Slice.set rows1 0#usize { r with start := una }).val =
            rows1.val.set 0 { r with start := una } := Slice.set_val_eq _ _ _
        refine ⟨rfl, ?_, ?_⟩
        · intro i
          rw [hval]
          by_cases hi0 : i = 0
          · subst hi0
            rw [row_set_self _ _ _ h0lt']
            exact (congrArg (fun x : assemble.Run => x.end) hreq).symm
          · rw [row_set_ne _ _ _ _ (fun e => hi0 e.symm)]
        · intro i hi
          rw [hval]
          by_cases hi0 : i = 0
          · subst hi0
            rw [row_set_self _ _ _ h0lt', hreq]
            simp only [↓reduceIte]
            omega
          · simp only [hi0, ↓reduceIte]
            rw [row_set_ne _ _ _ _ (fun e => hi0 e.symm)]
      · rename_i hge0
        have hge0v : ¬ (r.start.val < una.val) := hge0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨rfl, fun _ => rfl, ?_⟩
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte]; rw [hreq]; omega
        · simp only [hi0, ↓reduceIte]
    · rename_i hz
      have hzv : left1.val = 0 := by
        have : ¬ (0 < left1.val) := hz; omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, fun _ => rfl, fun i hi => by omega⟩
  obtain ⟨hleft, hends, hstarts⟩ := htrim
  subst hleft
  have hdiff : len.val - left.val = drop.val := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    have hsi := hstarts i hi
    have hidrop : i + drop.val < len.val := by omega
    have hrow := hs1' i hidrop
    have hlt_drop : drop.val < len.val := by omega
    have hgt_una : una.val < (row⟦rows.val, drop.val⟧.end).val := hdrop_gt hlt_drop
    have hv_i := hvalid (i + drop.val) hidrop
    rw [hdiff, hends i, hrow]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte] at hsi
      rw [hsi, hs1' 0 hidrop]
      simp only [Nat.zero_add] at hv_i ⊢
      exact ⟨by omega, by omega, by omega, trivial, trivial⟩
    · simp only [hi0, ↓reduceIte] at hsi
      have hord : (row⟦rows.val, drop.val⟧.end).val ≤ (row⟦rows.val, i + drop.val⟧.start).val :=
        hsorted drop.val (i + drop.val) (by omega) hidrop
      rw [hsi, hrow]
      exact ⟨by omega, by omega, by omega, by omega, rfl⟩
  · intro i j hij hj
    have hsj := hstarts j hj
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte] at hsj
    rw [hends i, hsj, hs1' i (by omega), hs1' j (by omega)]
    exact hsorted (i + drop.val) (j + drop.val) (by omega) (by omega)

/-! ## 2. `early_first_hole_spec` (RFC 6675) -/

private theorem first_hole_loop_aux
    (fuel : Nat) (rows : Slice assemble.Run) (len : Usize) (una max_seq cur : U64) (i : Usize)
    (h_start h_end : U64)
    (hfuel : len.val - i.val ≤ fuel)
    (huna : una.val ≤ cur.val)
    (hcur : cur.val < max_seq.val)
    (hprev : ∀ m, m < i.val → (row⟦rows.val, m⟧.end).val ≤ cur.val)
    (h : assemble.first_hole_loop rows len max_seq cur i = ok (h_start, h_end)) :
    una.val ≤ h_start.val ∧ h_start.val ≤ h_end.val ∧ h_end.val ≤ max_seq.val ∧
    ((∀ a, a < len.val → (row⟦rows.val, a⟧.start).val ≤ (row⟦rows.val, a⟧.end).val) →
     (∀ a b, a < b → b < len.val →
       (row⟦rows.val, a⟧.end).val ≤ (row⟦rows.val, b⟧.start).val) →
     h_start.val < h_end.val →
     ∀ k, k < len.val →
       (row⟦rows.val, k⟧.end).val ≤ h_start.val ∨ h_end.val ≤ (row⟦rows.val, k⟧.start).val) := by
  induction fuel generalizing cur i with
  | zero =>
    unfold assemble.first_hole_loop at h
    have hge : ¬ (i < len) := by
      intro hlt; have : i.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨huna, by omega, Nat.le_refl _, ?_⟩
    intro _ _ _ k hk
    exact Or.inl (hprev k (by omega))
  | succ fuel ih =>
    unfold assemble.first_hole_loop at h
    split at h
    · rename_i hlt
      have hltv : i.val < len.val := hlt
      obtain ⟨run, hrun, h⟩ := bind_ok_inv h
      have hreq := row_of_get (slice_index_get rows i run hrun).2
      split at h
      · rename_i hle
        have hlev : run.end.val ≤ cur.val := hle
        obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
        have hi2v : i2.val = i.val + 1 := add_ok i 1#usize i2 hi2
        have hprev' : ∀ m, m < i2.val → (row⟦rows.val, m⟧.end).val ≤ cur.val := by
          intro m hm
          by_cases hmi : m < i.val
          · exact hprev m hmi
          · have hmeq : m = i.val := by omega
            rw [hmeq, hreq]; exact hlev
        exact ih cur i2 (by omega) huna hcur hprev' h
      · rename_i hgt
        have hgtv : cur.val < run.end.val := by
          have : ¬ (run.end.val ≤ cur.val) := hgt; omega
        split at h
        · rename_i hgt_s
          have hgt_sv : cur.val < run.start.val := hgt_s
          obtain ⟨e1, he1, h⟩ := bind_ok_inv h
          have he1v := min64_val he1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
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
        · rename_i hle_s
          split at h
          · rename_i hge_m
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            refine ⟨by omega, Nat.le_refl _, Nat.le_refl _, ?_⟩
            intro _ _ hlt_hh; omega
          · rename_i hlt_m
            have hlt_mv : run.end.val < max_seq.val := by
              have : ¬ (max_seq.val ≤ run.end.val) := hlt_m; omega
            obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
            have hi3v : i3.val = i.val + 1 := add_ok i 1#usize i3 hi3
            have hprev' : ∀ m, m < i3.val → (row⟦rows.val, m⟧.end).val ≤ run.end.val := by
              intro m hm
              by_cases hmi : m < i.val
              · have := hprev m hmi; omega
              · have hmeq : m = i.val := by omega
                rw [hmeq, hreq]
            exact ih run.end i3 (by omega) (by omega) hlt_mv hprev' h
    · rename_i hge
      have hgev : len.val ≤ i.val := by
        have : ¬ (i.val < len.val) := hge; omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      refine ⟨huna, by omega, Nat.le_refl _, ?_⟩
      intro _ _ _ k hk
      exact Or.inl (hprev k (by omega))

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
  unfold assemble.first_hole at h
  split at h
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨Nat.le_refl _, Nat.le_refl _, hle, ?_⟩
    intro _ _ hlt; omega
  · rename_i hlt
    have hltv : una.val < max_seq.val := by
      have : ¬ (max_seq.val ≤ una.val) := hlt; omega
    exact first_hole_loop_aux len.val rows len una max_seq una 0#usize h_start h_end
      (by simp) (Nat.le_refl _) hltv (fun m hm => by simp at hm) h

/-! ## 3. `fill_sack_rfc` (RFC 2018 §4) -/

private theorem fill_sack_loop_aux
    (fuel : Nat)
    (rows : Slice assemble.Run)
    (opts opts' : fictionet_proto_tcp.segment.Summary)
    (max_blocks len first out out' i : Usize)
    (hfuel : len.val - i.val ≤ fuel)
    (hfirst : first.val < len.val)
    (hi : i.val ≤ len.val)
    (hout_ge : 1 ≤ out.val)
    (hout_le : out.val ≤ max_blocks.val)
    (hout_eq : out.val = i.val + (if i.val ≤ first.val then 1 else 0))
    (h : output.Conn.fill_sack_loop opts max_blocks rows len first out i =
      ok (opts', out')) :
    1 ≤ out'.val ∧ out'.val = min len.val max_blocks.val ∧
    opts'.sack.val[0]? = opts.sack.val[0]? := by
  induction fuel generalizing opts out i with
  | zero =>
    unfold output.Conn.fill_sack_loop at h
    have hcond : ¬ ((i < len) && (out < max_blocks)) := by
      intro hc
      have h1 : i.val < len.val := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
      omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    have hilen : i.val = len.val := by omega
    have hnotle : ¬ (i.val ≤ first.val) := by omega
    simp only [hnotle, ↓reduceIte, Nat.add_zero] at hout_eq
    refine ⟨hout_ge, by omega, rfl⟩
  | succ fuel ih =>
    unfold output.Conn.fill_sack_loop at h
    split at h
    · rename_i hcond
      have hi_lt : i.val < len.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
      have hout_lt : out.val < max_blocks.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
      obtain ⟨⟨opts1, out1⟩, hstep, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
      split at hstep
      · rename_i hne
        have hnev : i.val ≠ first.val := by
          intro heq
          have : i = first := UScalar.eq_of_val_eq heq
          simp [this] at hne
        obtain ⟨_, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨l_w, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨r_w, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨a2, ha2, hstep⟩ := bind_ok_inv hstep
        have ⟨_, ha2val⟩ :=
          array_update_ok opts.sack a2 out ({ left := l_w, right := r_w } :
            fictionet_proto_tcp.segment.SackBlock) ha2
        obtain ⟨out2, hout2, hstep⟩ := bind_ok_inv hstep
        have hout2v : out2.val = out.val + 1 := add_ok out 1#usize out2 hout2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
        have h0 : a2.val[0]? = opts.sack.val[0]? := by
          rw [ha2val, List.getElem?_set_ne (by omega)]
        have hout_eq' : out2.val = i1.val + (if i1.val ≤ first.val then 1 else 0) := by
          by_cases hif : i.val ≤ first.val
          · have hif1 : i1.val ≤ first.val := by omega
            simp only [hif, ↓reduceIte] at hout_eq
            simp only [hif1, ↓reduceIte]
            omega
          · have hif1 : ¬ (i1.val ≤ first.val) := by omega
            simp only [hif, ↓reduceIte, Nat.add_zero] at hout_eq
            simp only [hif1, ↓reduceIte, Nat.add_zero]
            omega
        obtain ⟨h1, h2, h3⟩ :=
          ih { opts with sack := a2 } out2 i1 (by omega) (by omega) (by omega) (by omega) hout_eq' h
        exact ⟨h1, h2, by dsimp only at h3; rw [h3, h0]⟩
      · rename_i heq
        have heqv : i.val = first.val := by
          have : i = first := by
            by_contra hne
            have : (i != first) = true := by simp [hne]
            exact heq this
          rw [this]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
        have hout_eq' : out.val = i1.val + (if i1.val ≤ first.val then 1 else 0) := by
          have hif : i.val ≤ first.val := by omega
          have hif1 : ¬ (i1.val ≤ first.val) := by omega
          simp only [hif, ↓reduceIte] at hout_eq
          simp only [hif1, ↓reduceIte, Nat.add_zero]
          omega
        exact ih opts out i1 (by omega) (by omega) hout_ge hout_le hout_eq' h
    · rename_i hcond
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      have hbreak : len.val ≤ i.val ∨ max_blocks.val ≤ out.val := by
        by_contra hboth
        push Not at hboth
        have hc : ((i < len) && (out < max_blocks)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hboth.1, hboth.2⟩
        exact hcond hc
      rcases hbreak with hge_i | hge_out
      · have hilen : i.val = len.val := by omega
        have hnotle : ¬ (i.val ≤ first.val) := by omega
        simp only [hnotle, ↓reduceIte, Nat.add_zero] at hout_eq
        refine ⟨hout_ge, by omega, rfl⟩
      · have hout_max : out.val = max_blocks.val := by omega
        have hout_le_len : out.val ≤ len.val := by
          by_cases hilen : i.val = len.val
          · have hnotle : ¬ (i.val ≤ first.val) := by omega
            simp only [hnotle, ↓reduceIte, Nat.add_zero] at hout_eq
            omega
          · split at hout_eq <;> omega
        refine ⟨hout_ge, by omega, rfl⟩

/-- RFC 2018 §4: `output.Conn.fill_sack` emits at most 3 SACK blocks when
Timestamps are enabled or 4 otherwise, never more than `c.recv.early.len`, and
whenever `c.recv.early.len > 0` emits at least 1 block whose first entry
`opts'.sack.val[0]?` is the wire encoding of the triggering block at
`c.recv_cold.early_last` (or index `0` when `early_last ≥ len`). The rows are
read through the storage, whose law is `lw`. -/
theorem fill_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (opts opts' : fictionet_proto_tcp.segment.Summary) (max_blocks : Usize)
    (hmax_pos : 0 < max_blocks.val) (hmax_le : max_blocks.val ≤ 4)
    (h : output.Conn.fill_sack iR iM eR eM c opts max_blocks = ok opts') :
    opts'.sack_len.val ≤ max_blocks.val ∧
    opts'.sack_len.val ≤ c.recv.early.len.val ∧
    (0 < c.recv.early.len.val →
      1 ≤ opts'.sack_len.val ∧
      ∃ blk, opts'.sack.val[0]? = some blk ∧
        blk.left.val =
          (row⟦(lw.view c.recv.early.rows).val,
            if c.recv_cold.early_last.val < c.recv.early.len.val
            then c.recv_cold.early_last.val else 0⟧.start).val % 4294967296 ∧
        blk.right.val =
          (row⟦(lw.view c.recv.early.rows).val,
            if c.recv_cold.early_last.val < c.recv.early.len.val
            then c.recv_cold.early_last.val else 0⟧.end).val % 4294967296) := by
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
      if c.recv_cold.early_last.val < c.recv.early.len.val
      then c.recv_cold.early_last.val else 0 := by
    split at hfirst
    · rename_i hlt
      have hltv : c.recv_cold.early_last.val < c.recv.early.len.val := hlt
      simp only [hltv, ↓reduceIte]; rw [← ok_inj hfirst]
    · rename_i hge
      have hgev : ¬ (c.recv_cold.early_last.val < c.recv.early.len.val) := hge
      simp only [hgev, ↓reduceIte]; rw [← ok_inj hfirst]; rfl
  obtain ⟨⟨opts1, out⟩, hinit, h⟩ := bind_ok_inv h
  obtain ⟨⟨opts2, out1⟩, hloop, h⟩ := bind_ok_inv h
  obtain ⟨slen, hslen, h⟩ := bind_ok_inv h
  have hopts' := ok_inj h
  have hslen_eq : slen = UScalar.cast .U8 out1 := (ok_inj hslen).symm
  by_cases hlen0 : c.recv.early.len.val = 0
  · have hnotlt : ¬ (first < c.recv.early.len) := by
      intro hlt; have : first.val < c.recv.early.len.val := hlt; omega
    simp only [hnotlt, ↓reduceIte] at hinit
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hinit)
    unfold output.Conn.fill_sack_loop at hloop
    have hcond : ¬ ((0#usize < c.recv.early.len) && (0#usize < max_blocks)) := by
      intro hc
      have h1 : (0#usize : Usize).val < c.recv.early.len.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
      change 0 < c.recv.early.len.val at h1
      omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    subst hopts'
    have hslen0 : slen.val = 0 := by
      rw [hslen_eq]
      simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
      rfl
    dsimp only
    rw [hslen0]
    exact ⟨by omega, by omega, fun hpos => by omega⟩
  · have hfirst_lt : first.val < c.recv.early.len.val := by
      rw [hfirst_val]; split <;> omega
    have hlt_b : first < c.recv.early.len := hfirst_lt
    simp only [hlt_b, ↓reduceIte] at hinit
    obtain ⟨r0, hr0, hinit⟩ := bind_ok_inv hinit
    have hr0eq := row_of_get (slice_index_get (lw.view c.recv.early.rows) first r0 hr0).2
    obtain ⟨w0, hw0, hinit⟩ := bind_ok_inv hinit
    have hw0v := wire_val hw0
    obtain ⟨w1, hw1, hinit⟩ := bind_ok_inv hinit
    have hw1v := wire_val hw1
    obtain ⟨a0, ha0, hinit⟩ := bind_ok_inv hinit
    have ⟨_, ha0val⟩ := array_update_ok opts.sack a0 0#usize { left := w0, right := w1 } ha0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hinit)
    have hmax_ge1 : 1 ≤ max_blocks.val := hmax_pos
    obtain ⟨hout1_ge, hout1_eq, hsack0⟩ :=
      fill_sack_loop_aux c.recv.early.len.val (lw.view c.recv.early.rows)
        { opts with sack := a0 } opts2 max_blocks c.recv.early.len first 1#usize out1 0#usize
        (by simp) hfirst_lt (by simp) (by simp) hmax_ge1 (by simp) hloop
    have hout1_lt256 : out1.val < 256 := by rw [hout1_eq]; omega
    have hslen_val : slen.val = out1.val := by
      rw [hslen_eq]
      have hc : (UScalar.cast .U8 out1).val = out1.val % 2 ^ 8 := by
        simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]; rfl
      rw [hc]
      exact Nat.mod_eq_of_lt (by omega)
    subst hopts'
    dsimp only
    rw [hslen_val, hsack0]
    dsimp only
    have hslen4 : opts.sack.val.length = 4 := opts.sack.property
    change a0.val = opts.sack.val.set 0 { left := w0, right := w1 } at ha0val
    have hblk0 : a0.val[0]? = some { left := w0, right := w1 } := by
      rw [ha0val, List.getElem?_set_self (by omega)]
    rw [hblk0]
    refine ⟨by rw [hout1_eq]; exact Nat.min_le_right _ _,
            by rw [hout1_eq]; exact Nat.min_le_left _ _,
            fun _ => ⟨hout1_ge, { left := w0, right := w1 }, rfl,
                      by dsimp only; rw [hw0v, ← hr0eq, hfirst_val],
                      by dsimp only; rw [hw1v, ← hr0eq, hfirst_val]⟩⟩

/-! ## 4. `plan_resend_sack_rfc` and `plan_resend_rfc` (RFC 5681 §3.2 / RFC 6582 §3.2 / RFC 6675) -/

/-- RFC 5681 §3.2 / RFC 6582 §3.2 / RFC 6675: `output.Conn.plan_first` plans a
retransmission of at most `send_mss` octets lying within `[send.una, send.max]`
(when `send.una ≤ send.max`); when SACKed ranges are held with an unsacked hole
`[h_start, h_end)` at or after `max una (min rxt max)` (the first position past
`HighRxt`), it retransmits selectively from `h_start` within `[h_start, h_end)`.
The scoreboard is read through the storage, whose law is `lw`. -/
theorem plan_resend_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (pl : output.Plan)
    (hle : c.send.una.val ≤ c.send.max.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok pl) :
    pl.text.val ≤ c.agreed.send_mss.val ∧
    c.send.una.val ≤ pl.seq.val ∧
    pl.seq.val + pl.text.val ≤ c.send.max.val ∧
    (0 < c.sacked.len.val →
      ∀ frm h_start h_end,
        frm.val = max c.send.una.val (min c.send_cold.rxt.val c.send.max.val) →
        assemble.first_hole (lw.view c.sacked.rows) c.sacked.len frm c.send.max =
          ok (h_start, h_end) →
        h_start.val < h_end.val →
        pl.seq = h_start ∧ pl.seq.val + pl.text.val ≤ h_end.val) := by
  unfold output.Conn.plan_first at h
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  have hmv := min64_val hm
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  have hfrmv := max64_val hfrm
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hhole
  rw [lw.as_ref, bind_ok] at hhole
  obtain ⟨h1, h2, h3, -⟩ :=
    early_first_hole_spec _ c.sacked.len frm c.send.max hs he (by omega) hhole
  obtain ⟨⟨start, avail⟩, hpair, h⟩ := bind_ok_inv h
  obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
  have hdm_le : dm.val ≤ c.agreed.send_mss.val := by
    unfold output.Conn.data_mss at hdm
    simp only [lift, bind_ok] at hdm
    split at hdm
    · obtain rfl := ok_inj hdm; exact Nat.le_refl _
    · unfold output.Conn.data_mss_cold at hdm
      obtain ⟨_, _, hdm⟩ := bind_ok_inv hdm
      simp only [lift, bind_ok] at hdm
      split at hdm
      · obtain rfl := ok_inj hdm; exact Nat.le_refl _
      · obtain ⟨_, _, hdm⟩ := bind_ok_inv hdm
        obtain ⟨extra, _, hdm⟩ := bind_ok_inv hdm
        have := sub0_val hdm; omega
  obtain ⟨text, htext, h⟩ := bind_ok_inv h
  have htext_val := min64_val htext
  have hpl_fields : pl.seq = start ∧ pl.text = text := by
    unfold output.Conn.plan_again at h
    obtain ⟨fin, -, h⟩ := bind_ok_inv h
    obtain ⟨flags, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨flags1, -, h⟩ := bind_ok_inv h
      have hpl := ok_inj h
      rw [← hpl]; exact ⟨rfl, rfl⟩
    · have hpl := ok_inj h
      rw [← hpl]; exact ⟨rfl, rfl⟩
  rw [hpl_fields.1, hpl_fields.2]
  split at hpair
  · rename_i hcond
    have hltv : hs.val < he.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
    obtain ⟨_, _, hpair⟩ := bind_ok_inv hpair
    obtain ⟨_, _, hpair⟩ := bind_ok_inv hpair
    obtain ⟨held, _, hpair⟩ := bind_ok_inv hpair
    obtain ⟨diff, hdiff, hpair⟩ := bind_ok_inv hpair
    have hdiffv := (sub_ok he hs diff hdiff).2
    obtain ⟨av, hav, hpair⟩ := bind_ok_inv hpair
    have havv := min64_val hav
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hpair)
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro _ frm' hs' he' hfrm' hhole' _
    have hfrm_eq : frm' = frm := UScalar.eq_of_val_eq (by omega)
    subst hfrm_eq
    rw [hhole] at hhole'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hhole')
    exact ⟨rfl, by omega⟩
  · rename_i hcond
    obtain ⟨i, hi, hpair⟩ := bind_ok_inv hpair
    have hiv := sub0_val hi
    obtain ⟨_, _, hpair⟩ := bind_ok_inv hpair
    obtain ⟨av, hav, hpair⟩ := bind_ok_inv hpair
    have havv := min64_val hav
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hpair)
    refine ⟨by omega, Nat.le_refl _, by omega, ?_⟩
    intro hlen_pos frm' hs' he' hfrm' hhole' hlt'
    have hfrm_eq : frm' = frm := UScalar.eq_of_val_eq (by omega)
    subst hfrm_eq
    rw [hhole] at hhole'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hhole')
    have hboth : (decide (c.sacked.len > 0#usize) && decide (hs < he)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlen_pos, hlt'⟩
    exact absurd hboth hcond

/-- RFC 6675 §5 step C / RFC 5681 §3.2: `output.Conn.plan_resend` is
`output.Conn.plan_lost` (`NextSeg` rule 1, which may have no segment to give)
when the lost segments are owed (`Resend.Lost`), and otherwise always the
segment of `output.Conn.plan_first`. -/
theorem plan_resend_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    output.Conn.plan_resend iR iM eR eM c =
      (match c.resend with
        | conn.Resend.Lost => output.Conn.plan_lost iR iM eR eM c
        | _ => do
          let p ← output.Conn.plan_first iR iM eR eM c
          ok (some p)) := by
  have eta : ∀ r, c.resend = r → ({ c with resend := r } : conn.Conn B E) = c := by
    intro r hr; subst hr; rfl
  unfold output.Conn.plan_resend
  cases hr : c.resend <;> simp [eta _ hr]

/-! ## 5. `retransmit_timeout_clears_sack_rfc` (RFC 2018 §5.1 / RFC 6298 §3 / RFC 3168 §6.1.2) -/

/-- RFC 2018 §5.1 (`TimeoutResendOk`), RFC 6298 §3 (Karn), and RFC 3168 §6.1.2:
`output.Conn.retransmit_timeout` always clears the SACK scoreboard
(`sacked.len = 0`), and unless the R2 threshold aborts and closes the
connection, it clears Karn RTT tracking (`karn.active = false`), releases any
ECN timer hold (`ecn.timer_hold = false`), resets `resend = .No` and
`send.next` to `iss` (in SYN states) or `una` (otherwise), and marks `cwr_owed`
with `reduced_until = send.max` when ECN is agreed. -/
theorem retransmit_timeout_clears_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64)
    (h : output.Conn.retransmit_timeout iR iM eR eM c now = ok c') :
    c'.sacked.len = 0#usize ∧
    ((c'.state = conn.State.Closed ∧ c'.reports.close = conn.CloseReport.Aborted) ∨
     (c'.karn.active = false ∧
      c'.ecn.timer_hold = false ∧
      c'.resend = conn.Resend.No ∧
      c'.send.next = (if c.send.una = c.send.iss then c.send.iss else c.send.una) ∧
      (c.agreed.ecn = conn.Ecn.On →
        c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max))) := by
  unfold output.Conn.retransmit_timeout at h
  obtain ⟨since, -, h⟩ := bind_ok_inv h
  obtain ⟨elapsed, -, h⟩ := bind_ok_inv h
  obtain ⟨r2, -, h⟩ := bind_ok_inv h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨r, -, h⟩ := bind_ok_inv h
    obtain ⟨r1, -, h⟩ := bind_ok_inv h
    obtain ⟨e, -, h⟩ := bind_ok_inv h
    obtain ⟨e1, he1, h⟩ := bind_ok_inv h
    unfold assemble.Runs.clear at he1
    have he1' := ok_inj he1
    unfold arrive.Conn.close_row at h
    simp only [lift, bind_ok] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    have hc' := ok_inj h
    rw [← hc', ← he1']
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨b1, b2, r⟩, -, h⟩ := bind_ok_inv h
    obtain ⟨e, he, h⟩ := bind_ok_inv h
    unfold assemble.Runs.clear at he
    have he' := ok_inj he
    obtain ⟨⟨e1, b3⟩, hecn, h⟩ := bind_ok_inv h
    have hb3_iff : b3 = true ↔ c.agreed.ecn = conn.Ecn.On := by
      cases hce : c.agreed.ecn <;> rw [hce] at hecn
      · have := (Prod.mk.inj (ok_inj hecn)).2; subst this; simp
      · have := (Prod.mk.inj (ok_inj hecn)).2; subst this; simp
    obtain ⟨⟨b4, ru⟩, hcw, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨flight, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨cc, cb⟩, -, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ hself1
    obtain ⟨rtt', -, h⟩ := bind_ok_inv h
    obtain ⟨next', hnext', h⟩ := bind_ok_inv h
    obtain ⟨i2, -, h⟩ := bind_ok_inv h
    obtain ⟨t1, -, h⟩ := bind_ok_inv h
    obtain ⟨rto, -, h⟩ := bind_ok_inv h
    obtain ⟨i4, -, h⟩ := bind_ok_inv h
    have hc' := ok_inj h
    have hnext_eq : next' = (if c.send.una = c.send.iss then c.send.iss else c.send.una) := by
      rw [hm] at hnext'
      dsimp only at hnext'
      by_cases hs : c.send.una = c.send.iss <;> simp [hs] at hnext' ⊢ <;> exact hnext'.symm
    rw [← hc', hm, ← he']
    refine ⟨rfl, Or.inr ⟨rfl, rfl, rfl, hnext_eq, ?_⟩⟩
    intro hecn_on
    have hb3 : b3 = true := hb3_iff.mpr hecn_on
    simp only [hb3, ↓reduceIte] at hcw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcw)
    exact ⟨rfl, rfl⟩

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

/-- RFC 3168 §6.1.4: `conn.Conn.tx_tos` leaves `c.tos` unchanged when ECN is
off; when ECN is on, it preserves the 6-bit Diffserv field (`tos &&& 252`) and
marks ECT(0) (`tos &&& 3 = 2`) iff the segment carries fresh non-SYN, non-RST
data (`text > 0`, no SYN/RST, `seq ≥ send.max`, `send.window > 0`), otherwise
Not-ECT (`0`). -/
theorem tx_tos_ecn_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seq text : U64) (flags tos : U8)
    (h : conn.Conn.tx_tos iR iM eR eM c seq text flags = ok tos) :
    (c.agreed.ecn = conn.Ecn.Off → tos = (c.tos &&& 252#u8)) ∧
    (c.agreed.ecn = conn.Ecn.On →
      (tos &&& 252#u8) = (c.tos &&& 252#u8) ∧
      ((tos &&& 3#u8) = 2#u8 ↔
        (0 < text.val ∧
         (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
         c.send.max.val ≤ seq.val ∧
         0 < c.send.window.val)) ∧
      (¬ (0 < text.val ∧
          (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
          c.send.max.val ≤ seq.val ∧
          0 < c.send.window.val) →
        (tos &&& 3#u8) = 0#u8)) := by
  unfold conn.Conn.tx_tos at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases hecn : c.agreed.ecn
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
          (seq >= c.send.max)) && (c.send.window > 0#u64)) = true ↔
        (0 < text.val ∧ (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
          c.send.max.val ≤ seq.val ∧ 0 < c.send.window.val) := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq, decide_eq_true_eq]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    split at h
    · rename_i hfresh
      have hf := hcond_iff.mp hfresh
      have htos := ok_inj h
      rw [← htos]
      refine ⟨u8_and_252_or_2_and_252 c.tos,
              ⟨fun _ => hf, fun _ => u8_and_252_or_2_and_3 c.tos⟩,
              fun hnf => absurd hf hnf⟩
    · rename_i hnotfresh
      have hnf : ¬ (0 < text.val ∧ (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
          c.send.max.val ≤ seq.val ∧ 0 < c.send.window.val) := fun hf => hnotfresh (hcond_iff.mpr hf)
      have htos := ok_inj h
      rw [← htos]
      refine ⟨u8_and_252_and_252 c.tos,
              ⟨fun h2 => by
                rw [u8_and_252_and_3] at h2
                exact absurd h2 (by decide),
               fun hf => absurd hf hnf⟩,
              fun _ => u8_and_252_and_3 c.tos⟩

/-! ## 7. `handle_ece_rfc` (RFC 3168 §6.1.2 / RFC 5681 / RFC 9438 §4.6) -/

/-- RFC 3168 §§5, 6.1.2, RFC 5681, and RFC 9438 §4.6: `arrive.Conn.handle_ece`:
* when `cwnd ≤ mss`, always sets `timer_hold = true`, monotonically arms
  `timers.retransmit ≥ saturating_add now rto` (`EceTimerOk`, RFC 3168 §6.1.2),
  and sets `cwr_owed = true` / `reduced_until = send.max` if `reduced_until ≤ una`;
* when `cwnd > mss` and `una < reduced_until`, leaves the connection unchanged;
* when `cwnd > mss` and `reduced_until ≤ una`, sets `cwr_owed = true` and
  `reduced_until = send.max`, and monotonically lowers `cwnd` and `ssthresh`
  (`c'.cwnd ≤ c.cwnd`, `c'.ssthresh ≤ c.ssthresh`) via Reno or CUBIC. -/
theorem handle_ece_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok c') :
    (c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
      (c.ecn.reduced_until.val ≤ c.send.una.val →
        c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
      ∃ rto, conn.Conn.rto_ms iR iM eR eM c = ok rto ∧
        (c.timers.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add c.now rto).val > c.timers.retransmit.val →
          c'.timers.retransmit = core.num.U64.saturating_add c.now rto ∧
          c'.timers.wake.val ≤ c'.timers.retransmit.val) ∧
        (c.timers.retransmit ≠ seq.FAR →
          (core.num.U64.saturating_add c.now rto).val ≤ c.timers.retransmit.val →
          c'.timers = c.timers)) ∧
    (c.congestion.mss.val < c.congestion.cwnd.val →
      (c.send.una.val < c.ecn.reduced_until.val → c' = c) ∧
      (c.ecn.reduced_until.val ≤ c.send.una.val →
        c'.ecn.cwr_owed = true ∧
        c'.ecn.reduced_until = c.send.max ∧
        c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
        c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧
        (c.cc.algorithm = congestion.Algorithm.Reno →
          c'.congestion.cwnd.val = max (c.congestion.cwnd.val / 2) c.congestion.mss.val ∧
          c'.congestion.ssthresh.val =
            min (min c.congestion.ssthresh.val
              (TcpProtoSpec.lossThreshold (c.send.max.val - c.send.una.val) c.congestion.mss.val))
              (max (c.congestion.cwnd.val / 2) c.congestion.mss.val)) ∧
        (c.cc.algorithm = congestion.Algorithm.Cubic →
          ∃ s_rfc : TcpProtoSpec.Cubic.State,
            TcpProtoSpec.Cubic.EceDecreaseOk cubicState⟦c⟧ ((c.send.max.val - c.send.una.val : Nat) : ℝ) s_rfc ∧
            s_rfc.wMax - 1 < (c'.cc.cubic.w_max.val : ℝ) ∧ (c'.cc.cubic.w_max.val : ℝ) ≤ s_rfc.wMax ∧
            (c'.cc.cubic.cwnd_prior.val : ℝ) = s_rfc.cwndPrior ∧
            (c'.congestion.cwnd.val : ℝ) ≤ s_rfc.cwnd ∧
            (c'.congestion.ssthresh.val : ℝ) ≤ s_rfc.ssthresh ∧
            c'.cc.cubic.epoch_active = false))) := by
  unfold arrive.Conn.handle_ece at h
  split at h
  · rename_i hcwnd_le
    have hcwnd_lev : c.congestion.cwnd.val ≤ c.congestion.mss.val := hcwnd_le
    obtain ⟨rto, hrto, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    obtain ⟨⟨c2, b, i1, c1⟩, hbi, h⟩ := bind_ok_inv h
    obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
    have hrto_c : conn.Conn.rto_ms iR iM eR eM c = ok rto := by
      rw [rto_ms_congr_rtt iR iM eR eM c _ rfl]; exact hrto
    refine ⟨fun _ => ?_, fun hgt => by omega⟩
    have hst : self1.ecn.timer_hold = true ∧
        self1.send = c.send ∧ self1.ecn.reduced_until = c.ecn.reduced_until ∧
        ((c.timers.retransmit = seq.FAR ∨
            (core.num.U64.saturating_add c.now rto).val > c.timers.retransmit.val →
            self1.timers.retransmit = core.num.U64.saturating_add c.now rto ∧
            self1.timers.wake.val ≤ self1.timers.retransmit.val) ∧
          (c.timers.retransmit ≠ seq.FAR →
            (core.num.U64.saturating_add c.now rto).val ≤ c.timers.retransmit.val →
            self1.timers = c.timers)) := by
      split at hself1
      · rename_i hcond
        obtain ⟨t, ht_eq, hret, hwake⟩ := set_retransmit_spec iR iM eR eM _ _ _ hself1
        rw [ht_eq]
        refine ⟨rfl, rfl, rfl, fun _ => ⟨hret, by rw [hret]; exact hwake⟩, fun hnf hle => ?_⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with hfar | hgt
        · exact absurd hfar hnf
        · have : c.timers.retransmit.val < (core.num.U64.saturating_add c.now rto).val := hgt
          omega
      · rename_i hcond
        have heq := ok_inj hself1
        subst heq
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
        refine ⟨rfl, rfl, rfl, fun hor => ?_, fun _ _ => rfl⟩
        rcases hor with hfar | hgt
        · exact absurd hfar hcond.1
        · exact absurd (show core.num.U64.saturating_add c.now rto > c.timers.retransmit from hgt) hcond.2
    rw [hm]
    refine ⟨hst.1, fun hge => ?_, rto, hrto_c, hst.2.2.2.1, hst.2.2.2.2⟩
    have hge1 : self1.send.una ≥ self1.ecn.reduced_until := by
      show self1.ecn.reduced_until.val ≤ self1.send.una.val
      rw [hst.2.1, hst.2.2.1]; exact hge
    simp only [hge1, ↓reduceIte] at hbi
    obtain ⟨_, -, hbi⟩ := bind_ok_inv hbi
    obtain ⟨_, -, hbi⟩ := bind_ok_inv hbi
    have heq := ok_inj hbi
    exact ⟨(Prod.mk.inj (Prod.mk.inj heq).2).1.symm,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm.trans (hst.2.1 ▸ rfl)⟩
  · rename_i hcwnd_gt
    have hcwnd_gtv : c.congestion.mss.val < c.congestion.cwnd.val := by
      have : ¬ (c.congestion.cwnd.val ≤ c.congestion.mss.val) := hcwnd_gt; omega
    refine ⟨fun hle => by omega, fun _ => ?_⟩
    split at h
    · rename_i hlt
      have hltv : c.send.una.val < c.ecn.reduced_until.val := hlt
      exact ⟨fun _ => (ok_inj h).symm, fun hge => by omega⟩
    · rename_i hge
      have hgev : c.ecn.reduced_until.val ≤ c.send.una.val := by
        have : ¬ (c.send.una.val < c.ecn.reduced_until.val) := hge; omega
      obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
      unfold congestion.flight at hflight
      have hfv := sub0_val hflight
      obtain ⟨⟨ci, ci1, ci2, ci3, cr, ci4, ci5, cr1, cb_out⟩, halgo, h⟩ := bind_ok_inv h
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
      rw [hm]
      refine ⟨fun hlt => by omega, fun _ => ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
      · cases hca : c.cc.algorithm <;> rw [hca] at halgo
        · obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
          obtain ⟨nc, hnc, halgo⟩ := bind_ok_inv halgo
          obtain ⟨th, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i8, -, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hcw : ci = nc := (Prod.mk.inj heq).1.symm
          have hi6v := (div_ok c.congestion.cwnd 2#u64 i6 hi6).2
          have hncv := max64_val hnc
          rw [hcw, hncv, hi6v]
          exact Nat.max_le.mpr ⟨Nat.div_le_self _ _, by omega⟩
        · obtain ⟨⟨c1, cb⟩, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, -, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hcw : ci = i6 := (Prod.mk.inj heq).1.symm
          have hi6v := min64_val hi6
          rw [hcw, hi6v]; exact Nat.min_le_left _ _
      · cases hca : c.cc.algorithm <;> rw [hca] at halgo
        · obtain ⟨i6, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨nc, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨th, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, hi7, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i8, hi8, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hss : ci1 = i8 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
          have hi7v := min64_val hi7
          have hi8v := min64_val hi8
          rw [hss, hi8v, hi7v]
          exact le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
        · obtain ⟨⟨c1, cb⟩, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i6, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, hi7, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hss : ci1 = i7 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
          have hi7v := min64_val hi7
          rw [hss, hi7v]; exact Nat.min_le_left _ _
      · intro hreno
        rw [hreno] at halgo
        obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
        have hi6v := (div_ok c.congestion.cwnd 2#u64 i6 hi6).2
        obtain ⟨nc, hnc, halgo⟩ := bind_ok_inv halgo
        have hncv := max64_val hnc
        obtain ⟨th, hth, halgo⟩ := bind_ok_inv halgo
        have hthv := loss_threshold_val flight c.congestion.mss th hth
        obtain ⟨i7, hi7, halgo⟩ := bind_ok_inv halgo
        have hi7v := min64_val hi7
        obtain ⟨i8, hi8, halgo⟩ := bind_ok_inv halgo
        have hi8v := min64_val hi8
        have heq := ok_inj halgo
        have hcw : ci = nc := (Prod.mk.inj heq).1.symm
        have hss : ci1 = i8 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
        dsimp only
        rw [hcw, hss, hi8v, hi7v, hncv, hi6v, hthv, hfv]
        exact ⟨rfl, rfl⟩
      · intro hcubic
        rw [hcubic] at halgo
        obtain ⟨⟨c1, cb⟩, hc1, halgo⟩ := bind_ok_inv halgo
        obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
        obtain ⟨i7, hi7, halgo⟩ := bind_ok_inv halgo
        have hi6v := min64_val hi6
        have hi7v := min64_val hi7
        have heq := ok_inj halgo
        have hcw : ci = i6 := (Prod.mk.inj heq).1.symm
        have hss : ci1 = i7 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
        have hcb : cb_out = cb := by
          simp only [Prod.mk.injEq] at heq
          exact heq.2.2.2.2.2.2.2.2.symm
        have hece := TcpLayerCubic.cubic_on_ece_rfc c.congestion c1 c.cc.cubic cb flight hc1
        rw [hfv] at hece
        obtain ⟨s_rfc, h1, h2, h3, h4, _, h6, _, h8, _, _, h11⟩ := hece
        refine ⟨s_rfc, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hcb] using h2
        · simpa [hcb] using h3
        · simpa [hcb] using h4
        · have hle : ci.val ≤ c1.cwnd.val := by rw [hcw, hi6v]; exact Nat.min_le_right _ _
          exact le_trans (by exact_mod_cast hle) h6
        · have hle : ci1.val ≤ c1.ssthresh.val := by rw [hss, hi7v]; exact Nat.min_le_right _ _
          exact le_trans (by exact_mod_cast hle) h8
        · simpa [hcb] using h11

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
    (h : ce_of network d = ok b) :
    b = true ↔
      (2 ≤ d.packet.val.length ∧
       match (generalizing := false) network with
       | .V6 _ _ =>
         (((d.packet.val[0]!).val % 16) * 16 + (d.packet.val[1]!).val / 16) % 4 = 3
       | .V4 _ _ =>
         (d.packet.val[1]!).val % 4 = 3) := by
  cases network with
  | V4 _ _ =>
    unfold ce_of at h
    dsimp only at h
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
    unfold ce_of at h
    dsimp only at h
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

private theorem u8_and_bit_ne_zero (f m : U8) (k : Nat) (hm : m.val = 2 ^ k) :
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

private theorem u8_and_bit_eq_zero (f m : U8) (k : Nat) (hm : m.val = 2 ^ k) :
    decide (f &&& m = 0#u8) = !f.val.testBit k := by
  have h := u8_and_bit_ne_zero f m k hm
  cases htb : f.val.testBit k <;> rw [htb] at h
  · have : f &&& m = 0#u8 := by simpa using h
    simp [this]
  · have : f &&& m ≠ 0#u8 := by simpa using h
    simp [this]

private theorem testBit_or_u8 (a b : U8) (k : Nat) :
    (a ||| b).val.testBit k = (a.val.testBit k || b.val.testBit k) := by
  rw [UScalar.val_or, Nat.testBit_or]

private theorem flags_ofNat_syn (x : U8) : (TcpProtoSpec.Flags.ofNat x.val).syn = x.val.testBit 1 := rfl
private theorem flags_ofNat_ack (x : U8) : (TcpProtoSpec.Flags.ofNat x.val).ack = x.val.testBit 4 := rfl
private theorem flags_ofNat_ece (x : U8) : (TcpProtoSpec.Flags.ofNat x.val).ece = x.val.testBit 6 := rfl
private theorem flags_ofNat_cwr (x : U8) : (TcpProtoSpec.Flags.ofNat x.val).cwr = x.val.testBit 7 := rfl

private theorem urg_preserves_ecn_syn_ack (f : U8) :
    ((f ||| arrive.URG).val.testBit 1 = f.val.testBit 1) ∧
    ((f ||| arrive.URG).val.testBit 4 = f.val.testBit 4) ∧
    ((f ||| arrive.URG).val.testBit 6 = f.val.testBit 6) ∧
    ((f ||| arrive.URG).val.testBit 7 = f.val.testBit 7) := by
  have h1 : arrive.URG.val.testBit 1 = false := by simp [arrive.URG]; decide
  have h4 : arrive.URG.val.testBit 4 = false := by simp [arrive.URG]; decide
  have h6 : arrive.URG.val.testBit 6 = false := by simp [arrive.URG]; decide
  have h7 : arrive.URG.val.testBit 7 = false := by simp [arrive.URG]; decide
  simp only [testBit_or_u8, h1, h4, h6, h7, Bool.or_false, and_self]

/-- RFC 3168 §§6.1.1–6.1.2: `output.Conn.outgoing` sets ECN header bits on
outgoing segments:
* Active SYN (`syn = true`, `ack = false`) with `ecn.enabled = .On`: sets both
  `ECE` and `CWR` (RFC 3168 §6.1.1 ECN-setup SYN).
* Passive SYN-ACK (`syn = true`, `ack = true`, `cwr = false`) with
  `agreed.ecn = .On`: sets `ECE` and keeps `CWR = false` (RFC 3168 §6.1.1
  ECN-setup SYN-ACK).
* Established ACK (`syn = false`, `ack = true`) with `agreed.ecn = .On` and
  `ecn.ece_owed = true`: sets `ECE` (RFC 3168 §6.1.3).
* Established fresh data (`syn = false`, `text > 0`, `seq ≥ send.max`,
  `send.window > 0`) with `agreed.ecn = .On` and `ecn.cwr_owed = true`: sets
  `CWR` (RFC 3168 §6.1.2). -/
theorem ecn_syn_flags_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (out : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok out) :
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = true →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).ack = false →
      c.ecn.enabled = conn.Ecn.On →
      (TcpProtoSpec.Flags.ofNat out.flags.val).syn = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ack = false ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).cwr = true) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = true →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).ack = true →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).cwr = false →
      c.agreed.ecn = conn.Ecn.On →
      (TcpProtoSpec.Flags.ofNat out.flags.val).syn = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ack = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).cwr = false) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = false →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).ack = true →
      c.agreed.ecn = conn.Ecn.On →
      c.ecn.ece_owed = true →
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = false →
      c.agreed.ecn = conn.Ecn.On →
      c.ecn.cwr_owed = true →
      0 < pl.text.val →
      c.send.max.val < min (UScalar.max .U64) (pl.seq.val + pl.text.val) →
      0 < c.send.window.val →
      (TcpProtoSpec.Flags.ofNat out.flags.val).cwr = true) := by
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨self1, ack⟩, hself1, h⟩ := bind_ok_inv h
  have hself1_eq : self1 = c := by
    split at hself1
    · obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
      exact (Prod.mk.inj (ok_inj hself1)).1.symm
    · exact (Prod.mk.inj (ok_inj hself1)).1.symm
  subst self1
  obtain ⟨⟨e, ecn_on⟩, hecn_on, h⟩ := bind_ok_inv h
  obtain ⟨⟨e1, ecn_en⟩, hecn_en, h⟩ := bind_ok_inv h
  have hecn_on_eq : ecn_on = true ↔ c.agreed.ecn = conn.Ecn.On := by
    cases hc : c.agreed.ecn <;> rw [hc] at hecn_on
    · have := (Prod.mk.inj (ok_inj hecn_on)).2; subst this; simp
    · have := (Prod.mk.inj (ok_inj hecn_on)).2; subst this; simp
  have hecn_en_eq : ecn_en = true ↔ c.ecn.enabled = conn.Ecn.On := by
    cases hc : c.ecn.enabled <;> rw [hc] at hecn_en
    · have := (Prod.mk.inj (ok_inj hecn_en)).2; subst this; simp
    · have := (Prod.mk.inj (ok_inj hecn_en)).2; subst this; simp
  obtain ⟨⟨s, flags⟩, hflags, h⟩ := bind_ok_inv h
  obtain ⟨⟨flags1, urgent⟩, hurg, h⟩ := bind_ok_inv h
  obtain ⟨seqw, -, h⟩ := bind_ok_inv h
  obtain ⟨opts, -, h⟩ := bind_ok_inv h
  have hout := ok_inj h
  have hout_flags : out.flags = flags1 := by rw [← hout]
  have hurg_bits :
      flags1.val.testBit 1 = flags.val.testBit 1 ∧
      flags1.val.testBit 4 = flags.val.testBit 4 ∧
      flags1.val.testBit 6 = flags.val.testBit 6 ∧
      flags1.val.testBit 7 = flags.val.testBit 7 := by
    split at hurg
    · obtain ⟨_, _, hurg⟩ := bind_ok_inv hurg
      obtain ⟨_, _, hurg⟩ := bind_ok_inv hurg
      have hfl := (Prod.mk.inj (ok_inj hurg)).1
      rw [← hfl]
      exact urg_preserves_ecn_syn_ack flags
    · have hfl := (Prod.mk.inj (ok_inj hurg)).1
      rw [← hfl]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hsyn_b : (pl.flags &&& arrive.SYN != 0#u8) = pl.flags.val.testBit 1 :=
    u8_and_bit_ne_zero pl.flags arrive.SYN 1 (by simp [arrive.SYN])
  have hack_b : (pl.flags &&& arrive.ACK != 0#u8) = pl.flags.val.testBit 4 :=
    u8_and_bit_ne_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK])
  have hack0_b : decide (pl.flags &&& arrive.ACK = 0#u8) = !pl.flags.val.testBit 4 :=
    u8_and_bit_eq_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK])
  simp only [flags_ofNat_syn, flags_ofNat_ack, flags_ofNat_ece, flags_ofNat_cwr,
             hout_flags, hurg_bits.1, hurg_bits.2.1, hurg_bits.2.2.1, hurg_bits.2.2.2]
  have hece_bits :
      arrive.ECE.val.testBit 1 = false ∧ arrive.ECE.val.testBit 4 = false ∧
      arrive.ECE.val.testBit 6 = true ∧ arrive.ECE.val.testBit 7 = false := by
    simp [arrive.ECE]; decide
  have hcwr_bits :
      arrive.CWR.val.testBit 1 = false ∧ arrive.CWR.val.testBit 4 = false ∧
      arrive.CWR.val.testBit 6 = false ∧ arrive.CWR.val.testBit 7 = true := by
    simp [arrive.CWR]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Active SYN with ECN enabled -> ECE | CWR
    intro hsyn hack hen
    have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = true := by rw [hsyn_b, hsyn]
    have hack0 : (pl.flags &&& arrive.ACK = 0#u8) := by
      have : decide (pl.flags &&& arrive.ACK = 0#u8) = true := by rw [hack0_b, hack]; rfl
      exact of_decide_eq_true this
    have hen' : ecn_en = true := hecn_en_eq.mpr hen
    simp only [hsyn', ↓reduceIte, lift, bind_ok, hack0, decide_true, hen', Bool.and_self] at hflags
    have hfl := (Prod.mk.inj (ok_inj hflags)).2
    rw [← hfl]
    simp only [testBit_or_u8, hsyn, hack, hece_bits, hcwr_bits, Bool.or_false, Bool.or_true,
               Bool.false_or, and_self]
  · -- Passive SYN-ACK with agreed.ecn = On -> ECE (and CWR unchanged = false)
    intro hsyn hack hcwr hon
    have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = true := by rw [hsyn_b, hsyn]
    have hack' : (pl.flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
    have hack_ne : ¬ (pl.flags &&& arrive.ACK = 0#u8) := by
      intro h0
      have : decide (pl.flags &&& arrive.ACK = 0#u8) = true := decide_eq_true h0
      rw [hack0_b, hack] at this; cases this
    have hon' : ecn_on = true := hecn_on_eq.mpr hon
    simp only [hsyn', ↓reduceIte, lift, bind_ok, hack_ne, decide_false, Bool.false_and,
               Bool.false_eq_true, hack', hon', Bool.and_self] at hflags
    have hfl := (Prod.mk.inj (ok_inj hflags)).2
    rw [← hfl]
    simp only [testBit_or_u8, hsyn, hack, hcwr, hece_bits, Bool.or_false, Bool.or_true, and_self]
  · -- Non-SYN ACK with agreed.ecn = On and ece_owed = true -> ECE
    intro hsyn hack hon hece
    have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
    have hack' : (pl.flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
    have hon' : ecn_on = true := hecn_on_eq.mpr hon
    simp only [hsyn', Bool.false_eq_true, ↓reduceIte, hon', lift, bind_ok, hece, hack',
               Bool.and_self] at hflags
    obtain ⟨f_out, hf_out, hflags⟩ := bind_ok_inv hflags
    have hfl := (Prod.mk.inj (ok_inj hflags)).2
    rw [← hfl]
    split at hf_out
    · have hf := ok_inj hf_out
      rw [← hf]
      simp only [testBit_or_u8, hece_bits, hcwr_bits, Bool.or_true, Bool.or_false]
    · have hf := ok_inj hf_out
      rw [← hf]
      simp only [testBit_or_u8, hece_bits, Bool.or_true]
  · -- Non-SYN segment with new data (`seq + text > send.max`) and cwr_owed = true -> CWR
    intro hsyn hon hcwr htext hseq hwin
    have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
    have hon' : ecn_on = true := hecn_on_eq.mpr hon
    simp only [hsyn', Bool.false_eq_true, ↓reduceIte, hon', lift, bind_ok] at hflags
    obtain ⟨flags_mid, _, hflags⟩ := bind_ok_inv hflags
    have hsat : (core.num.U64.saturating_add pl.seq pl.text) > c.send.max := by
      show c.send.max.val < (core.num.U64.saturating_add pl.seq pl.text).val
      rw [core.num.U64.saturating_add_val_eq]
      exact hseq
    have hcwr_cond :
        (((c.ecn.cwr_owed && (pl.text > 0#u64)) &&
            (core.num.U64.saturating_add pl.seq pl.text > c.send.max)) &&
          (c.send.window > 0#u64)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hcwr, htext⟩, hsat⟩, hwin⟩
    simp only [hcwr_cond, ↓reduceIte, bind_ok] at hflags
    have hfl := (Prod.mk.inj (ok_inj hflags)).2
    rw [← hfl]
    simp only [testBit_or_u8, hcwr_bits, Bool.or_true]

/-! ## 10. Bonus: `options_sack_rfc` (RFC 2018 §§2, 4) and `arrive_open_with_ce_ece_rfc` (RFC 3168 §6.1.3) -/

/-- RFC 2018 §§2, 4: `output.Conn.options` sets `Sack-Permitted` on active SYN
and on SYN-ACK when SACK was agreed, and on established ACKs with held early
runs when SACK was agreed emits SACK blocks bounded by 3 (with Timestamps) or 4
(without Timestamps) with the triggering block first. The rows are read
through the storage, whose law is `lw`. -/
theorem options_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (flags : U8) (opts : fictionet_proto_tcp.segment.Summary)
    (h : output.Conn.options iR iM eR eM c flags false = ok opts) :
    ((TcpProtoSpec.Flags.ofNat flags.val).syn = true →
      (opts.sack_permitted = fictionet_proto_tcp.segment.Permitted.Yes ↔
        ((TcpProtoSpec.Flags.ofNat flags.val).ack = false ∨ c.agreed.sack = conn.Sack.On))) ∧
    ((TcpProtoSpec.Flags.ofNat flags.val).syn = false →
      (TcpProtoSpec.Flags.ofNat flags.val).ack = true →
      c.agreed.sack = conn.Sack.On →
      0 < c.recv.early.len.val →
      1 ≤ opts.sack_len.val ∧
      opts.sack_len.val ≤
        (match c.agreed.stamps with | conn.Stamps.On => 3 | conn.Stamps.Off => 4) ∧
      opts.sack_len.val ≤ c.recv.early.len.val ∧
      ∃ blk, opts.sack.val[0]? = some blk ∧
        blk.left.val =
          (row⟦(lw.view c.recv.early.rows).val,
            if c.recv_cold.early_last.val < c.recv.early.len.val
            then c.recv_cold.early_last.val else 0⟧.start).val % 4294967296 ∧
        blk.right.val =
          (row⟦(lw.view c.recv.early.rows).val,
            if c.recv_cold.early_last.val < c.recv.early.len.val
            then c.recv_cold.early_last.val else 0⟧.end).val % 4294967296) := by
  unfold output.Conn.options at h
  obtain ⟨opts0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s_st, stamps_on⟩, hst, h⟩ := bind_ok_inv h
  have hst_eq : s_st = c.agreed.stamps ∧ (stamps_on = true ↔ c.agreed.stamps = conn.Stamps.On) := by
    cases hc : c.agreed.stamps <;> rw [hc] at hst
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst); simp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst); simp
  simp only [lift, bind_ok] at h
  obtain ⟨opts1, -, h⟩ := bind_ok_inv h
  have hsyn_b : (flags &&& arrive.SYN != 0#u8) = flags.val.testBit 1 :=
    u8_and_bit_ne_zero flags arrive.SYN 1 (by simp [arrive.SYN])
  have hack_b : (flags &&& arrive.ACK != 0#u8) = flags.val.testBit 4 :=
    u8_and_bit_ne_zero flags arrive.ACK 4 (by simp [arrive.ACK])
  have hack0_b : decide (flags &&& arrive.ACK = 0#u8) = !flags.val.testBit 4 :=
    u8_and_bit_eq_zero flags arrive.ACK 4 (by simp [arrive.ACK])
  simp only [flags_ofNat_syn, flags_ofNat_ack]
  constructor
  · intro hsyn
    have hsyn' : (flags &&& arrive.SYN != 0#u8) = true := by rw [hsyn_b, hsyn]
    simp only [hsyn', ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨sack_on, hsack, h⟩ := bind_ok_inv h
    have hsack_iff : sack_on = true ↔ c.agreed.sack = conn.Sack.On := by
      cases hc : c.agreed.sack <;> rw [hc] at hsack
      · have := ok_inj hsack; subst this; simp
      · have := ok_inj hsack; subst this; simp
    have hcond_iff :
        ((true && decide (flags &&& arrive.ACK = 0#u8)) || sack_on) = true ↔
        (flags.val.testBit 4 = false ∨ c.agreed.sack = conn.Sack.On) := by
      rw [Bool.true_and, hack0_b, Bool.or_eq_true, hsack_iff]
      cases flags.val.testBit 4 <;> simp
    split at h
    · rename_i hyes
      have hopts := ok_inj h
      rw [← hopts]
      exact ⟨fun _ => hcond_iff.mp hyes, fun _ => rfl⟩
    · rename_i hno
      have hopts := ok_inj h
      rw [← hopts]
      refine ⟨(fun heq => by cases heq), fun hor => absurd (hcond_iff.mpr hor) hno⟩
  · intro hsyn hack hsack_on hlen_pos
    have hsyn' : (flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
    have hack' : (flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
    simp only [hsyn', Bool.false_eq_true, ↓reduceIte] at h
    have hcond : ((flags &&& arrive.ACK != 0#u8) &&
        decide (c.recv.early.len > 0#usize)) = true := by
      simp only [hack', Bool.true_and, decide_eq_true_eq]
      exact hlen_pos
    change (if ((flags &&& arrive.ACK != 0#u8) &&
        decide (c.recv.early.len > 0#usize)) = true then _ else _) = ok opts at h
    rw [hcond] at h
    simp only [↓reduceIte] at h
    obtain ⟨cap, hcap, h⟩ := bind_ok_inv h
    have hcap_val : cap.val = min c.recv.early.len.val
        (match c.agreed.stamps with | conn.Stamps.On => 3 | conn.Stamps.Off => 4) := by
      have hne0 : c.recv.early.len ≠ 0#usize := by
        intro h0; rw [h0] at hlen_pos; simp at hlen_pos
      unfold output.Conn.sack_blocks_cap at hcap
      simp only [hsack_on, hst_eq.1, hne0, bind_ok, decide_false, not_true_eq_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcap
      cases hc : c.agreed.stamps
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_ok] at hcap ⊢
        obtain ⟨raw, hraw, hcap⟩ := bind_ok_inv hcap
        obtain rfl := ok_inj hcap
        split at hraw
        · rename_i hlt; obtain rfl := ok_inj hraw
          have hltv : c.recv.early.len.val < 4 := hlt; omega
        · rename_i hge; obtain rfl := ok_inj hraw
          have hgev : ¬ (c.recv.early.len.val < 4) := hge; change 4 = min _ 4; omega
      · simp only [hc, ↓reduceIte, bind_ok] at hcap ⊢
        obtain ⟨raw, hraw, hcap⟩ := bind_ok_inv hcap
        obtain rfl := ok_inj hcap
        split at hraw
        · rename_i hlt; obtain rfl := ok_inj hraw
          have hltv : c.recv.early.len.val < 3 := hlt; omega
        · rename_i hge; obtain rfl := ok_inj hraw
          have hgev : ¬ (c.recv.early.len.val < 3) := hge; change 3 = min _ 3; omega
    have hcap_pos : 0 < cap.val := by cases hc : c.agreed.stamps <;> simp only [hc] at hcap_val <;> omega
    have hcap_le4 : cap.val ≤ 4 := by cases hc : c.agreed.stamps <;> simp only [hc] at hcap_val <;> omega
    have hcap_gt0 : cap > 0#usize := hcap_pos
    simp only [hcap_gt0, ↓reduceIte] at h
    obtain ⟨hb1, hb2, hb3⟩ := fill_sack_rfc iR iM eR eM lw _ opts1 opts cap hcap_pos hcap_le4 h
    dsimp only at hb1 hb2 hb3
    obtain ⟨hge1, hblk⟩ := hb3 hlen_pos
    exact ⟨hge1, by cases hc : c.agreed.stamps <;> simp only [hc] at hcap_val ⊢ <;> omega, hb2, hblk⟩

/-- RFC 3168 §6.1.3: when a non-RST segment marked with IP CE (`ce = true`)
arrives on an ECN-agreed connection in `arrive_open_with` (without TIME-WAIT
reopen), `c'.ecn.ece_owed = true` so subsequent ACKs echo `ECE`. -/
theorem arrive_open_with_ce_ece_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (now : U64)
    (reply : arrive.Reply)
    (hno_reopen : arrive.Conn.can_reopen_time_wait iR iM eR eM c seg = ok false)
    (hno_rst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = false)
    (h : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends true now = ok (reply, c')) :
    c'.agreed.ecn = conn.Ecn.On → c'.ecn.ece_owed = true := by
  unfold arrive.Conn.arrive_open_with at h
  rw [hno_reopen, bind_ok] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨has_ack, -, h⟩ := bind_ok_inv h
  obtain ⟨has_rst, hrst, h⟩ := bind_ok_inv h
  have hrst_f : has_rst = false := by
    unfold arrive.has at hrst
    simp only [lift, bind_ok] at hrst
    have h1 := ok_inj hrst
    have hb : (seg.flags &&& arrive.RST != 0#u8) = seg.flags.val.testBit 2 :=
      u8_and_bit_ne_zero seg.flags arrive.RST 2 (by simp [arrive.RST])
    have hrst_bit : seg.flags.val.testBit 2 = false := hno_rst
    rw [hb, hrst_bit] at h1
    exact h1.symm
  subst hrst_f
  obtain ⟨⟨s_sk, b1⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨rep, c2⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨e_ecn, b2⟩, hecn, h⟩ := bind_ok_inv h
  intro hc'_ecn
  cases hc2 : c2.agreed.ecn
  · rw [hc2] at hecn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hecn)
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    cases hc'_ecn
  · rw [hc2] at hecn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hecn)
    simp only [Bool.and_true, Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte] at h
    obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
    obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ hc3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    rw [hm]

end TcpLayerSackEcn
