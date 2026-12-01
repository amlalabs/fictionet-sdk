import FictionetLayerTcp
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import TcpLayerCubic
import Pool
import TcpLayerTier1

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
    ∃ m, c' = { c with incarnation := { c.incarnation with cold_mask := m } } := by
  exact TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h

private theorem set_retransmit_spec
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

private theorem rto_ms_congr_rtt
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c1 c2 : conn.Conn B E) (hrtt : c1.incarnation.rtt = c2.incarnation.rtt) :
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

private theorem used_contains_false_inv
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

private theorem used_distinct_le_len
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
    (h : output.Conn.fill_sack_loop0 recent opts max_blocks rows len used out r rlen =
      ok (opts', used', out')) :
    out.val ≤ out'.val ∧ out'.val ≤ max_blocks.val ∧
    (∀ p < out'.val, ∀ v, used'.val[p]? = some v → v.val < len.val) ∧
    (∀ p q, p < out'.val → q < out'.val → p ≠ q →
      ∀ vp vq, used'.val[p]? = some vp → used'.val[q]? = some vq → vp.val ≠ vq.val) ∧
    (1 ≤ out.val → opts'.sack.val[0]? = opts.sack.val[0]?) := by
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
    exact ⟨Nat.le_refl _, hout_le, hused_lt, hused_dist, fun _ => rfl⟩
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
        obtain ⟨_, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨l_w, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨r_w, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨a1, ha1, hstep⟩ := bind_ok_inv hstep
        have ⟨_, ha1val⟩ := array_update_ok opts.sack a1 out { left := l_w, right := r_w } ha1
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
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih { opts with sack := a1 } a2 out2 r1
          (by omega) (by omega) hlt' hdist' h
        refine ⟨by omega, h2, h3, h4, fun hge1 => ?_⟩
        have h0 : a1.val[0]? = opts.sack.val[0]? := by
          rw [ha1val, List.getElem?_set_ne (by omega)]
        exact (h5 (by omega)).trans h0
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
        exact ih opts used out r1 (by omega) hout_le hused_lt hused_dist h
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨Nat.le_refl _, hout_le, hused_lt, hused_dist, fun _ => rfl⟩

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
    (h : output.Conn.fill_sack_loop1 opts max_blocks rows len used out i =
      ok (opts', out')) :
    out.val ≤ out'.val ∧ out'.val ≤ max_blocks.val ∧ out'.val ≤ len.val ∧
    (1 ≤ out.val → opts'.sack.val[0]? = opts.sack.val[0]?) := by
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
    exact ⟨Nat.le_refl _, hout_le, used_distinct_le_len used out len (by omega) hused_lt hused_dist, fun _ => rfl⟩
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
        obtain ⟨_, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨l_w, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨r_w, _, hstep⟩ := bind_ok_inv hstep
        obtain ⟨a1, ha1, hstep⟩ := bind_ok_inv hstep
        have ⟨_, ha1val⟩ := array_update_ok opts.sack a1 out { left := l_w, right := r_w } ha1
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
        obtain ⟨h1, h2, h3, h4⟩ := ih { opts with sack := a1 } a2 out2 i1
          (by omega) (by omega) hlt' hdist' h
        refine ⟨by omega, h2, h3, fun hge1 => ?_⟩
        have h0 : a1.val[0]? = opts.sack.val[0]? := by
          rw [ha1val, List.getElem?_set_ne (by omega)]
        exact (h4 (by omega)).trans h0
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
        exact ih opts used out i1 (by omega) hout_le hused_lt hused_dist h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨Nat.le_refl _, hout_le, used_distinct_le_len used out len (by omega) hused_lt hused_dist, fun _ => rfl⟩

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
            then c.incarnation.recv_cold.early_last.val else 0⟧.end).val % 4294967296) := by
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
    obtain ⟨_, hout1_le, hlt1, hdist1, _⟩ := fill_sack_loop0_aux 4 c.incarnation.recv_cold.sack_recent
      (lw.view c.early.rows) opts opts2 max_blocks c.early.len
      (Array.repeat 4#usize c.early.len) used2 0#usize out1 0#usize c.incarnation.recv_cold.sack_recent_len
      (by simp) hmax_le (by simp) (fun p hp => by simp at hp) (fun p _ hp => by simp at hp) hloop0
    obtain ⟨_, hout2_le, hout2_len, _⟩ := fill_sack_loop1_aux c.early.len.val
      (lw.view c.early.rows) opts2 opts3 max_blocks c.early.len
      used2 out1 out2 0#usize (by simp) hmax_le hout1_le hlt1 hdist1 hloop1
    subst hopts'
    dsimp only
    rw [hcast out2 (by omega)]
    exact ⟨hout2_le, hout2_len, fun hpos => by omega⟩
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
    obtain ⟨hout1_ge, hout1_le, hlt1, hdist1, hsack0_0⟩ := fill_sack_loop0_aux 4 c.incarnation.recv_cold.sack_recent
      (lw.view c.early.rows) { opts with sack := a0 } opts2 max_blocks c.early.len
      u0 used2 1#usize out1 0#usize c.incarnation.recv_cold.sack_recent_len
      (by simp) hmax_le (by change 1 ≤ max_blocks.val; omega) hu0_lt hu0_dist hloop0
    obtain ⟨hout2_ge, hout2_le, hout2_len, hsack0_1⟩ := fill_sack_loop1_aux c.early.len.val
      (lw.view c.early.rows) opts2 opts3 max_blocks c.early.len
      used2 out1 out2 0#usize (by simp) hmax_le hout1_le hlt1 hdist1 hloop1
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
    (hle : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
    c.incarnation.send.una.val ≤ pl.seq.val ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val ∧
    ((c.incarnation.send.window = 0#u64 ∧ c.incarnation.send.next = c.incarnation.send.una ∧
        c.incarnation.send.una.val < c.incarnation.send.max.val ∧
        c.incarnation.congestion.recovery = .None ∧
        pl.seq = c.incarnation.send.una ∧ pl.text.val = 1) ∨
    (0 < c.sacked.len.val →
      ∀ frm h_start h_end,
        frm.val = max c.incarnation.send.una.val (min c.incarnation.send_cold.rxt.val c.incarnation.send.max.val) →
        assemble.first_hole (lw.view c.sacked.rows) c.sacked.len frm c.incarnation.send.max =
          ok (h_start, h_end) →
        h_start.val < h_end.val →
        pl.seq = h_start ∧ pl.seq.val + pl.text.val ≤ h_end.val)) := by
  have hdm_bound : ∀ (c' : conn.Conn B E) (dm : U64), c'.agreed = c.agreed →
      output.Conn.data_mss iR iM eR eM c' = ok dm → dm.val ≤ c.incarnation.agreed.send_mss.val := by
    intro c' dm hag hdm
    have hsm : c'.incarnation.agreed.send_mss = c.incarnation.agreed.send_mss := congrArg (·.send_mss) hag
    rw [← hsm]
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
  unfold output.Conn.plan_first at h
  obtain ⟨⟨r0, b0⟩, hr0, h⟩ := bind_ok_inv h
  obtain ⟨u0, -, h⟩ := bind_ok_inv h
  obtain ⟨d0, hd0, h⟩ := bind_ok_inv h
  split at h
  · -- The zero-window probe: one octet at SND.UNA.
    rename_i hc
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    have hd_le := hdm_bound _ d0 rfl hd0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hw, hn⟩, hum'⟩, hb0⟩, _⟩, hdpos⟩ := hc
    have hrec : c.incarnation.congestion.recovery = .None := by
      cases hrc : c.incarnation.congestion.recovery
      · rfl
      all_goals (rw [hrc] at hr0; simp at hr0; obtain ⟨_, hb⟩ := hr0; subst hb; cases hb0)
    have hd1 : 0 < d0.val := hdpos
    have hum'' : c.incarnation.send.una.val < c.incarnation.send.max.val := hum'
    refine ⟨?_, Nat.le_refl _, ?_, Or.inl ⟨hw, hn, hum'', hrec, rfl, rfl⟩⟩
    · show (1#u64).val ≤ _
      simp; omega
    · show c.incarnation.send.una.val + (1#u64).val ≤ _
      simp; omega
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  have hmv := min64_val hm
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  have hfrmv := max64_val hfrm
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hhole
  rw [lw.as_ref, bind_ok] at hhole
  obtain ⟨h1, h2, h3, -⟩ :=
    early_first_hole_spec _ c.sacked.len frm c.incarnation.send.max hs he (by omega) hhole
  obtain ⟨⟨start, avail⟩, hpair, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨room, _, h⟩ := bind_ok_inv h
  obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
  have hdm_le : dm.val ≤ c.incarnation.agreed.send_mss.val := by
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
  obtain ⟨text0, htext0, h⟩ := bind_ok_inv h
  have htext0_val := min64_val htext0
  obtain ⟨text, htext, h⟩ := bind_ok_inv h
  have htext_val : text.val ≤ min avail.val dm.val := by
    have := min64_val htext; omega
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · have hpl_eq : p = pl := Option.some.inj (ok_inj h)
    subst hpl_eq
    have hpl_fields : p.seq = start ∧ p.text = text := by
      unfold output.Conn.plan_again at hp
      obtain ⟨fin, -, hp⟩ := bind_ok_inv hp
      obtain ⟨flags, -, hp⟩ := bind_ok_inv hp
      split at hp
      · obtain ⟨flags1, -, hp⟩ := bind_ok_inv hp
        have hpl := ok_inj hp
        rw [← hpl]; exact ⟨rfl, rfl⟩
      · have hpl := ok_inj hp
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
      refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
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
      refine ⟨by omega, Nat.le_refl _, by omega, Or.inr ?_⟩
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

/-! ## 5. `retransmit_timeout_clears_sack_rfc` (RFC 2018 §5.1 / RFC 6298 §3 / RFC 3168 §6.1.2) -/

/-- RFC 2018 §5.1 (`TimeoutResendOk`), RFC 6298 §3 (Karn), and RFC 3168 §6.1.2:
An RTO with outstanding bytes clears the SACK scoreboard, Karn tracking,
and ECN timer hold. It resets the resend cursor and queues CWR when ECN is
agreed. An RTO waiting for the first segment to reach the lower layer instead
preserves the send and loss-recovery state, until R2 closes the row. -/
theorem retransmit_timeout_clears_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64)
    (h : output.Conn.retransmit_timeout iR iM eR eM c now = ok c') :
    (c.incarnation.state = conn.State.SynReceived ∧
      (c'.incarnation.state = conn.State.TimeWait ∨ c'.incarnation.state = conn.State.Listen ∨
        (c'.incarnation.state = conn.State.Closed ∧ c'.reports.close = conn.CloseReport.Normal))) ∨
    (c'.sacked.len = 0#usize ∧
     ((c'.incarnation.state = conn.State.Closed ∧ c'.reports.close = conn.CloseReport.Aborted) ∨
      (c'.incarnation.karn.active = false ∧
       c'.incarnation.ecn.timer_hold = false ∧
       (c'.incarnation.resend = conn.Resend.No ∨
         (c'.incarnation.resend = conn.Resend.First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
           c.incarnation.send.window = 0#u64)) ∧
       c'.incarnation.send.next = (if c.incarnation.send.una = c.incarnation.send.iss then c.incarnation.send.iss else c.incarnation.send.una) ∧
       (¬ (c.incarnation.send.una ≠ c.incarnation.send.iss ∧ c.incarnation.send.window = 0#u64) →
         c.incarnation.agreed.ecn = conn.Ecn.On →
         c'.incarnation.ecn.cwr_owed = true ∧ c'.incarnation.ecn.reduced_until = c.incarnation.send.max)))) ∨
    (c.incarnation.send.max = c.incarnation.send.una ∧ c'.incarnation.state = c.incarnation.state ∧ c'.sacked = c.sacked ∧
      c'.incarnation.karn = c.incarnation.karn ∧
      c'.incarnation.ecn = { c.incarnation.ecn with reduced_until :=
        (TcpLayerTier1.waitingFirstReducedUntil c.send (decide (c.send.una = c.send.iss))) } ∧
      c'.incarnation.resend = c.incarnation.resend ∧
      c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.congestion = c.incarnation.congestion) := by
  unfold output.Conn.retransmit_timeout at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have fields : cleared = { c with incarnation := { c.incarnation with
      cold_mask := cleared.cold_mask, send_cold := cleared.send_cold } } := by
    unfold conn.Conn.clear_limited_transmit at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun]
  rw [fields] at h
  dsimp only at h
  obtain ⟨since, -, h⟩ := bind_ok_inv h
  obtain ⟨elapsed, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, r2⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, b1, b2, _, r⟩, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨s_st, b3⟩, hst_eq, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hs_eq : s_st = c.incarnation.state ∧ (b3 = true ↔ c.incarnation.state = .SynReceived) := by
      cases hcst : c.incarnation.state <;> rw [hcst] at hst_eq <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst_eq) <;> simp
    obtain ⟨rfl, hb3_iff⟩ := hs_eq
    obtain ⟨hasSaved, readSaved, h⟩ := bind_ok_inv h
    split at h
    · rename_i hrtw
      simp only [Bool.and_eq_true] at hrtw
      have hsynr : c.incarnation.state = .SynReceived := hb3_iff.mp hrtw.1.1
      rw [hrtw.2] at readSaved
      have hsome : c.reopen.saved.isSome = true := by
        cases hs : c.reopen.saved <;> simp [conn.ReopenState.has_saved, hs] at readSaved ⊢
      obtain ⟨saved, hs⟩ := Option.isSome_iff_exists.mp hsome
      unfold arrive.Conn.restore_time_wait_at at h
      obtain ⟨self1, hrtw_eq, h⟩ := bind_ok_inv h
      unfold arrive.Conn.restore_time_wait at hrtw_eq
      simp only [hs, lift, bind_ok, ring.Ring.clear, assemble.Runs.clear] at hrtw_eq
      obtain ⟨_, -, hrtw_eq⟩ := bind_ok_inv hrtw_eq
      obtain ⟨settled, settledRun, hrtw_eq⟩ := bind_ok_inv hrtw_eq
      have hsettled : settled.incarnation.state = .TimeWait := by
        unfold alive.Conn.settle_idle at settledRun
        simp only [lift, bind_ok] at settledRun
        split at settledRun <;> rw [← ok_inj settledRun]
      obtain ⟨self1', hself1', hrtw_eq⟩ := bind_ok_inv hrtw_eq
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM settled self1' hself1'
      have hs1_eq := ok_inj hrtw_eq
      obtain ⟨b4, -, h⟩ := bind_ok_inv h
      split at h
      · unfold arrive.Conn.close_row at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
        have hc' := ok_inj h
        rw [← hc']
        exact Or.inl ⟨hsynr, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · have hc' := ok_inj h
        rw [← hc', ← hs1_eq, hm]
        exact Or.inl ⟨hsynr, Or.inl hsettled⟩
    · obtain ⟨b4, hb4_eq, h⟩ := bind_ok_inv h
      have hb4_iff : b4 = true ↔ c.incarnation.state = .SynReceived := by
        cases hcst : c.incarnation.state <;> rw [hcst] at hb4_eq <;> simp [← ok_inj hb4_eq]
      obtain ⟨⟨o_op, b5⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · rename_i hlis
        have hsynr : c.incarnation.state = .SynReceived := hb4_iff.mp (by simp only [Bool.and_eq_true] at hlis; exact hlis.1)
        unfold arrive.Conn.listen_again at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        have hc' := ok_inj h
        rw [← hc']
        exact Or.inl ⟨hsynr, Or.inr (Or.inl rfl)⟩
      · obtain ⟨r1, -, h⟩ := bind_ok_inv h
        obtain ⟨r3, -, h⟩ := bind_ok_inv h
        obtain ⟨r4, -, h⟩ := bind_ok_inv h
        obtain ⟨r5, hr5, h⟩ := bind_ok_inv h
        unfold assemble.Runs.clear at hr5
        have hr5' := ok_inj hr5
        unfold arrive.Conn.close_row at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
        have hc' := ok_inj h
        rw [← hc', ← hr5']
        exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
  · by_cases waiting : c.incarnation.send.max = c.incarnation.send.una
    · simp only [waiting, ↓reduceIte, output.Conn.backoff_waiting_first, uncurry_apply_pair] at h
      have marker := TcpLayerTier1.waiting_first_ecn_read c.send (decide (c.send.una = c.send.iss))
      rw [show c.send.max = c.send.una from waiting] at marker
      rw [marker, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, h1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, _, u1⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ h1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, h2, h⟩ := bind_ok_inv h
          obtain ⟨_, _, u2⟩ := TcpLayerTier1.keep_alive_due_update iR iM eR eM _ _ _ h2
          obtain ⟨_, _, _, u3⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ h
          rw [u3, u2, u1]
          exact Or.inr (Or.inr ⟨waiting, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        · rw [← ok_inj h, u1]
          exact Or.inr (Or.inr ⟨waiting, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · rw [← ok_inj h]
        exact Or.inr (Or.inr ⟨waiting, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · simp only [waiting, ite_false] at h
      obtain ⟨e, he, h⟩ := bind_ok_inv h
      unfold assemble.Runs.clear at he
      have he' := ok_inj he
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨p1, p2⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨beyond, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨ag, cg, b3, cc', _⟩, hcong, h⟩ := bind_ok_inv h
      obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ hself1
      obtain ⟨rtt', -, h⟩ := bind_ok_inv h
      obtain ⟨next', hnext', h⟩ := bind_ok_inv h
      obtain ⟨i2, -, h⟩ := bind_ok_inv h
      obtain ⟨t1, ht1, h⟩ := bind_ok_inv h
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      obtain ⟨i4, -, h⟩ := bind_ok_inv h
      have hc' := ok_inj h
      have hres : t1 = conn.Resend.No ∨ (t1 = conn.Resend.First ∧
          c.incarnation.send.una ≠ c.incarnation.send.iss ∧ c.incarnation.send.window = 0#u64) := by
        split at ht1
        · rename_i hcz
          obtain rfl := ok_inj ht1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcz
          exact Or.inr ⟨rfl, hcz.1.1, hcz.1.2⟩
        · obtain rfl := ok_inj ht1
          exact Or.inl rfl
      have hnext_eq : next' = (if c.incarnation.send.una = c.incarnation.send.iss then c.incarnation.send.iss else c.incarnation.send.una) := by
        rw [hm] at hnext'
        dsimp only at hnext'
        by_cases hs : c.incarnation.send.una = c.incarnation.send.iss <;> simp [hs] at hnext' ⊢ <;> exact hnext'.symm
      rw [← hc', hm, ← he']
      refine Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, hres, hnext_eq, ?_⟩⟩)
      intro hnot_zwp hecn_on
      have hzwp_f : ¬ (decide ¬(c.incarnation.send.una = c.incarnation.send.iss) && decide (c.incarnation.send.window = 0#u64)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hnot_zwp
      have hzwp_g : ¬ (decide ¬(c.incarnation.send.una = c.incarnation.send.iss) &&
          decide (c.incarnation.send.window = 0#u64) && decide ¬(beyond = true)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hzwp_f ⊢
        exact fun h => hzwp_f h.1
      simp only [hzwp_g, ↓reduceIte] at hcong
      obtain ⟨⟨e1, b4⟩, hecn, hcong⟩ := bind_ok_inv hcong
      rw [hecn_on] at hecn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hecn)
      obtain ⟨b5, hcw, hcong⟩ := bind_ok_inv hcong
      simp only [↓reduceIte] at hcw
      obtain rfl := ok_inj hcw
      obtain ⟨_, -, hcong⟩ := bind_ok_inv hcong
      obtain ⟨⟨_, _⟩, -, hcong⟩ := bind_ok_inv hcong
      obtain ⟨_, -, hcong⟩ := bind_ok_inv hcong
      have hpair := ok_inj hcong
      simp only [Prod.mk.injEq] at hpair
      exact ⟨hpair.2.2.1.symm, rfl⟩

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

/-! ## 7. `handle_ece_rfc` (RFC 3168 §6.1.2 / RFC 5681 / RFC 9438 §4.6) -/

/-- RFC 3168 §§5, 6.1.2, RFC 5681, and RFC 9438 §4.6: handle at most one
ECE response per window of transmitted data. A sent FIN contributes a
sequence number but no data. When the prior reduction is still outstanding
or there is no new data beyond the marker, the connection is unchanged.
Otherwise set CWR and advance the marker to the data end. At the minimum
window, hold the retransmit timer. Above it, reduce the congestion window
and threshold according to Reno or CUBIC. While our SYN is unacknowledged
(SND.UNA = ISS) nothing we sent was ECN-Capable (§6.1.1), so the connection
is unchanged. -/
theorem handle_ece_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok c') :
    let dataEnd := match c.incarnation.send.fin with
      | .Sent _ => core.num.U64.saturating_sub c.incarnation.send.max 1#u64
      | _ => c.incarnation.send.max
    ((c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val ∨ dataEnd.val ≤ c.incarnation.ecn.reduced_until.val) → c' = c) ∧
    (c.incarnation.send.una ≠ c.incarnation.send.iss →
      c.incarnation.ecn.reduced_until.val ≤ c.incarnation.send.una.val → c.incarnation.ecn.reduced_until.val < dataEnd.val →
      c'.incarnation.ecn.cwr_owed = true ∧
      c'.incarnation.ecn.reduced_until = dataEnd ∧
      (c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val →
        c'.incarnation.ecn.timer_hold = true ∧
        ∃ rto, conn.Conn.rto_ms iR iM eR eM c = ok rto ∧
          ((c.incarnation.timers.retransmit = seq.FAR ∧ c.incarnation.ecn.timer_hold = false) ∨
            (core.num.U64.saturating_add c.now rto).val > c.incarnation.timers.retransmit.val →
            c'.incarnation.timers.retransmit = core.num.U64.saturating_add c.now rto ∧
            c'.incarnation.timers.wake.val ≤ c'.incarnation.timers.retransmit.val) ∧
          ((c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true) →
            (core.num.U64.saturating_add c.now rto).val ≤ c.incarnation.timers.retransmit.val →
            c'.incarnation.timers = c.incarnation.timers)) ∧
      (c.incarnation.congestion.mss.val < c.incarnation.congestion.cwnd.val →
        c'.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.cwnd.val ∧
        c'.incarnation.congestion.ssthresh.val ≤ c.incarnation.congestion.ssthresh.val ∧
        (c.settings.algorithm = congestion.Algorithm.Reno →
          c'.incarnation.congestion.cwnd.val = max (c.incarnation.congestion.cwnd.val / 2) c.incarnation.congestion.mss.val ∧
          c'.incarnation.congestion.ssthresh.val =
            min (min c.incarnation.congestion.ssthresh.val
              (TcpProtoSpec.lossThreshold (c.incarnation.send.max.val - c.incarnation.send.una.val) c.incarnation.congestion.mss.val))
              (max (c.incarnation.congestion.cwnd.val / 2) c.incarnation.congestion.mss.val)) ∧
        (c.settings.algorithm = congestion.Algorithm.Cubic →
          ∃ s_rfc : TcpProtoSpec.Cubic.State,
            TcpProtoSpec.Cubic.EceDecreaseOk cubicState⟦c⟧ ((c.incarnation.send.max.val - c.incarnation.send.una.val : Nat) : ℝ) s_rfc ∧
            s_rfc.wMax - 1 < (c'.incarnation.cc.cubic.w_max.val : ℝ) ∧ (c'.incarnation.cc.cubic.w_max.val : ℝ) ≤ s_rfc.wMax ∧
            (c'.incarnation.cc.cubic.cwnd_prior.val : ℝ) = s_rfc.cwndPrior ∧
            (c'.incarnation.congestion.cwnd.val : ℝ) ≤ s_rfc.cwnd ∧
            (c'.incarnation.congestion.ssthresh.val : ℝ) ≤ s_rfc.ssthresh ∧
            c'.incarnation.cc.cubic.epoch_active = false))) ∧
    (c.incarnation.send.una = c.incarnation.send.iss → c' = c) := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rename_i hguard
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard
    refine ⟨fun _ => (ok_inj h).symm, fun hne h1 h2 => ?_, fun _ => (ok_inj h).symm⟩
    change c.incarnation.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd c.incarnation.send).val at h2
    rcases hguard with (hi | hl) | hd
    · exact absurd hi hne
    · have hl' : c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val := hl
      omega
    · have hd' : (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤ c.incarnation.ecn.reduced_until.val := hd
      omega
  · rename_i hnoguard
    have hnotg : ¬ (c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤ c.incarnation.ecn.reduced_until.val) := by
      intro hg; apply hnoguard
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hg with hg | hg
      · exact Or.inl (Or.inr hg)
      · exact Or.inr hg
    have hnoiss : c.incarnation.send.una ≠ c.incarnation.send.iss := by
      intro hi; apply hnoguard
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inl hi)
    obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
    unfold congestion.flight at hflight
    have hfv := sub0_val hflight
    refine ⟨fun hg => absurd hg hnotg, fun _ _ _ => ?_, fun hi => absurd hi hnoiss⟩
    split at h
    · rename_i hcwnd_le
      have hcwnd_lev : c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val := hcwnd_le
      obtain ⟨rto, hrto, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
      obtain ⟨⟨i1, cc1⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
      have hrto_c : conn.Conn.rto_ms iR iM eR eM c = ok rto := by
        rw [rto_ms_congr_rtt iR iM eR eM c _ rfl]; exact hrto
      have hst : self1.ecn.cwr_owed = true ∧ self1.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.incarnation.send ∧
          self1.ecn.timer_hold = true ∧
          (((c.incarnation.timers.retransmit = seq.FAR ∧ c.incarnation.ecn.timer_hold = false) ∨
              (core.num.U64.saturating_add c.now rto).val > c.incarnation.timers.retransmit.val →
              self1.timers.retransmit = core.num.U64.saturating_add c.now rto ∧
              self1.timers.wake.val ≤ self1.timers.retransmit.val) ∧
            ((c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true) →
              (core.num.U64.saturating_add c.now rto).val ≤ c.incarnation.timers.retransmit.val →
              self1.timers = c.incarnation.timers)) := by
        split at hself1
        · rename_i hcond
          obtain ⟨t, ht_eq, hret, hwake⟩ := set_retransmit_spec iR iM eR eM _ _ _ hself1
          rw [ht_eq]
          refine ⟨rfl, rfl, rfl, fun _ => ⟨hret, by rw [hret]; exact hwake⟩, fun hnf hle => ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at hcond
          rcases hcond with ⟨hfar, notHeld⟩ | hgt
          · rcases hnf with finite | held
            · exact (finite hfar).elim
            · exact (notHeld held).elim
          · have : c.incarnation.timers.retransmit.val < (core.num.U64.saturating_add c.now rto).val := hgt
            omega
        · rename_i hcond
          have heq := ok_inj hself1
          subst heq
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', not_or] at hcond
          refine ⟨rfl, rfl, rfl, fun hor => ?_, fun _ _ => rfl⟩
          rcases hor with hfar | hgt
          · exact (hcond.1 ⟨hfar.1, by simp [hfar.2]⟩).elim
          · exact absurd (show core.num.U64.saturating_add c.now rto > c.incarnation.timers.retransmit from hgt) hcond.2
      rw [hm]
      exact ⟨hst.1, hst.2.1, fun _ => ⟨hst.2.2.1, rto, hrto_c, hst.2.2.2.1, hst.2.2.2.2⟩, fun hgt => by omega⟩
    · rename_i hcwnd_gt
      have hcwnd_gtv : c.incarnation.congestion.mss.val < c.incarnation.congestion.cwnd.val := by
        have : ¬ (c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val) := hcwnd_gt; omega
      obtain ⟨⟨ci, ci1, ci2, ci3, cr, ci4, ci5, cr1, cb_out⟩, halgo, h⟩ := bind_ok_inv h
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
      rw [hm]
      refine ⟨rfl, rfl, fun hle => by omega, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · cases hca : c.settings.algorithm <;> rw [hca] at halgo
        · obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
          obtain ⟨nc, hnc, halgo⟩ := bind_ok_inv halgo
          obtain ⟨th, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i8, -, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hcw : ci = nc := (Prod.mk.inj heq).1.symm
          have hi6v := (div_ok c.incarnation.congestion.cwnd 2#u64 i6 hi6).2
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
      · cases hca : c.settings.algorithm <;> rw [hca] at halgo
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
        have hi6v := (div_ok c.incarnation.congestion.cwnd 2#u64 i6 hi6).2
        obtain ⟨nc, hnc, halgo⟩ := bind_ok_inv halgo
        have hncv := max64_val hnc
        obtain ⟨th, hth, halgo⟩ := bind_ok_inv halgo
        have hthv := loss_threshold_val flight c.incarnation.congestion.mss th hth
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
        have hcb : cb_out.cubic = cb := by
          simp only [Prod.mk.injEq] at heq
          exact congrArg conn.Cc.cubic heq.2.2.2.2.2.2.2.2.symm
        have hece := TcpLayerCubic.cubic_on_ece_rfc c.incarnation.congestion c1 c.incarnation.cc.cubic cb flight hc1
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
      c.incarnation.ecn.enabled = conn.Ecn.On →
      (TcpProtoSpec.Flags.ofNat out.flags.val).syn = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ack = false ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).cwr = true) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = true →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).ack = true →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).cwr = false →
      c.incarnation.agreed.ecn = conn.Ecn.On →
      (TcpProtoSpec.Flags.ofNat out.flags.val).syn = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ack = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).cwr = false) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = false →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).ack = true →
      c.incarnation.agreed.ecn = conn.Ecn.On →
      c.incarnation.ecn.ece_owed = true →
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = false →
      c.incarnation.agreed.ecn = conn.Ecn.On →
      c.incarnation.ecn.cwr_owed = true →
      0 < pl.text.val →
      c.incarnation.send.max.val < min (UScalar.max .U64) (pl.seq.val + pl.text.val) →
      0 < c.incarnation.send.window.val →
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
  have hecn_on_eq : ecn_on = true ↔ c.incarnation.agreed.ecn = conn.Ecn.On := by
    cases hc : c.incarnation.agreed.ecn <;> rw [hc] at hecn_on
    · have := (Prod.mk.inj (ok_inj hecn_on)).2; subst this; simp
    · have := (Prod.mk.inj (ok_inj hecn_on)).2; subst this; simp
  have hecn_en_eq : ecn_en = true ↔ c.incarnation.ecn.enabled = conn.Ecn.On := by
    cases hc : c.incarnation.ecn.enabled <;> rw [hc] at hecn_en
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
    have hsat : (core.num.U64.saturating_add pl.seq pl.text) > c.incarnation.send.max := by
      show c.incarnation.send.max.val < (core.num.U64.saturating_add pl.seq pl.text).val
      rw [core.num.U64.saturating_add_val_eq]
      exact hseq
    have hcwr_cond :
        (((c.incarnation.ecn.cwr_owed && (pl.text > 0#u64)) &&
            (core.num.U64.saturating_add pl.seq pl.text > c.incarnation.send.max)) &&
          (c.incarnation.send.window > 0#u64)) = true := by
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
        ((TcpProtoSpec.Flags.ofNat flags.val).ack = false ∨ c.incarnation.agreed.sack = conn.Sack.On))) ∧
    ((TcpProtoSpec.Flags.ofNat flags.val).syn = false →
      (TcpProtoSpec.Flags.ofNat flags.val).ack = true →
      c.incarnation.agreed.sack = conn.Sack.On →
      0 < c.early.len.val →
      12 ≤ c.incarnation.agreed.send_mss.val →
      1 ≤ opts.sack_len.val ∧
      opts.sack_len.val ≤
        (match c.incarnation.agreed.stamps with | conn.Stamps.On => 3 | conn.Stamps.Off => 4) ∧
      opts.sack_len.val ≤ c.early.len.val ∧
      ∃ blk, opts.sack.val[0]? = some blk ∧
        blk.left.val =
          (row⟦(lw.view c.early.rows).val,
            if c.incarnation.recv_cold.early_last.val < c.early.len.val
            then c.incarnation.recv_cold.early_last.val else 0⟧.start).val % 4294967296 ∧
        blk.right.val =
          (row⟦(lw.view c.early.rows).val,
            if c.incarnation.recv_cold.early_last.val < c.early.len.val
            then c.incarnation.recv_cold.early_last.val else 0⟧.end).val % 4294967296) := by
  unfold output.Conn.options at h
  obtain ⟨opts0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s_st, stamps_on⟩, hst, h⟩ := bind_ok_inv h
  have hst_eq : s_st = c.incarnation.agreed.stamps ∧ (stamps_on = true ↔ c.incarnation.agreed.stamps = conn.Stamps.On) := by
    cases hc : c.incarnation.agreed.stamps <;> rw [hc] at hst
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst); simp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst); simp
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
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
    have hsack_iff : sack_on = true ↔ c.incarnation.agreed.sack = conn.Sack.On := by
      cases hc : c.incarnation.agreed.sack <;> rw [hc] at hsack
      · have := ok_inj hsack; subst this; simp
      · have := ok_inj hsack; subst this; simp
    have hcond_iff :
        ((true && decide (flags &&& arrive.ACK = 0#u8)) || sack_on) = true ↔
        (flags.val.testBit 4 = false ∨ c.incarnation.agreed.sack = conn.Sack.On) := by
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
  · intro hsyn hack hsack_on hlen_pos hmss
    have hsyn' : (flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
    have hack' : (flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
    simp only [hsyn', Bool.false_eq_true, ↓reduceIte] at h
    have hcond : ((flags &&& arrive.ACK != 0#u8) &&
        decide (c.early.len > 0#usize)) = true := by
      simp only [hack', Bool.true_and, decide_eq_true_eq]
      exact hlen_pos
    change (if ((flags &&& arrive.ACK != 0#u8) &&
        decide (c.early.len > 0#usize)) = true then _ else _) = ok opts at h
    rw [hcond] at h
    simp only [↓reduceIte] at h
    obtain ⟨cap, hcap, h⟩ := bind_ok_inv h
    have hcap_bounds : 1 ≤ cap.val ∧ cap.val ≤
        min c.early.len.val
          (match c.incarnation.agreed.stamps with | conn.Stamps.On => 3 | conn.Stamps.Off => 4) := by
      have hne0 : c.early.len ≠ 0#usize := by
        intro h0; rw [h0] at hlen_pos; simp at hlen_pos
      unfold output.Conn.sack_blocks_cap at hcap
      simp only [hsack_on, hst_eq.1, hne0, bind_ok, decide_false, not_true_eq_false,
        Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcap
      cases hc : c.incarnation.agreed.stamps
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_ok] at hcap ⊢
        obtain ⟨raw, hraw, hcap⟩ := bind_ok_inv hcap
        have hraw_eq : raw.val = min c.early.len.val 4 := by
          split at hraw
          · rename_i hlt; obtain rfl := ok_inj hraw
            have hltv : c.early.len.val < 4 := hlt; omega
          · rename_i hge; obtain rfl := ok_inj hraw
            have hgev : ¬ (c.early.len.val < 4) := hge; change 4 = min _ 4; omega
        have hge12 : c.incarnation.agreed.send_mss ≥ 12#u64 := hmss
        simp only [hge12, ↓reduceIte] at hcap
        obtain ⟨fit, hfit, hcap⟩ := bind_ok_inv hcap
        obtain ⟨sub, hsub, hfit⟩ := bind_ok_inv hfit
        have hsubv : sub.val = c.incarnation.agreed.send_mss.val - 4 := (sub_ok c.incarnation.agreed.send_mss 4#u64 sub hsub).2
        have hfitv : fit.val = sub.val / 8 := (div_ok sub 8#u64 fit hfit).2
        simp only [lift, bind_ok] at hcap
        split at hcap
        · rename_i hlt; obtain rfl := ok_inj hcap; omega
        · rename_i hge; obtain rfl := ok_inj hcap
          have hgev : ¬ ((UScalar.cast .U64 raw).val < fit.val) := hge
          have hrc : (UScalar.cast .U64 raw).val = raw.val := by
            rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
          have hfc : (UScalar.cast .Usize fit).val = fit.val := by
            rw [UScalar.cast_val_eq]; have hrb := raw.hBounds; simp only [UScalar.size, UScalarTy.numBits] at hrb ⊢; exact Nat.mod_eq_of_lt (by omega)
          rw [hfc]; omega
      · simp only [hc, ↓reduceIte, bind_ok] at hcap ⊢
        obtain ⟨raw, hraw, hcap⟩ := bind_ok_inv hcap
        have hraw_eq : raw.val = min c.early.len.val 3 := by
          split at hraw
          · rename_i hlt; obtain rfl := ok_inj hraw
            have hltv : c.early.len.val < 3 := hlt; omega
          · rename_i hge; obtain rfl := ok_inj hraw
            have hgev : ¬ (c.early.len.val < 3) := hge; change 3 = min _ 3; omega
        obtain ⟨fit, hfit, hcap⟩ := bind_ok_inv hcap
        have hfitv : fit.val = c.incarnation.agreed.send_mss.val / 8 := (div_ok c.incarnation.agreed.send_mss 8#u64 fit hfit).2
        simp only [lift, bind_ok] at hcap
        split at hcap
        · rename_i hlt; obtain rfl := ok_inj hcap; omega
        · rename_i hge; obtain rfl := ok_inj hcap
          have hgev : ¬ ((UScalar.cast .U64 raw).val < fit.val) := hge
          have hrc : (UScalar.cast .U64 raw).val = raw.val := by
            rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
          have hfc : (UScalar.cast .Usize fit).val = fit.val := by
            rw [UScalar.cast_val_eq]; have hrb := raw.hBounds; simp only [UScalar.size, UScalarTy.numBits] at hrb ⊢; exact Nat.mod_eq_of_lt (by omega)
          rw [hfc]; omega
    have hcap_pos : 0 < cap.val := by omega
    have hcap_le4 : cap.val ≤ 4 := by cases hc : c.incarnation.agreed.stamps <;> simp only [hc] at hcap_bounds <;> omega
    have hcap_gt0 : cap > 0#usize := hcap_pos
    simp only [hcap_gt0, ↓reduceIte] at h
    obtain ⟨hb1, hb2, hb3⟩ := fill_sack_rfc iR iM eR eM lw _ opts1 opts cap hcap_pos hcap_le4 h
    dsimp only at hb1 hb2 hb3
    obtain ⟨hge1, hblk⟩ := hb3 hlen_pos
    exact ⟨hge1, by cases hc : c.incarnation.agreed.stamps <;> simp only [hc] at hcap_bounds ⊢ <;> omega, hb2, hblk⟩

private theorem arm_idle_ecn_eq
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

private theorem heard_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64) (h : alive.Conn.heard iR iM eR eM c now = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.agreed = c.incarnation.agreed ∧ c'.reopen = c.reopen := by
  unfold alive.Conn.heard at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · have h1 := arm_idle_ecn_eq iR iM eR eM _ c' h; exact h1
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

private theorem note_timestamp_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (seg : arrive.Seg) (h : arrive.Conn.note_timestamp iR iM eR eM c seg = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.agreed = c.incarnation.agreed ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.note_timestamp at h
  cases hst : seg.stamps with
  | none => rw [hst] at h; rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  | some p =>
    rw [hst] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩)
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

private theorem note_urgent_ecn_eq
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

private theorem write_uncovered_ecn_eq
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

private theorem record_sack_recent_ecn_eq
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

private theorem evict_highest_run_ecn_eq
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (h : arrive.Conn.evict_highest_run iR iM eR eM c = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.evict_highest_run at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> rw [← ok_inj h] <;> exact ⟨rfl, rfl⟩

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

private theorem arrive_fin_ecn_eq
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

private theorem join_early_held_ecn_eq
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

private theorem text_taken_ecn_eq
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

/-- A SYN-RECEIVED row with nothing sent past SND.UNA never answers an ACK
with `Go`: SEG.ACK past SND.MAX is dropped, and one at or below SND.UNA = SND.MAX
is reset. -/
private theorem arrive_ack_with_flat_not_go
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

/-- The SYN-RECEIVED row whose SYN,ACK has not gone is in SYN-RECEIVED with
SND.UNA = SND.MAX. -/
private theorem syn_ack_unsent_true
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (h : user.Conn.syn_ack_unsent iR iM eR eM c = ok true) :
    c.incarnation.state = .SynReceived ∧ c.incarnation.send.una = c.incarnation.send.max := by
  unfold user.Conn.syn_ack_unsent at h
  cases hs : c.incarnation.state <;> simp [hs] at h
  exact ⟨rfl, h.2.trans h.1.symm⟩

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

/-- Taking the options of a crossed segment without SYN leaves the ECN state
as it was. -/
private theorem crossing_syn_ack_ecn
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (sg : arrive.Seg) (windowScale : Option U8)
    (hno_syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM c sg windowScale = ok c') :
    c'.incarnation.ecn = c.incarnation.ecn := by
  unfold arrive.Conn.crossing_syn_ack at h
  cases hc : c.incarnation.send_cold.crossing <;>
    simp only [hc, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
  · rw [← ok_inj h]
  · rw [← ok_inj h]
  · have hsyn : arrive.has sg.flags arrive.SYN = ok false := by
      unfold arrive.has; simp only [lift, bind_ok]
      have hb : (sg.flags &&& arrive.SYN != 0#u8) = sg.flags.val.testBit 1 :=
        u8_and_bit_ne_zero sg.flags arrive.SYN 1 (by simp [arrive.SYN])
      have hbit : sg.flags.val.testBit 1 = false := hno_syn
      rw [hb, hbit]
    rw [hsyn, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ c' h
    rw [hm]

/-- Without the `Arrived` mark, taking a crossed SYN,ACK's options changes
nothing. -/
private theorem crossing_syn_ack_unmarked
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (windowScale : Option U8)
    (unmarked : c.incarnation.send_cold.crossing ≠ .Arrived) :
    arrive.Conn.crossing_syn_ack iR iM eR eM c sg windowScale = ok c := by
  unfold arrive.Conn.crossing_syn_ack
  cases hc : c.incarnation.send_cold.crossing
  case Arrived => exact absurd hc unmarked
  all_goals
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← hc]

/-- An awaited crossing has its crossing `Awaited`. -/
private theorem crossing_awaited_true
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (h : arrive.Conn.crossing_awaited iR iM eR eM c = ok true) :
    c.incarnation.send_cold.crossing = .Awaited := by
  unfold arrive.Conn.crossing_awaited at h
  cases hs : c.incarnation.state <;> cases hc : c.incarnation.send_cold.crossing <;>
    simp [hs, hc] at h ⊢

/-- RFC 3168 §§6.1.3, 6.1.5: when an acceptable, PAWS-valid, non-RST, non-SYN
segment marked with IP CE (`ce = true`) arrives on an ECN-agreed connection in
`arrive_open_with` (without TIME-WAIT reopen and without being rejected by ACK
validation), a processed ACK sets the ECE obligation. Without ACK, the silent
drop leaves the row unchanged. -/
theorem arrive_open_with_ce_ece_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (now : U64)
    (reply : arrive.Reply)
    (_hno_reopen : arrive.Conn.can_reopen_time_wait iR iM eR eM c seg = ok false)
    (hno_rst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = false)
    (hno_syn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hno_missing_ts : ¬ (c.incarnation.agreed.stamps = .On ∧ seg.stamps = none))
    (hpaws_ok : arrive.Conn.paws_rejects iR iM eR eM c seg = ok false)
    (hacc : ∃ len win, arrive.segment_length seg = ok len ∧
      conn.Conn.receive_window iR iM eR eM c = ok win ∧
      arrive.acceptable c.incarnation.recv.next win seg.seq len = ok true)
    (hack_go : (TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true →
      ∃ c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg decoded.options.sack decoded.options.sack_len = ok (.Go, c2) ∧
        c2.incarnation.agreed.ecn = .On ∧ c2.reopen.from_tw = false)
    (h : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends true now = ok (reply, c')) :
    c.incarnation.agreed.ecn = conn.Ecn.On →
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true → c'.incarnation.ecn.ece_owed = true) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = false → c' = c) := by
  intro hc_ecn
  have hscope : TcpLayerTier1.timeWaitSynScope c seg = false := by
    simp [TcpLayerTier1.timeWaitSynScope, hno_syn]
  unfold arrive.Conn.arrive_open_with at h
  simp only [TcpLayerTier1.time_wait_syn_freshness_rfc, hscope, Bool.false_eq_true,
    ↓reduceIte, bind_ok] at h
  obtain ⟨aw, haw, h⟩ := bind_ok_inv h
  obtain ⟨has_ack, hack_eq, h⟩ := bind_ok_inv h
  rw [hc_ecn] at h
  simp only [bind_ok, uncurry_apply_pair, Bool.true_and, Bool.or_true, ↓reduceIte] at h
  obtain ⟨⟨s_sk, _⟩, hs_eq, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hs_id : s_sk = c.incarnation.agreed.sack := by
    cases hsk : c.incarnation.agreed.sack <;> rw [hsk] at hs_eq <;> exact (Prod.mk.inj (ok_inj hs_eq)).1.symm
  subst hs_id
  have hag : ({ c.incarnation.agreed with sack := c.incarnation.agreed.sack, ecn := .On } : conn.Agreed) = c.incarnation.agreed := by
    cases h_ag : c.incarnation.agreed with
    | mk _ _ _ _ _ _ _ ecn_v =>
      rw [h_ag] at hc_ecn; dsimp only at hc_ecn; subst hc_ecn; rfl
  rw [hag] at h
  obtain ⟨⟨mid, rep⟩, hdisp, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨r1, s1⟩, hgw, hdisp⟩ := bind_ok_inv hdisp
  simp only [uncurry_apply_pair] at hdisp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hdisp)
  suffices core : ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true → s1.incarnation.ecn.ece_owed = true) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = false → s1 = c) by
    cases aw
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← (Prod.mk.inj (ok_inj h)).2]; exact core
    · simp only [↓reduceIte] at h
      obtain ⟨fin, hfin, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      refine ⟨fun ack => ?_, fun noAck => ?_⟩
      · rw [crossing_syn_ack_ecn iR iM eR eM _ _ _ _ hno_syn hfin]; exact core.1 ack
      · rw [core.2 noAck] at hfin
        have awaited := crossing_awaited_true iR iM eR eM c haw
        rw [crossing_syn_ack_unmarked iR iM eR eM c _ _ (by rw [awaited]; intro e; cases e)] at hfin
        exact (ok_inj hfin).symm
  change arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes decoded.options.sack decoded.options.sack_len true = ok (r1, s1) at hgw
  clear h
  replace h := hgw
  clear hgw
  unfold arrive.Conn.arrive_open_general_with at h
  obtain ⟨has_rst, hrst, h⟩ := bind_ok_inv h
  have hrst_f : has_rst = false := by
    unfold arrive.has at hrst; simp only [lift, bind_ok] at hrst
    have hb : (seg.flags &&& arrive.RST != 0#u8) = seg.flags.val.testBit 2 :=
      u8_and_bit_ne_zero seg.flags arrive.RST 2 (by simp [arrive.RST])
    have hbit : seg.flags.val.testBit 2 = false := hno_rst
    rw [hb, hbit] at hrst; exact (ok_inj hrst).symm
  subst hrst_f
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨u, hu, h⟩ := bind_ok_inv h
  obtain ⟨⟨s_st, b1⟩, hst_eq, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hst_id : s_st = c.incarnation.agreed.stamps ∧ (b1 = true ↔ c.incarnation.agreed.stamps = .On) := by
    cases hst : c.incarnation.agreed.stamps <;> rw [hst] at hst_eq <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst_eq) <;> simp
  obtain ⟨rfl, hb1_iff⟩ := hst_id
  have hmiss_f : (b1 && core.option.Option.is_none seg.stamps) = false := by
    cases hb1 : b1
    · rfl
    · cases hseg : seg.stamps
      · exact False.elim (hno_missing_ts ⟨hb1_iff.mp hb1, hseg⟩)
      · rfl
  simp only [hmiss_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  have hceq2 : ({ c with incarnation := { c.incarnation with
    agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps } } } : conn.Conn B E) = c := rfl
  rw [hceq2] at h
  obtain ⟨len, win, hlen, hwin, hacc_ok⟩ := hacc
  rw [hlen, bind_ok, hpaws_ok, bind_ok, hwin, bind_ok, hacc_ok, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨has_syn, hsyn, h⟩ := bind_ok_inv h
  have hsyn_f : has_syn = false := by
    unfold arrive.has at hsyn; simp only [lift, bind_ok] at hsyn
    have hb : (seg.flags &&& arrive.SYN != 0#u8) = seg.flags.val.testBit 1 :=
      u8_and_bit_ne_zero seg.flags arrive.SYN 1 (by simp [arrive.SYN])
    have hbit : seg.flags.val.testBit 1 = false := hno_syn
    rw [hb, hbit] at hsyn; exact (ok_inj hsyn).symm
  subst hsyn_f
  obtain ⟨has_ack2, hack2, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok, uncurry_apply_pair, not_true_eq_false, decide_false, Bool.not_true, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
  have hack_eq2 : has_ack2 = (TcpProtoSpec.Flags.ofNat seg.flags.val).ack := by
    unfold arrive.has at hack2; simp only [lift, bind_ok] at hack2
    have hb : (seg.flags &&& arrive.ACK != 0#u8) = seg.flags.val.testBit 4 :=
      u8_and_bit_ne_zero seg.flags arrive.ACK 4 (by simp [arrive.ACK])
    rw [hb] at hack2; exact (ok_inj hack2).symm
  cases ha : has_ack2
  · refine ⟨?_, fun _ => ?_⟩
    · intro ack
      rw [← hack_eq2, ha] at ack
      cases ack
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    exact (Prod.mk.inj (ok_inj h)).2.symm
  · refine ⟨fun _ => ?_, ?_⟩
    swap
    · intro noAck
      rw [← hack_eq2, ha] at noAck
      cases noAck
    simp only [ha, ↓reduceIte] at h
    obtain ⟨c2, hc2, hc2_ecn, hc2_ftw⟩ := hack_go (ha ▸ hack_eq2.symm)
    cases u
    case true =>
      obtain ⟨state, flat⟩ := syn_ack_unsent_true iR iM eR eM c hu
      exact (arrive_ack_with_flat_not_go iR iM eR eM c c2 seg _ _ state flat hc2).elim
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [hc2, bind_ok] at h
    simp only [uncurry_apply_pair, bind_ok, ↓reduceIte] at h
    obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
    have h3 := heard_ecn_eq iR iM eR eM c2 c3 c2.now hc3
    obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
    have h4 : c4.incarnation.agreed = c3.incarnation.agreed ∧ c4.reopen = c3.reopen := by
      obtain ⟨⟨s1, b7⟩, hs1, hc4⟩ := bind_ok_inv hc4
      simp only [uncurry_apply_pair] at hc4
      have hs1_id : s1 = c3.incarnation.agreed.stamps := by
        cases hst : c3.incarnation.agreed.stamps <;> rw [hst] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
      subst hs1_id
      split at hc4
      · have ht := note_timestamp_ecn_eq iR iM eR eM _ c4 _ hc4
        exact ⟨ht.2.1, ht.2.2⟩
      · rw [← ok_inj hc4]; exact ⟨rfl, rfl⟩
    have hc4_ecn : c4.incarnation.agreed.ecn = .On := by rw [h4.1, h3.2.1, hc2_ecn]
    have hc4_ftw : c4.reopen.from_tw = false := by rw [h4.2, h3.2.2, hc2_ftw]
    rw [hc4_ecn] at h
    simp only [bind_ok, uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨es, -, h⟩ := bind_ok_inv h
    simp only [Bool.and_true, ↓reduceIte] at h
    obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
    obtain ⟨_, hm5⟩ := refresh_cold_mask_eq iR iM eR eM _ c5 hc5
    obtain ⟨c6, hc6, h⟩ := bind_ok_inv h
    have hc6_ecn := arrive_text_ecn_eq iR iM eR eM c5 c6 seg bytes (by rw [hm5]; exact hc4_ftw) hc6
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2, hc6_ecn, hm5]
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h <;> rw [← (Prod.mk.inj (ok_inj h)).2, hc6_ecn, hm5]

end TcpLayerSackEcn
