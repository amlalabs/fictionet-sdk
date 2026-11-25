import TcpLayerTopHandshakeSynSentSpecs
import TcpLayerTopInv

/-! # Phase 1 (`Handshake`) per-function `*_spec` lemmas for `tick`, `idle_due`, `retransmit_timeout`

Pure Aeneas `*_spec` lemmas (named projections only, zero `TcpTopRel` dependence) for
`SynSent` and `SynReceived` rows during `Tcp.tick_row_for_take` / `output.Conn.tick`:
* `congestion_timeout_spec` and `congestion_cubic_timeout_spec`
* `idle_due_syn_spec`
* `retransmit_timeout_syn_spec`
* `tick_syn_spec`
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeSynSentSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Local arithmetic and `bind` helpers -/

private theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

private def repOn : conn.ReportSwitch → Bool
  | .On => true
  | .Off => false

private def ecnOn : conn.Ecn → Bool
  | .On => true
  | .Off => false

private def isFast : congestion.Recovery → Bool
  | .Fast => true
  | _ => false

private theorem far_val : seq.FAR.val = U64.max := by
  simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]

private theorem sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

private theorem sub0_spec (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  unfold seq.sub0
  exact ⟨core.num.U64.saturating_sub a b, rfl, TcpLayerScoreboard.sat_val a b⟩

private theorem unsent_exists {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM c = ok u := by
  unfold conn.Conn.unsent
  obtain ⟨sent, hs, -⟩ := sub0_spec c.send.next c.send.una
  obtain ⟨u, hu, -⟩ := sub0_spec (UScalar.cast .U64 c.send.buffer.len) sent
  rw [hs, bind_ok]
  unfold lift
  rw [bind_ok, hu]
  exact ⟨u, rfl⟩

private theorem reached_spec (deadline now : U64) :
    seq.reached deadline now = ok ((deadline != seq.FAR) && (deadline <= now)) := by
  unfold seq.reached
  congr 1
  have hfar := far_val
  have hle : deadline.val ≤ U64.max := by scalar_tac
  by_cases h1 : deadline = seq.FAR
  · subst h1; simp [hfar]
  · have hlt : deadline.val < seq.FAR.val := by
      have hne : deadline.val ≠ seq.FAR.val := fun hv => h1 (UScalar.eq_of_val_eq hv)
      omega
    have hlt' : deadline < seq.FAR := hlt
    simp [h1, hlt']

private theorem cold_mask_clear_deferred_sound {B E : Type} (c : conn.Conn B E)
    (hcms : ColdMaskSound c) :
    ColdMaskSound { c with cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED } := by
  have hand_val : ∀ a b : U8, (a.val &&& b.val) = (a.bv &&& b.bv).toNat := fun a b => by
    change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
    rw [BitVec.toNat_and]
  have htx : ((c.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) =
      (c.cold_mask.val &&& conn.COLD_TX.val) := by
    rw [hand_val, hand_val]
    change ((c.cold_mask.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv).toNat =
      (c.cold_mask.bv &&& conn.COLD_TX.bv).toNat
    rw [BitVec.and_assoc]
    have h1 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_TX]; decide
    rw [h1]
  have hrx : ((c.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) =
      (c.cold_mask.val &&& conn.COLD_RX.val) := by
    rw [hand_val, hand_val]
    change ((c.cold_mask.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv).toNat =
      (c.cold_mask.bv &&& conn.COLD_RX.bv).toNat
    rw [BitVec.and_assoc]
    have h2 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_RX]; decide
    rw [h2]
  exact ⟨fun h => by dsimp only at *; rw [htx]; exact hcms.1 h,
         fun h => by dsimp only at *; rw [hrx]; exact hcms.2 h⟩

private theorem clear_deferred_zero (cm : U8) :
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 := by
  have hand_val : ∀ a b : U8, (a.val &&& b.val) = (a.bv &&& b.bv).toNat := fun a b => by
    change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
    rw [BitVec.toNat_and]
  rw [hand_val]
  change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv).toNat = 0
  rw [BitVec.and_assoc]
  have h0 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv = 0#8 := by
    simp only [conn.COLD_DEFERRED]; decide
  rw [h0, BitVec.and_zero]; rfl

private theorem coldTx_eq_of_fields {B E : Type} (c1 c2 : conn.Conn B E)
    (h1 : c1.tos = c2.tos) (h2 : c1.hop_limit = c2.hop_limit)
    (h3 : c1.ecn = c2.ecn) (h4 : c1.agreed = c2.agreed)
    (h5 : c1.send_cold.urgent_active = c2.send_cold.urgent_active)
    (h5b : c1.send_cold.prev_loss_end = c2.send_cold.prev_loss_end)
    (h5c : c1.congestion.recovery = c2.congestion.recovery)
    (h5d : c1.state = c2.state) (h5e : c1.send.window = c2.send.window)
    (h6 : c1.recv.early.len = c2.recv.early.len)
    (h7 : c1.cc.algorithm = c2.cc.algorithm) :
    coldTx c1 = coldTx c2 := by
  simp only [coldTx, h1, h2, h3, h4, h5, h5b, h5c, h5d, h5e, h6, h7]

private theorem coldRx_eq_of_fields {B E : Type} (c1 c2 : conn.Conn B E)
    (h1 : c1.send_cold.urgent_active = c2.send_cold.urgent_active)
    (h1b : c1.send_cold.prev_loss_end = c2.send_cold.prev_loss_end)
    (h1c : c1.congestion.recovery = c2.congestion.recovery)
    (h2 : c1.sacked.len = c2.sacked.len)
    (h3 : c1.reopen.from_tw = c2.reopen.from_tw)
    (h4 : c1.retrans.r1_advised = c2.retrans.r1_advised)
    (h4b : c1.ecn.timer_hold = c2.ecn.timer_hold)
    (h5 : c1.agreed.ecn = c2.agreed.ecn)
    (h6 : c1.cc.algorithm = c2.cc.algorithm)
    (h7 : c1.recv_cold.urgent_signaled = c2.recv_cold.urgent_signaled) :
    coldRx c1 = coldRx c2 := by
  simp only [coldRx, h1, h1b, h1c, h2, h3, h4, h4b, h5, h6, h7]

/-! ## `congestion.timeout` and `congestion.cubic_timeout` -/

private theorem loss_threshold_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ th : U64, congestion.loss_threshold flight mss = ok th ∧
      th.val = max (flight.val / 2) (2 * mss.val) := by
  unfold congestion.loss_threshold
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := flight) (y := 2#u64) (by decide)
  obtain ⟨m2, hm2, hm2v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) (by scalar_tac))
  obtain ⟨r, hr, hrv⟩ := max64_spec q m2
  rw [hq, bind_ok, hm2, bind_ok, hr]
  exact ⟨r, rfl, by rw [hrv, hqv, hm2v]; rfl⟩

private theorem cubic_ssthresh_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ th : U64, congestion.cubic_ssthresh flight mss = ok th ∧
      th.val = max (flight.val * 7 / 10) (2 * mss.val) := by
  unfold congestion.cubic_ssthresh
  simp only [lift, bind_ok]
  have hcast1 : (UScalar.cast .U128 flight).val = flight.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; have := flight.hBounds; scalar_tac)
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) (by
      have := flight.hBounds; rw [hcast1]; scalar_tac))
  obtain ⟨i2, hi2, hi2v⟩ := UScalar.div_spec (x := i1) (y := 10#u128) (by decide)
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := mss) (by scalar_tac))
  obtain ⟨r, hr, hrv⟩ := max64_spec (UScalar.cast .U64 i2) i3
  rw [hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hr]
  have hi2_lt : i2.val < 2 ^ 64 := by
    have := flight.hBounds
    rw [hi2v, hi1v, hcast1]; scalar_tac
  have hcast2 : (UScalar.cast .U64 i2).val = i2.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hi2_lt)
  refine ⟨r, rfl, ?_⟩
  rw [hrv, hcast2, hi2v, hi1v, hcast1, hi3v]; rfl

theorem congestion_timeout_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64)
    (hmss : c.mss.val ≤ 65535)
    (hnext_lo : seq.CYCLE.val < next.val) (hnext_hi : next.val < seq.LIMIT.val) :
    ∃ c' : congestion.Congestion,
      congestion.timeout c flight next = ok c' ∧
      CongestionWf c' cb ∧
      c'.mss = c.mss ∧ c'.cwnd = c.mss ∧ c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.Timeout ∧
      c'.recover.val = next.val - 1 := by
  unfold congestion.timeout
  obtain ⟨r, hr, hrv⟩ := sub0_spec next 1#u64
  have hrv' : r.val = next.val - 1 := by simpa using hrv
  cases hrec : c.recovery with
  | Timeout =>
    simp only [bind_ok, ↓reduceIte, hr]
    exact ⟨_, rfl, ⟨hmss, by dsimp only; omega, by dsimp only; omega⟩, rfl, rfl, rfl, rfl, hrv'⟩
  | None =>
    obtain ⟨th, hth, -⟩ := loss_threshold_spec flight c.mss hmss
    simp only [hth, hr, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, ⟨hmss, by dsimp only; omega, by dsimp only; omega⟩, rfl, rfl, rfl, rfl, hrv'⟩
  | Fast =>
    obtain ⟨th, hth, -⟩ := loss_threshold_spec flight c.mss hmss
    simp only [hth, hr, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, ⟨hmss, by dsimp only; omega, by dsimp only; omega⟩, rfl, rfl, rfl, rfl, hrv'⟩

theorem congestion_cubic_timeout_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64)
    (hmss : c.mss.val ≤ 65535)
    (hnext_lo : seq.CYCLE.val < next.val) (hnext_hi : next.val < seq.LIMIT.val) :
    ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic),
      congestion.cubic_timeout c cb flight next = ok (c', cb') ∧
      CongestionWf c' cb' ∧
      c'.mss = c.mss ∧ c'.cwnd = c.mss ∧ c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.Timeout ∧
      c'.recover.val = next.val - 1 := by
  unfold congestion.cubic_timeout
  obtain ⟨r, hr, hrv⟩ := sub0_spec next 1#u64
  have hrv' : r.val = next.val - 1 := by simpa using hrv
  cases hrec : c.recovery with
  | Timeout =>
    simp only [bind_ok, ↓reduceIte, uncurry_apply_pair, hr]
    exact ⟨_, _, rfl, ⟨hmss, by dsimp only; omega, by dsimp only; omega⟩, rfl, rfl, rfl, rfl, hrv'⟩
  | None =>
    obtain ⟨th, hth, -⟩ := cubic_ssthresh_spec flight c.mss hmss
    simp only [hth, hr, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
    exact ⟨_, _, rfl, ⟨hmss, by dsimp only; omega, by dsimp only; omega⟩, rfl, rfl, rfl, rfl, hrv'⟩
  | Fast =>
    obtain ⟨th, hth, -⟩ := cubic_ssthresh_spec flight c.mss hmss
    simp only [hth, hr, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
    exact ⟨_, _, rfl, ⟨hmss, by dsimp only; omega, by dsimp only; omega⟩, rfl, rfl, rfl, rfl, hrv'⟩

/-! ## `alive.Conn.idle_due` on `SynSent` / `SynReceived` -/

/-- Exact user-timeout firing predicate on `SynSent`/`SynReceived` matching
2H `alive.Conn.idle_due` (including the `now = seq.FAR` saturating-deadline case). -/
def UtDueSyn {B E : Type} (c : conn.Conn B E) (now : U64) : Prop :=
  (c.user_timeout_at ≠ seq.FAR ∧ c.user_timeout_at.val ≤ now.val) ∨
  (now = seq.FAR ∧ c.user_timeout_ms.val < seq.FAR.val ∧
   c.send.una.val < c.send.max.val ∧ c.user_timeout_ms.val ≤ now.val - c.outstanding_since.val)

theorem idle_due_syn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64)
    (hsyn : c.state = .SynSent ∨ c.state = .SynReceived)
    (huna_eq : c.send.una = c.send.iss)
    (hrst : c.reset = .None) :
    ∃ (b : Bool) (c' : conn.Conn B E),
      alive.Conn.idle_due bR bM eR eM c now = ok (b, c') ∧
      (UtDueSyn c now →
        b = true ∧
        ∃ rs : conn.ReopenState,
          rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false ∧
          c' = { c with
            state := .Closed, owes := false, ack_owed := false, changed := true,
            keep_alive_owed := conn.KeepAlive.No,
            cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
            timers := conn.Timers.NONE,
            send := { c.send with fin := .None, buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
            recv := { c.recv with
              buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
              early := { c.recv.early with len := 0#usize } },
            keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
            reports := { c.reports with
              close := if c.send.max > c.send.una then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
              pending := true },
            reopen := rs,
            sacked := { c.sacked with len := 0#usize } }) ∧
      (¬ UtDueSyn c now →
        (c.timers.idle = seq.FAR ∨ now.val < c.timers.idle.val → b = false ∧ c' = c) ∧
        (c.timers.idle ≠ seq.FAR ∧ c.timers.idle.val ≤ now.val →
          b = false ∧
          ∃ ka ut idle1 w : U64,
            c' = { c with
              keep_alive_from := if (c.keep_alive_at != seq.FAR) && (c.keep_alive_at <= now) then now else c.keep_alive_from,
              timers := { c.timers with idle := idle1, wake := w },
              keep_alive_at := ka, user_timeout_at := ut } ∧
            ka = seq.FAR ∧ ut.val = userTimeoutDeadline c' ∧ idle1 = ut ∧
            w.val = min c.timers.retransmit.val (min c.timers.persist.val
              (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))))) := by
  let pa_b : Bool := match c.probe_answered with | .No => false | .Yes => true
  obtain ⟨el, hel, helv⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec now c.outstanding_since)
  have hnot_gt : ¬ (c.send.una > c.send.iss) := by
    rw [huna_eq]; intro h; exact Nat.lt_irrefl _ h
  have hnot_gt_b : (decide (c.send.una > c.send.iss)) = false := decide_eq_false hnot_gt
  have hrow_id : ({ c with state := c.state } : conn.Conn B E) = c := rfl
  have hcond_iff :
      (((c.user_timeout_at != seq.FAR) && (c.user_timeout_at <= now)) ||
        ((((((now = seq.FAR) && (c.user_timeout_ms < seq.FAR)) && (¬ false)) &&
          (¬ (((c.send.window = 0#u64) && pa_b) && (c.send.una > c.send.iss)))) &&
          (c.send.max > c.send.una)) && (el >= c.user_timeout_ms))) = true ↔
      UtDueSyn c now := by
    simp only [hnot_gt_b, Bool.and_false, Bool.false_eq_true, not_false_eq_true, decide_true,
      Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UtDueSyn]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2, h3, by rw [← helv]; exact h4⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, by change c.user_timeout_ms.val ≤ el.val; rw [helv]; exact h4⟩
  have hclose_eval :
      ∃ rs : conn.ReopenState,
        rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false ∧
        (let cr : conn.CloseReport :=
           if c.send.max > c.send.una then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted
         (do
           let cr0 ← if c.send.max > c.send.una then ok conn.CloseReport.UserTimeout else ok conn.CloseReport.Aborted
           let r ← ring.Ring.clear bR bM c.send.buffer
           let r1 ← ring.Ring.clear bR bM c.recv.buffer
           let r2 ← assemble.Runs.clear eR eM c.recv.early
           let r3 ← assemble.Runs.clear eR eM c.sacked
           let self1 ← arrive.Conn.close_row bR bM eR eM
             { c with
               state := c.state,
               send := { c.send with buffer := r },
               recv := { c.recv with buffer := r1, early := r2 },
               reports := { c.reports with close := cr0, pending := true },
               sacked := r3 }
           ok (true, self1)) =
         ok (true, { c with
           state := .Closed, owes := false, ack_owed := false, changed := true,
           keep_alive_owed := conn.KeepAlive.No,
           cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
           timers := conn.Timers.NONE,
           send := { c.send with fin := .None, buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
           recv := { c.recv with
             buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
             early := { c.recv.early with len := 0#usize } },
           keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
           reports := { c.reports with close := cr, pending := true },
           reopen := rs,
           sacked := { c.sacked with len := 0#usize } })) := by
    obtain ⟨rs, hrs, hrs_ft, hrs_tw, hrs_act⟩ := reopenState_none_full_spec
    refine ⟨rs, hrs_ft, hrs_tw, hrs_act, ?_⟩
    apply bind_ok_congr (a := if c.send.max > c.send.una then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted)
    · split <;> rfl
    · unfold ring.Ring.clear assemble.Runs.clear arrive.Conn.close_row
      simp [hrs, hrst, lift, bind_ok]
  have h_unfold : ∀ (R : Result (Bool × conn.Conn B E)),
      (let b2 := (c.user_timeout_at != seq.FAR) && (c.user_timeout_at <= now)
       let b3 := (c.timers.idle != seq.FAR) && (c.timers.idle <= now)
       let utFar := ((((((now = seq.FAR) && (c.user_timeout_ms < seq.FAR)) && (¬ false)) &&
         (¬ (((c.send.window = 0#u64) && pa_b) && (c.send.una > c.send.iss)))) &&
         (c.send.max > c.send.una)) && (el >= c.user_timeout_ms))
       (if b3 = true then
          if (b2 || utFar) = true then
            if (((c.send.window = 0#u64) && pa_b) && (c.send.una > c.send.iss)) = true then
              do
                let b4 ← seq.reached c.keep_alive_at now
                let self1 ← if b4 = true then alive.Conn.keep_alive_due bR bM eR eM { c with state := c.state, outstanding_since := now } now
                  else ok { c with state := c.state, outstanding_since := now }
                let self2 ← alive.Conn.arm_idle bR bM eR eM self1
                ok (false, self2)
            else
              do
                let cr ← if c.send.max > c.send.una then ok conn.CloseReport.UserTimeout else ok conn.CloseReport.Aborted
                let r ← ring.Ring.clear bR bM c.send.buffer
                let r1 ← ring.Ring.clear bR bM c.recv.buffer
                let r2 ← assemble.Runs.clear eR eM c.recv.early
                let r3 ← assemble.Runs.clear eR eM c.sacked
                let self1 ← arrive.Conn.close_row bR bM eR eM
                  { c with
                    state := c.state,
                    send := { c.send with buffer := r },
                    recv := { c.recv with buffer := r1, early := r2 },
                    reports := { c.reports with close := cr, pending := true },
                    sacked := r3 }
                ok (true, self1)
          else
            do
              let b4 ← seq.reached c.keep_alive_at now
              let self1 ← if b4 = true then alive.Conn.keep_alive_due bR bM eR eM { c with state := c.state } now
                else ok { c with state := c.state }
              let self2 ← alive.Conn.arm_idle bR bM eR eM self1
              ok (false, self2)
        else
          if (b2 || utFar) = true then
            if (b2 || utFar) = true then
              if (((c.send.window = 0#u64) && pa_b) && (c.send.una > c.send.iss)) = true then
                do
                  let b4 ← seq.reached c.keep_alive_at now
                  let self1 ← if b4 = true then alive.Conn.keep_alive_due bR bM eR eM { c with state := c.state, outstanding_since := now } now
                    else ok { c with state := c.state, outstanding_since := now }
                  let self2 ← alive.Conn.arm_idle bR bM eR eM self1
                  ok (false, self2)
              else
                do
                  let cr ← if c.send.max > c.send.una then ok conn.CloseReport.UserTimeout else ok conn.CloseReport.Aborted
                  let r ← ring.Ring.clear bR bM c.send.buffer
                  let r1 ← ring.Ring.clear bR bM c.recv.buffer
                  let r2 ← assemble.Runs.clear eR eM c.recv.early
                  let r3 ← assemble.Runs.clear eR eM c.sacked
                  let self1 ← arrive.Conn.close_row bR bM eR eM
                    { c with
                      state := c.state,
                      send := { c.send with buffer := r },
                      recv := { c.recv with buffer := r1, early := r2 },
                      reports := { c.reports with close := cr, pending := true },
                      sacked := r3 }
                  ok (true, self1)
            else
              do
                let b4 ← seq.reached c.keep_alive_at now
                let self1 ← if b4 = true then alive.Conn.keep_alive_due bR bM eR eM { c with state := c.state } now
                  else ok { c with state := c.state }
                let self2 ← alive.Conn.arm_idle bR bM eR eM self1
                ok (false, self2)
          else ok (false, { c with state := c.state })) = R) →
      alive.Conn.idle_due bR bM eR eM c now = R := by
    intro R hR
    unfold alive.Conn.idle_due
    apply bind_ok_congr (a := pa_b)
    · dsimp only [pa_b]; cases c.probe_answered <;> rfl
    · apply bind_ok_congr (a := (c.state, false))
      · rcases hsyn with h | h <;> rw [h]
      · simp only [uncurry_apply_pair]
        rw [hel, bind_ok, reached_spec, bind_ok, reached_spec, bind_ok]
        exact hR
  by_cases hut : UtDueSyn c now
  · have hcb :
        (((c.user_timeout_at != seq.FAR) && (c.user_timeout_at <= now)) ||
          ((((((now = seq.FAR) && (c.user_timeout_ms < seq.FAR)) && (¬ false)) &&
            (¬ (((c.send.window = 0#u64) && pa_b) && (c.send.una > c.send.iss)))) &&
            (c.send.max > c.send.una)) && (el >= c.user_timeout_ms))) = true :=
      hcond_iff.mpr hut
    obtain ⟨rs, hrs_ft, hrs_tw, hrs_act, hcl_eq⟩ := hclose_eval
    refine ⟨true, _, h_unfold _ ?_, (fun _ => ⟨rfl, rs, hrs_ft, hrs_tw, hrs_act, rfl⟩), (fun hn => absurd hut hn)⟩
    dsimp only
    cases hi : ((c.timers.idle != seq.FAR) && (c.timers.idle <= now)) <;> (
      rw [hcb]
      simp only [hi, hnot_gt_b, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hcl_eq)
  · have hcb :
        (((c.user_timeout_at != seq.FAR) && (c.user_timeout_at <= now)) ||
          ((((((now = seq.FAR) && (c.user_timeout_ms < seq.FAR)) && (¬ false)) &&
            (¬ (((c.send.window = 0#u64) && pa_b) && (c.send.una > c.send.iss)))) &&
            (c.send.max > c.send.una)) && (el >= c.user_timeout_ms))) = false :=
      Bool.eq_false_iff.mpr (fun h => hut (hcond_iff.mp h))
    by_cases hi : ((c.timers.idle != seq.FAR) && (c.timers.idle <= now)) = true
    · have hi_p : c.timers.idle ≠ seq.FAR ∧ c.timers.idle.val ≤ now.val := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hi; exact ⟨hi.1, hi.2⟩
      let c1 : conn.Conn B E :=
        { c with keep_alive_from := if (c.keep_alive_at != seq.FAR) && (c.keep_alive_at <= now) then now else c.keep_alive_from }
      have hka_due : (if ((c.keep_alive_at != seq.FAR) && (c.keep_alive_at <= now)) = true
          then alive.Conn.keep_alive_due bR bM eR eM c now
          else ok c) = ok c1 := by
        by_cases hkb : ((c.keep_alive_at != seq.FAR) && (c.keep_alive_at <= now)) = true
        · simp only [hkb, ↓reduceIte, c1]
          unfold alive.Conn.keep_alive_due
          rcases hsyn with h | h <;> simp [h, bind_ok]
        · have hkb_f : ((c.keep_alive_at != seq.FAR) && (c.keep_alive_at <= now)) = false :=
            Bool.eq_false_iff.mpr hkb
          simp only [hkb_f, Bool.false_eq_true, ↓reduceIte, c1]
      obtain ⟨ka, ut, idle1, w, harm, hid_eq, hw_eq, -, hka_dl, hut_dl⟩ := arm_idle_spec bR bM eR eM c1
      have hka_far : ka = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [hka_dl]; unfold keepAliveDeadline
        rcases hsyn with h | h <;> simp [c1, h]
      have hid_ut : idle1 = ut := by
        apply UScalar.eq_of_val_eq
        rw [hid_eq, hka_far, far_val]
        have hle : ut.val ≤ U64.max := by scalar_tac
        omega
      refine ⟨false, _, h_unfold _ ?_, (fun h => absurd h hut),
        fun _ => ⟨fun hbad => by rcases hbad with h1 | h2 <;> [exact absurd h1 hi_p.1; omega],
          fun _ => ⟨rfl, ka, ut, idle1, w, rfl, hka_far, ?_, hid_ut, hw_eq⟩⟩⟩
      · dsimp only
        rw [hcb]
        simp only [hi, Bool.false_eq_true, ↓reduceIte]
        rw [reached_spec, bind_ok, hrow_id, hka_due, bind_ok, harm, bind_ok]
      · rw [hut_dl (fun _ => by dsimp only [c1]; rw [huna_eq])]
        unfold userTimeoutDeadline
        rfl
    · have hi_f : c.timers.idle = seq.FAR ∨ now.val < c.timers.idle.val := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hi
        by_cases h1 : c.timers.idle = seq.FAR
        · exact Or.inl h1
        · right; have hle : ¬ (c.timers.idle.val ≤ now.val) := hi h1; omega
      refine ⟨false, c, h_unfold _ ?_, (fun h => absurd h hut),
        fun _ => ⟨fun _ => ⟨rfl, rfl⟩,
          fun hbad => by rcases hi_f with h1 | h2 <;> [exact absurd h1 hbad.1; omega]⟩⟩
      dsimp only
      rw [hcb]
      simp only [hi, Bool.false_eq_true, ↓reduceIte, hrow_id]

/-! ## `output.Conn.retransmit_timeout` on `SynSent` / `SynReceived` -/

theorem retransmit_timeout_syn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64)
    (hsyn : c.state = .SynSent ∨ c.state = .SynReceived)
    (huna_eq : c.send.una = c.send.iss)
    (hrst : c.reset = .None)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
    (hcg : CongestionWf c.congestion c.cc.cubic)
    (hmax_lo : seq.CYCLE.val < c.send.max.val)
    (hmax_hi : c.send.max.val < seq.LIMIT.val) :
    let r1Fire := (c.retrans.una_since < seq.FAR) && (c.retrans.r1_ms.val ≤ now.val - c.retrans.una_since.val)
    let r1New := r1Fire && (!c.retrans.r1_advised)
    let r1On := r1New && repOn c.reports.enabled
    let rep1 : conn.Reports :=
      { c.reports with
        r1 := if r1On then true else c.reports.r1,
        pending := if r1On then true else c.reports.pending }
    let c_r1 : conn.Conn B E :=
      { c with
        cold_mask := if r1New then c.cold_mask ||| conn.COLD_RX else c.cold_mask,
        retrans := { c.retrans with
          r1_advised := if r1Fire then true else c.retrans.r1_advised,
          negative_advice_owed := if r1Fire then true else c.retrans.negative_advice_owed },
        reports := rep1 }
    ∃ c' : conn.Conn B E,
      output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
      (c.retrans.una_since.val < seq.FAR.val ∧ c.retrans.r2_syn_ms.val < seq.FAR.val ∧
       c.retrans.r2_syn_ms.val ≤ now.val - c.retrans.una_since.val →
        (c.state = .SynReceived → c.reopen.from_tw = true → c.reopen.saved.active = true →
          ∃ c_tw : conn.Conn B E,
            arrive.Conn.restore_time_wait bR bM eR eM c_r1 = ok c_tw ∧
            (do
              let b4 ← conn.Conn.time_wait_due bR bM eR eM c_tw now
              if b4 then
                arrive.Conn.close_row bR bM eR eM
                  { c_tw with reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true } }
              else ok c_tw) = ok c') ∧
        (c.state = .SynReceived → ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) →
          c.opened = .Passive →
          arrive.Conn.listen_again bR bM eR eM c_r1 = ok c') ∧
        (c.state = .SynSent ∨
          (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) ∧ c.opened = .Active) →
          ∃ rs : conn.ReopenState,
            rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false ∧
            c' = { c_r1 with
              state := .Closed, owes := false, ack_owed := false, changed := true,
              keep_alive_owed := conn.KeepAlive.No,
              cold_mask := c_r1.cold_mask &&& ~~~conn.COLD_DEFERRED,
              timers := conn.Timers.NONE,
              send := { c.send with fin := .None, buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
              recv := { c.recv with
                buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
                early := { c.recv.early with len := 0#usize } },
              keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
              reports := { rep1 with close := conn.CloseReport.Aborted, pending := true },
              reopen := rs,
              sacked := { c.sacked with len := 0#usize } })) ∧
      (seq.FAR.val ≤ c.retrans.una_since.val ∨ seq.FAR.val ≤ c.retrans.r2_syn_ms.val ∨
       now.val - c.retrans.una_since.val < c.retrans.r2_syn_ms.val →
        c'.state = c.state ∧
        c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧ c'.changed = c.changed ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.resend = conn.Resend.No ∧
        c'.keep_alive_owed = c.keep_alive_owed ∧ c'.ts_recent = c.ts_recent ∧
        (c'.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
        ColdMaskSound c' ∧
        c'.has_rx_ack_window = c.has_rx_ack_window ∧ c'.last_rx_ack_window = c.last_rx_ack_window ∧
        c'.now = c.now ∧ c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.ends = c.ends ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.agreed = c.agreed ∧
        c'.timers.persist = c.timers.persist ∧ c'.timers.time_wait = c.timers.time_wait ∧
        c'.timers.ack = c.timers.ack ∧ c'.timers.idle = c.timers.idle ∧
        c'.timers.retransmit.val = min (now.val + min (RttProofs.tcp c'.rtt).rto seq.FAR.val) U64.max ∧
        c'.send = { c.send with next := c.send.iss } ∧
        c'.recv = c.recv ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        c'.congestion.mss = c.congestion.mss ∧
        c'.congestion.cwnd = c.congestion.mss ∧
        c'.congestion.recovery = congestion.Recovery.Timeout ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        RttProofs.tcp c'.rtt = RttSpec.FiniteTcp.expire ⟨RttProofs.config c.rtt_config, hvalid⟩ (RttProofs.tcp c.rtt) true ∧
        c'.rtt_config = c.rtt_config ∧
        c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.probe_answered = c.probe_answered ∧
        c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.outstanding_since = c.outstanding_since ∧
        c'.keep_alive_at = c.keep_alive_at ∧ c'.user_timeout_at = c.user_timeout_at ∧
        c'.generation = c.generation ∧
        c'.retrans.r1_ms = c.retrans.r1_ms ∧ c'.retrans.r2_ms = c.retrans.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.retrans.una_since = c.retrans.una_since ∧
        c'.retrans.probe_since = c.retrans.probe_since ∧
        c'.karn.active = false ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
        c'.challenge = c.challenge ∧ c'.reopen = c.reopen ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.ecn.timer_hold = false ∧
        (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
        (c.agreed.ecn = .Off → c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
        c'.sacked = { c.sacked with len := 0#usize } ∧
        c'.recv_cold = c.recv_cold ∧ c'.cc.algorithm = c.cc.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.reports.enabled = c.reports.enabled ∧ c'.reports.close = c.reports.close ∧
        c'.reports.urgent = c.reports.urgent ∧ c'.reports.urgent_remaining = c.reports.urgent_remaining ∧
        c'.reports.icmp = c.reports.icmp ∧
        c'.retrans.r1_advised = (if r1Fire then true else c.retrans.r1_advised) ∧
        c'.retrans.negative_advice_owed = (if r1Fire then true else c.retrans.negative_advice_owed) ∧
        c'.reports.r1 = (if r1On then true else c.reports.r1) ∧
        c'.reports.pending = (if r1On then true else c.reports.pending)) := by
  dsimp only
  obtain ⟨el, hel, helv⟩ := sub0_spec now c.retrans.una_since
  let r1Fire : Bool := (c.retrans.una_since < seq.FAR) && (c.retrans.r1_ms.val ≤ now.val - c.retrans.una_since.val)
  let r1New : Bool := r1Fire && (!c.retrans.r1_advised)
  let r1On : Bool := r1New && repOn c.reports.enabled
  let b1 : Bool := if r1Fire then true else c.retrans.r1_advised
  let b2 : Bool := if r1Fire then true else c.retrans.negative_advice_owed
  let rep1 : conn.Reports :=
    { c.reports with
      r1 := if r1On then true else c.reports.r1,
      pending := if r1On then true else c.reports.pending }
  let cm1 : U8 := if r1New then c.cold_mask ||| conn.COLD_RX else c.cold_mask
  let c_r1 : conn.Conn B E :=
    { c with
      cold_mask := cm1,
      retrans := { c.retrans with r1_advised := b1, negative_advice_owed := b2 },
      reports := rep1 }
  have hcm1_def : (cm1 &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) := by
    dsimp only [cm1]
    split
    · exact UScalar.eq_of_val_eq (or_cold_rx_deferred c.cold_mask)
    · rfl
  have hr1_cond : ((c.retrans.una_since < seq.FAR) && (el >= c.retrans.r1_ms)) = r1Fire := by
    dsimp only [r1Fire]
    congr 1
    exact decide_eq_decide.mpr (by change c.retrans.r1_ms.val ≤ el.val ↔ _; rw [helv])
  have hr1_step :
      (if ((c.retrans.una_since < seq.FAR) && (el >= c.retrans.r1_ms)) = true then do
        let (i1, b3, r1) ←
          if c.retrans.r1_advised then ok (c.cold_mask, c.retrans.r1_advised, c.reports)
          else do
            let i2 ← lift (c.cold_mask ||| conn.COLD_RX)
            let b4 ← match c.reports.enabled with | .Off => ok false | .On => ok true
            let (b5, b6) ← if b4 then ok (true, true) else ok (c.reports.r1, c.reports.pending)
            ok (i2, true, { c.reports with r1 := b5, pending := b6 })
        ok (i1, b3, true, r1)
       else ok (c.cold_mask, c.retrans.r1_advised, c.retrans.negative_advice_owed, c.reports)) =
        ok (cm1, b1, b2, rep1) := by
    rw [hr1_cond]
    cases hf : r1Fire with
    | false => simp [cm1, b1, b2, rep1, r1On, r1New, hf]
    | true =>
      simp only [↓reduceIte, cm1, b1, b2, rep1, r1On, r1New, hf, Bool.true_and]
      cases ha : c.retrans.r1_advised with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, lift, bind_ok]
        cases he : c.reports.enabled <;> simp [repOn]
  by_cases hr2 : (((c.retrans.una_since < seq.FAR) && (c.retrans.r2_syn_ms < seq.FAR)) &&
      (el >= c.retrans.r2_syn_ms)) = true
  · have hr2_p : c.retrans.una_since.val < seq.FAR.val ∧ c.retrans.r2_syn_ms.val < seq.FAR.val ∧
        c.retrans.r2_syn_ms.val ≤ now.val - c.retrans.una_since.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr2
      exact ⟨hr2.1.1, hr2.1.2, by rw [← helv]; exact hr2.2⟩
    have hrun_r2 : output.Conn.retransmit_timeout bR bM eR eM c now =
        (let (s, b3) := (c.state, match c.state with | .SynReceived => true | _ => false)
         if (b3 && c.reopen.from_tw) && c.reopen.saved.active then do
           let self1 ← arrive.Conn.restore_time_wait bR bM eR eM c_r1
           let b4 ← conn.Conn.time_wait_due bR bM eR eM self1 now
           if b4 then
             arrive.Conn.close_row bR bM eR eM
               { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
           else ok self1
         else do
           let b4 := match s with | .SynReceived => true | _ => false
           let (o, b5) := (c.opened, match c.opened with | .Active => false | .Passive => true)
           if b4 && b5 then
             arrive.Conn.listen_again bR bM eR eM c_r1
           else do
             let r1 ← ring.Ring.clear bR bM c.send.buffer
             let r3 ← ring.Ring.clear bR bM c.recv.buffer
             let r4 ← assemble.Runs.clear eR eM c.recv.early
             let r5 ← assemble.Runs.clear eR eM c.sacked
             arrive.Conn.close_row bR bM eR eM
               { c_r1 with
                 send := { c.send with buffer := r1 },
                 recv := { c.recv with buffer := r3, early := r4 },
                 reports := { rep1 with close := conn.CloseReport.Aborted, pending := true },
                 sacked := r5 }) := by
      unfold output.Conn.retransmit_timeout
      simp only [huna_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
        not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte, bind_ok, hel]
      apply bind_ok_congr (a := match c.probe_answered with | .No => false | .Yes => true)
      · cases c.probe_answered <;> rfl
      · apply bind_ok_congr (a := (cm1, b1, b2, rep1))
        · exact hr1_step
        · simp only [uncurry_apply_pair, hr2, Bool.false_eq_true, ↓reduceIte]
          apply bind_ok_congr (a := (c.state, match c.state with | .SynReceived => true | _ => false))
          · rcases hsyn with h | h <;> simp [h]
          · simp only [uncurry_apply_pair]
            rcases hsyn with h | h <;> simp only [h, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
            · apply bind_ok_congr (a := (c.opened, match c.opened with | .Active => false | .Passive => true))
              · cases c.opened <;> rfl
              · simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                cases c.opened <;> rfl
            · split
              · have hce : ({ c with state := conn.State.SynReceived, cold_mask := cm1, retrans := { c.retrans with r1_advised := b1, negative_advice_owed := b2 }, reports := rep1 } : conn.Conn B E) = c_r1 := by
                  cases hc_eq : c
                  simp only [hc_eq] at h
                  simp only [c_r1, hc_eq, h]
                rw [hce]
              · apply bind_ok_congr (a := (c.opened, match c.opened with | .Active => false | .Passive => true))
                · cases c.opened <;> rfl
                · simp only [uncurry_apply_pair, Bool.true_and]
                  cases ho : c.opened <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · rfl
                  · congr 1; dsimp only [c_r1]; rw [h, ho]
    rcases hsyn with hss | hsr
    · obtain ⟨rs, hrs, hrs_ft, hrs_tw, hrs_act⟩ := reopenState_none_full_spec
      let c_cl : conn.Conn B E :=
        { c_r1 with
          state := .Closed, owes := false, ack_owed := false, changed := true,
          keep_alive_owed := conn.KeepAlive.No,
          cold_mask := cm1 &&& ~~~conn.COLD_DEFERRED,
          timers := conn.Timers.NONE,
          send := { c.send with fin := .None, buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
          recv := { c.recv with
            buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
            early := { c.recv.early with len := 0#usize } },
          keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
          reports := { rep1 with close := conn.CloseReport.Aborted, pending := true },
          reopen := rs,
          sacked := { c.sacked with len := 0#usize } }
      refine ⟨c_cl, ?_, (fun _ => ⟨(fun hc => by rw [hss] at hc; cases hc),
        (fun hc => by rw [hss] at hc; cases hc), fun _ => ⟨rs, hrs_ft, hrs_tw, hrs_act, rfl⟩⟩),
        (fun hbad => by rcases hbad with h1 | h2 | h3 <;> omega)⟩
      rw [hrun_r2]; simp only [hss, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold ring.Ring.clear assemble.Runs.clear arrive.Conn.close_row
      simp [hrs, hrst, lift, bind_ok, c_cl, c_r1]
    · by_cases htw : (c.reopen.from_tw && c.reopen.saved.active) = true
      · have htw_p : c.reopen.from_tw = true ∧ c.reopen.saved.active = true := Bool.and_eq_true _ _ |>.mp htw
        obtain ⟨m, tws, -, hrtw, -, -, -⟩ := restore_time_wait_spec bR bM eR eM c_r1
        obtain ⟨c_tw, hrtw_tw, hrst_tw⟩ : ∃ c_tw : conn.Conn B E,
            arrive.Conn.restore_time_wait bR bM eR eM c_r1 = ok c_tw ∧ c_tw.reset = conn.Reset.None :=
          ⟨_, hrtw, hrst⟩
        obtain ⟨b4, hb4, -⟩ := time_wait_due_spec bR bM eR eM c_tw now
        cases b4 with
        | false =>
          refine ⟨c_tw, ?_, (fun _ => ⟨(fun _ _ _ => ⟨c_tw, hrtw_tw, by rw [hb4, bind_ok]; rfl⟩),
            (fun _ h _ => absurd htw_p h),
            fun h => h.elim (fun hc => by rw [hsr] at hc; cases hc) (fun h1 => absurd htw_p h1.1)⟩),
            (fun hbad => by rcases hbad with h1 | h2 | h3 <;> omega)⟩
          rw [hrun_r2]; simp only [hsr, Bool.true_and, htw, ↓reduceIte]
          rw [hrtw_tw, bind_ok, hb4, bind_ok]; rfl
        | true =>
          obtain ⟨rs, hrs, -, -, -⟩ := reopenState_none_full_spec
          have hcl_tw : arrive.Conn.close_row bR bM eR eM
              { c_tw with reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true } } =
              ok { c_tw with
                state := .Closed, owes := false, ack_owed := false, changed := true,
                keep_alive_owed := conn.KeepAlive.No,
                cold_mask := c_tw.cold_mask &&& ~~~conn.COLD_DEFERRED,
                timers := conn.Timers.NONE,
                send := { c_tw.send with fin := .None },
                keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
                reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true },
                reopen := rs } := by
            unfold arrive.Conn.close_row
            simp [hrs, hrst_tw, lift, bind_ok]
          refine ⟨_, ?_, (fun _ => ⟨(fun _ _ _ => ⟨c_tw, hrtw_tw, by rw [hb4, bind_ok]; simp only [↓reduceIte]; exact hcl_tw⟩),
            (fun _ h _ => absurd htw_p h),
            fun h => h.elim (fun hc => by rw [hsr] at hc; cases hc) (fun h1 => absurd htw_p h1.1)⟩),
            (fun hbad => by rcases hbad with h1 | h2 | h3 <;> omega)⟩
          rw [hrun_r2]; simp only [hsr, Bool.true_and, htw, ↓reduceIte]
          rw [hrtw_tw, bind_ok, hb4, bind_ok]; simp only [↓reduceIte]; exact hcl_tw
      · have htw_f : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) := by
          intro ⟨h1, h2⟩; exact htw (by simp [h1, h2])
        by_cases hop : c.opened = .Passive
        · obtain ⟨m, rs, hla, -, -, -, -⟩ := listen_again_spec bR bM eR eM c_r1
          refine ⟨_, ?_, (fun _ => ⟨(fun _ h1 h2 => absurd ⟨h1, h2⟩ htw_f), (fun _ _ _ => hla),
            fun h => h.elim (fun hc => by rw [hsr] at hc; cases hc) (fun h1 => by have h2 := h1.2; rw [hop] at h2; cases h2)⟩),
            (fun hbad => by rcases hbad with h1 | h2 | h3 <;> omega)⟩
          rw [hrun_r2]; simp only [hsr, hop, Bool.true_and, htw, Bool.false_eq_true, ↓reduceIte]; exact hla
        · have hop_act : c.opened = .Active := by cases h : c.opened <;> simp_all
          obtain ⟨rs, hrs, hrs_ft, hrs_tw, hrs_act⟩ := reopenState_none_full_spec
          let c_cl : conn.Conn B E :=
            { c_r1 with
              state := .Closed, owes := false, ack_owed := false, changed := true,
              keep_alive_owed := conn.KeepAlive.No,
              cold_mask := cm1 &&& ~~~conn.COLD_DEFERRED,
              timers := conn.Timers.NONE,
              send := { c.send with fin := .None, buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
              recv := { c.recv with
                buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
                early := { c.recv.early with len := 0#usize } },
              keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
              reports := { rep1 with close := conn.CloseReport.Aborted, pending := true },
              reopen := rs,
              sacked := { c.sacked with len := 0#usize } }
          refine ⟨c_cl, ?_, (fun _ => ⟨(fun _ h1 h2 => absurd ⟨h1, h2⟩ htw_f),
            (fun _ _ hc => absurd hc hop),
            fun _ => ⟨rs, hrs_ft, hrs_tw, hrs_act, rfl⟩⟩),
            (fun hbad => by rcases hbad with h1 | h2 | h3 <;> omega)⟩
          rw [hrun_r2]; simp only [hsr, hop_act, Bool.true_and, htw, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          unfold ring.Ring.clear assemble.Runs.clear arrive.Conn.close_row
          simp [hrs, hrst, lift, bind_ok, c_cl, c_r1]
  · have hr2_f : seq.FAR.val ≤ c.retrans.una_since.val ∨ seq.FAR.val ≤ c.retrans.r2_syn_ms.val ∨
        now.val - c.retrans.una_since.val < c.retrans.r2_syn_ms.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hr2
      by_cases h1 : c.retrans.una_since.val < seq.FAR.val
      · by_cases h2 : c.retrans.r2_syn_ms.val < seq.FAR.val
        · right; right; have hle : ¬ (c.retrans.r2_syn_ms.val ≤ el.val) := hr2 ⟨h1, h2⟩; rw [helv] at hle; omega
        · right; left; omega
      · left; omega
    let cwr1 : Bool := if ecnOn c.agreed.ecn then true else c.ecn.cwr_owed
    let red1 : U64 := if ecnOn c.agreed.ecn then c.send.max else c.ecn.reduced_until
    have hsc_ex : ∃ (i1 i2 : U64),
        (if isFast c.congestion.recovery = true then do
          let i6 ← lift (core.num.U64.saturating_add c.congestion.recover 1#u64)
          let span ← seq.max64 c.send_cold.loss_flight 1#u64
          let i7 ← lift (core.num.U64.saturating_add c.send.max span)
          ok (i6, i7)
        else ok (c.send_cold.prev_loss_start, c.send_cold.prev_loss_end)) = ok (i1, i2) := by
      cases isFast c.congestion.recovery with
      | false => exact ⟨_, _, rfl⟩
      | true =>
        simp only [↓reduceIte, lift, bind_ok]
        obtain ⟨span, hspan, -⟩ := max64_spec c.send_cold.loss_flight 1#u64
        rw [hspan, bind_ok]; exact ⟨_, _, rfl⟩
    obtain ⟨sc1, sc2, hsc_eq⟩ := hsc_ex
    obtain ⟨fl, hfl, -⟩ := sub0_spec c.send.max c.send.una
    have hfl_eq : congestion.flight c.send.iss c.send.max = ok fl := by
      rw [← huna_eq]; unfold congestion.flight; exact hfl
    have hcg_ex : ∃ (cg1 : congestion.Congestion) (cb1 : congestion.Cubic),
        (match c.cc.algorithm with
          | .Reno => do let c4 ← congestion.timeout c.congestion fl c.send.max; ok (c4, c.cc.cubic)
          | .Cubic => congestion.cubic_timeout c.congestion c.cc.cubic fl c.send.max) = ok (cg1, cb1) ∧
        CongestionWf cg1 cb1 ∧ cg1.mss = c.congestion.mss ∧ cg1.cwnd = c.congestion.mss ∧
        cg1.recovery = congestion.Recovery.Timeout := by
      cases halg : c.cc.algorithm with
      | Reno =>
        obtain ⟨cg1, hcg1, hwf1, hmss1, hcwnd1, -, hrec1, -⟩ :=
          congestion_timeout_spec c.congestion c.cc.cubic fl c.send.max hcg.1 hmax_lo hmax_hi
        rw [hcg1, bind_ok]; exact ⟨cg1, c.cc.cubic, rfl, hwf1, hmss1, hcwnd1, hrec1⟩
      | Cubic =>
        obtain ⟨cg1, cb1, hcg1, hwf1, hmss1, hcwnd1, -, hrec1, -⟩ :=
          congestion_cubic_timeout_spec c.congestion c.cc.cubic fl c.send.max hcg.1 hmax_lo hmax_hi
        rw [hcg1]; exact ⟨cg1, cb1, rfl, hwf1, hmss1, hcwnd1, hrec1⟩
    obtain ⟨cg1, cb1, hcg_eq, hwf1, hmss1, hcwnd1, hrec1⟩ := hcg_ex
    let pre1 : conn.Conn B E :=
      { c with
        cold_mask := cm1,
        congestion := cg1,
        retrans := { c.retrans with r1_advised := b1, negative_advice_owed := b2 },
        karn := { c.karn with active := false },
        reports := rep1,
        ecn := { c.ecn with cwr_owed := cwr1, reduced_until := red1, timer_hold := false },
        send_cold := { c.send_cold with
          prev_loss_start := sc1, prev_loss_end := sc2,
          sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64, ep_round_end := 0#u64 },
        sacked := { c.sacked with len := 0#usize },
        cc := { c.cc with cubic := cb1 } }
    obtain ⟨m1, hm1, hm1_def⟩ := refresh_cold_mask_spec bR bM eR eM pre1
    have hcms1 := refresh_cold_mask_sound bR bM eR eM pre1 m1 hm1
    obtain ⟨rtt1, hrtt1, hrtt1_eq⟩ := ok_of_spec (RttProofs.tcp_expire_spec c.rtt_config c.rtt true hvalid hbnd)
    have hrtt1_bnd : (RttProofs.tcp rtt1).Bounded := by
      rw [hrtt1_eq]; exact RttSpec.FiniteTcp.expire_bounded ⟨RttProofs.config c.rtt_config, hvalid⟩ _ true hbnd
    let pre2 : conn.Conn B E :=
      { pre1 with
        cold_mask := m1,
        resend := conn.Resend.No,
        send := { c.send with next := c.send.iss },
        rtt := rtt1 }
    obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM pre2
    obtain ⟨rto1, hrto1, hrto1_v⟩ := TcpLayerTopHandshakeSynSentSpecs.rto_ms_spec bR bM eR eM pre2
    let c_out : conn.Conn B E :=
      { pre2 with timers := { c.timers with retransmit := core.num.U64.saturating_add now rto1 } }
    have hrun : output.Conn.retransmit_timeout bR bM eR eM c now = ok c_out := by
      unfold output.Conn.retransmit_timeout
      simp only [huna_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
        not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte, bind_ok, hel]
      apply bind_ok_congr (a := match c.probe_answered with | .No => false | .Yes => true)
      · cases c.probe_answered <;> rfl
      · apply bind_ok_congr (a := (cm1, b1, b2, rep1))
        · exact hr1_step
        · simp only [uncurry_apply_pair, hr2, Bool.false_eq_true, ↓reduceIte]
          unfold assemble.Runs.clear; simp only [bind_ok]
          apply bind_ok_congr (a := (c.agreed, cg1, cwr1, red1, sc1, sc2, { c.cc with cubic := cb1 }))
          · apply bind_ok_congr (a := (c.agreed.ecn, ecnOn c.agreed.ecn))
            · cases c.agreed.ecn <;> rfl
            · simp only [uncurry_apply_pair]
              apply bind_ok_congr (a := (cwr1, red1))
              · cases h : c.agreed.ecn <;> simp [cwr1, red1, ecnOn, h]
              · simp only [uncurry_apply_pair]
                apply bind_ok_congr (a := (c.congestion.recovery, isFast c.congestion.recovery))
                · cases c.congestion.recovery <;> rfl
                · simp only [uncurry_apply_pair]
                  rw [hsc_eq, bind_ok]
                  simp only [uncurry_apply_pair]
                  rw [hfl_eq, bind_ok]
                  apply bind_ok_congr (a := (cg1, cb1))
                  · cases halg : c.cc.algorithm <;> simpa [halg] using hcg_eq
                  · simp only [uncurry_apply_pair]
          · simp only [uncurry_apply_pair, bind_ok]
            have hpre_eq :
                ({ c with
                  cold_mask := cm1,
                  agreed := c.agreed,
                  congestion := cg1,
                  retrans := { c.retrans with r1_advised := b1, negative_advice_owed := b2 },
                  karn := { c.karn with active := false },
                  reports := rep1,
                  ecn := { c.ecn with cwr_owed := cwr1, reduced_until := red1, timer_hold := false },
                  send_cold := { c.send_cold with
                    prev_loss_start := sc1, prev_loss_end := sc2,
                    sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64, ep_round_end := 0#u64 },
                  sacked := { c.sacked with len := 0#usize },
                  cc := { c.cc with cubic := cb1 } } : conn.Conn B E) = pre1 := rfl
            rw [hpre_eq, hm1, bind_ok]
            simp only [decide_true]
            change Std.bind (fictionet_core.rtt.Tcp.expire c.rtt_config c.rtt true) _ = ok c_out
            rw [hrtt1, bind_ok]
            change Std.bind (conn.Conn.unsent bR bM eR eM pre2) _ = ok c_out
            rw [hu, bind_ok]
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
            change Std.bind (conn.Conn.rto_ms bR bM eR eM pre2) _ = ok c_out
            rw [hrto1, bind_ok]
            unfold lift; rw [bind_ok]
    have hcms_out : ColdMaskSound c_out := by
      have htx := coldTx_eq_of_fields c_out { pre1 with cold_mask := m1 }
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hrx := coldRx_eq_of_fields c_out { pre1 with cold_mask := m1 }
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨fun h => by rw [htx] at h; exact hcms1.1 h, fun h => by rw [hrx] at h; exact hcms1.2 h⟩
    refine ⟨c_out, hrun, (fun hbad => by rcases hr2_f with h1 | h2 | h3 <;> omega), fun _ => ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm1_def.trans hcm1_def, hcms_out,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, by dsimp only [c_out]; rw [sat_add_val, hrto1_v],
      rfl, rfl, hwf1, hmss1, hcwnd1, hrec1, hrtt1_bnd, hrtt1_eq, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (fun hon => by simp [c_out, pre2, pre1, cwr1, red1, ecnOn, hon]),
      (fun hoff => by simp [c_out, pre2, pre1, cwr1, red1, ecnOn, hoff]),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

/-! ## `output.Conn.tick` on `SynSent` / `SynReceived` -/

/-- Structured outcome of `output.Conn.tick` on a `SynSent`/`SynReceived` row with `now ≥ c.now`. -/
inductive TickSynOutcome {B E : Type} (c : conn.Conn B E) (now : U64) where
  | noTimerDue (hnot : c.timers.wake = seq.FAR ∨ now.val < c.timers.wake.val)
  | idleClosed (hwake : c.timers.wake ≠ seq.FAR ∧ c.timers.wake.val ≤ now.val)
      (hut : UtDueSyn c now)
  | r2Expired (hret : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val)
      (hout : c.send.una.val < c.send.max.val)
      (hr2 : c.retrans.una_since.val < seq.FAR.val ∧ c.retrans.r2_syn_ms.val < seq.FAR.val ∧
        c.retrans.r2_syn_ms.val ≤ now.val - c.retrans.una_since.val)
  | stayedLive (hwake : c.timers.wake ≠ seq.FAR ∧ c.timers.wake.val ≤ now.val)
      (rtoFired : Bool)
      (hrto_iff : rtoFired = true ↔
        c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val ∧ c.send.una.val < c.send.max.val)
      (hr2_not : rtoFired = true →
        seq.FAR.val ≤ c.retrans.una_since.val ∨ seq.FAR.val ≤ c.retrans.r2_syn_ms.val ∨
        now.val - c.retrans.una_since.val < c.retrans.r2_syn_ms.val)

private theorem post_restore_tw_timers {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (s1_r1 c_tw s2 : conn.Conn B E) (now : U64)
    (hrst1 : s1_r1.reset = conn.Reset.None)
    (hrtw : arrive.Conn.restore_time_wait bR bM eR eM s1_r1 = ok c_tw)
    (hpost : (do
      let b4 ← conn.Conn.time_wait_due bR bM eR eM c_tw now
      if b4 then
        arrive.Conn.close_row bR bM eR eM
          { c_tw with reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true } }
      else ok c_tw) = ok s2) :
    s2.timers.ack = seq.FAR ∧ s2.timers.persist = seq.FAR ∧
    s2.timers.wake.val = min s2.timers.retransmit.val (min s2.timers.persist.val
      (min s2.timers.time_wait.val (min s2.timers.ack.val s2.timers.idle.val))) := by
  have htimers_none : conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
      conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.time_wait = seq.FAR ∧
      conn.Timers.NONE.idle = seq.FAR ∧ conn.Timers.NONE.wake = seq.FAR := by
    simp [conn.Timers.NONE]
  obtain ⟨m0, tws0, -, hrtw_spec, -, -, -⟩ := restore_time_wait_spec bR bM eR eM s1_r1
  have hctw_eq := ok_inj (hrtw.symm.trans hrtw_spec)
  obtain ⟨b4, hb4, -⟩ := time_wait_due_spec bR bM eR eM c_tw now
  rw [hb4, bind_ok] at hpost
  cases b4 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpost
    have hs2_eq := (ok_inj hpost).symm.trans hctw_eq
    refine ⟨by rw [hs2_eq]; exact htimers_none.1, by rw [hs2_eq]; exact htimers_none.2.1, ?_⟩
    rw [hs2_eq]
    have hfar := far_val
    have hle : s1_r1.reopen.saved.time_wait_at.val ≤ U64.max := by scalar_tac
    simp only [htimers_none.1, htimers_none.2.1, htimers_none.2.2.1,
      htimers_none.2.2.2.2.1, hfar]
    omega
  | true =>
    simp only [↓reduceIte] at hpost
    have hrst_tw : c_tw.reset = conn.Reset.None := by rw [hctw_eq]; exact hrst1
    unfold arrive.Conn.close_row at hpost
    obtain ⟨rs, hrs, -, -, -⟩ := reopenState_none_full_spec
    simp only [hrst_tw, hrs, lift, bind_ok] at hpost
    have hs2_eq := (ok_inj hpost).symm
    rw [hs2_eq]
    refine ⟨htimers_none.1, htimers_none.2.1, ?_⟩
    simp [htimers_none.1, htimers_none.2.1, htimers_none.2.2.1,
      htimers_none.2.2.2.1, htimers_none.2.2.2.2.1, htimers_none.2.2.2.2.2]

theorem tick_syn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64)
    (hsyn : c.state = .SynSent ∨ c.state = .SynReceived)
    (huna_eq : c.send.una = c.send.iss)
    (hnow : c.now.val ≤ now.val)
    (hrst : c.reset = .None)
    (hcms : ColdMaskSound c)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
    (hcg : CongestionWf c.congestion c.cc.cubic)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val)
    (hmax_hi : c.send.max.val < seq.LIMIT.val)
    (htw_far : c.timers.time_wait = seq.FAR ∧ c.reopen.tw_at_far = false)
    (hid_min : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val) :
    let r1Fire := (c.retrans.una_since < seq.FAR) && (c.retrans.r1_ms.val ≤ now.val - c.retrans.una_since.val)
    let r1New := r1Fire && (!c.retrans.r1_advised)
    let r1On := r1New && repOn c.reports.enabled
    let rep1 : conn.Reports :=
      { c.reports with
        r1 := if r1On then true else c.reports.r1,
        pending := if r1On then true else c.reports.pending }
    ∃ (c' : conn.Conn B E) (out : TickSynOutcome c now),
      output.Conn.tick bR bM eR eM c now = ok c' ∧
      (match out with
       | .noTimerDue _ => c' = { c with now := now }
       | .idleClosed _ _ =>
           ∃ rs : conn.ReopenState,
             rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false ∧
             c' = { c with
               state := .Closed, owes := false, ack_owed := false, changed := true,
               keep_alive_owed := conn.KeepAlive.No,
               cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
               now := now,
               timers := conn.Timers.NONE,
               send := { c.send with fin := .None, buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
               recv := { c.recv with
                 buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
                 early := { c.recv.early with len := 0#usize } },
               keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
               reports := { c.reports with
                 close := if c.send.max > c.send.una then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
                 pending := true },
               reopen := rs,
               sacked := { c.sacked with len := 0#usize } }
       | .r2Expired _ _ _ =>
           (c.state = .SynReceived → c.reopen.from_tw = true → c.reopen.saved.active = true →
             ∃ s1 : conn.Conn B E,
               s1.now = now ∧ s1.owes = true ∧ s1.reopen = c.reopen ∧
                 s1.cold_mask = (if r1New then c.cold_mask ||| conn.COLD_RX else c.cold_mask) ∧
               s1.send = c.send ∧ s1.recv = c.recv ∧ s1.retrans = { c.retrans with
                 r1_advised := if r1Fire then true else c.retrans.r1_advised,
                 negative_advice_owed := if r1Fire then true else c.retrans.negative_advice_owed } ∧
               s1.reports = rep1 ∧
               ∃ c_tw : conn.Conn B E,
                 arrive.Conn.restore_time_wait bR bM eR eM s1 = ok c_tw ∧
                 (do
                   let b4 ← conn.Conn.time_wait_due bR bM eR eM c_tw now
                   if b4 then
                     arrive.Conn.close_row bR bM eR eM
                       { c_tw with reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true } }
                   else ok c_tw) = ok c') ∧
           (c.state = .SynReceived → ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) →
             c.opened = .Passive →
             c'.state = .Listen ∧ c'.owes = true ∧ c'.ack_owed = false ∧
             c'.reset = .None ∧ c'.timers = conn.Timers.NONE ∧
             (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
             c'.now = now ∧ c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.bound = c.bound ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧
             c'.reopen.from_tw = false ∧ c'.reopen.tw_at_far = false ∧ c'.reopen.saved.active = false ∧
             c'.reports = rep1 ∧
             c'.send.fin = .None ∧ c'.send.buffer.storage = c.send.buffer.storage ∧ c'.send.buffer.len = 0#usize ∧
             c'.recv.buffer.storage = c.recv.buffer.storage ∧ c'.recv.buffer.len = 0#usize ∧
             c'.recv.fin = false ∧ c'.recv.early.rows = c.recv.early.rows ∧ c'.recv.early.len = 0#usize ∧
             c'.ack_delay_ms = c.ack_delay_ms ∧ c'.challenge = c.challenge ∧
             c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
             c'.idle = c.idle ∧ c'.rtt_config = c.rtt_config) ∧
           (c.state = .SynSent ∨
             (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) ∧ c.opened = .Active) →
             c'.state = .Closed ∧ c'.owes = false ∧ c'.ack_owed = false ∧
             c'.reset = .None ∧ c'.timers = conn.Timers.NONE ∧
             (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
             c'.now = now ∧ c'.generation = c.generation ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧
             c'.reopen.from_tw = false ∧ c'.reopen.tw_at_far = false ∧ c'.reopen.saved.active = false ∧
             c'.reports = { rep1 with close := conn.CloseReport.Aborted, pending := true } ∧
             c'.send.fin = .None ∧ c'.send.buffer.storage = c.send.buffer.storage ∧ c'.send.buffer.len = 0#usize ∧
             c'.recv.buffer.storage = c.recv.buffer.storage ∧ c'.recv.buffer.len = 0#usize ∧
             c'.recv.early.rows = c.recv.early.rows ∧ c'.recv.early.len = 0#usize ∧
             c'.sacked.rows = c.sacked.rows ∧ c'.sacked.len = 0#usize ∧
             c'.recv.edge = c.recv.edge ∧ c'.recv.next = c.recv.next ∧
             c'.ack_delay_ms = c.ack_delay_ms ∧ c'.challenge = c.challenge ∧
             c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
             c'.idle = c.idle ∧ c'.rtt_config = c.rtt_config)
       | .stayedLive _ rtoFired _ _ =>
           c'.state = c.state ∧ c'.owes = true ∧ c'.now = now ∧
           c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.bound = c.bound ∧
           c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
           c'.agreed = c.agreed ∧ c'.reset = c.reset ∧
           (c'.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
           ColdMaskSound c' ∧
           c'.timers.time_wait = seq.FAR ∧ c'.reopen.tw_at_far = false ∧
           c'.timers.wake.val = min c'.timers.retransmit.val (min c'.timers.persist.val
             (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
           c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
           c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
           c'.send.window = c.send.window ∧ c'.send.max_window = c.send.max_window ∧
           c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
           c'.send.buffer = c.send.buffer ∧ c'.send.fin = c.send.fin ∧
           c'.recv = c.recv ∧ c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
           c'.ts_recent = c.ts_recent ∧ c'.recv_cold = c.recv_cold ∧
           c'.rtt_config = c.rtt_config ∧ (RttProofs.tcp c'.rtt).Bounded ∧
           CongestionWf c'.congestion c'.cc.cubic ∧ c'.cc.algorithm = c.cc.algorithm ∧
           c'.opened = c.opened ∧ c'.reopen = c.reopen ∧ c'.nagle = c.nagle ∧ c'.idle = c.idle ∧
           c'.ack_delay_ms = c.ack_delay_ms ∧ c'.keep_alive_ms = c.keep_alive_ms ∧
           c'.user_timeout_ms = c.user_timeout_ms ∧ c'.keep_alive_owed = c.keep_alive_owed ∧
           c'.probes_unanswered = c.probes_unanswered ∧ c'.probe_answered = c.probe_answered ∧
           c'.last_heard = c.last_heard ∧ c'.outstanding_since = c.outstanding_since ∧
           c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
           c'.offer_timestamps = c.offer_timestamps ∧
           c'.retrans.r1_ms = c.retrans.r1_ms ∧ c'.retrans.r2_ms = c.retrans.r2_ms ∧
           c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.retrans.una_since = c.retrans.una_since ∧
           c'.retrans.probe_since = c.retrans.probe_since ∧
           c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
           c'.reports.enabled = c.reports.enabled ∧ c'.reports.close = c.reports.close ∧
           c'.reports.urgent = c.reports.urgent ∧ c'.reports.urgent_remaining = c.reports.urgent_remaining ∧
           c'.reports.icmp = c.reports.icmp ∧
           (rtoFired = false →
             c'.rtt = c.rtt ∧ c'.congestion = c.congestion ∧ c'.cc = c.cc ∧
             c'.send.next = c.send.next ∧ c'.resend = c.resend ∧
             c'.karn = c.karn ∧ c'.sacked = c.sacked ∧
             c'.retrans = c.retrans ∧ c'.reports = c.reports ∧
             c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until ∧
             (c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val →
               c'.timers.retransmit = seq.FAR ∧ c'.ecn.timer_hold = false) ∧
             (c.timers.retransmit = seq.FAR ∨ now.val < c.timers.retransmit.val →
               c'.timers.retransmit = c.timers.retransmit ∧ c'.ecn.timer_hold = c.ecn.timer_hold)) ∧
           (rtoFired = true →
             c'.send.next = c.send.iss ∧ c'.resend = conn.Resend.No ∧
             c'.karn.active = false ∧ c'.sacked = { c.sacked with len := 0#usize } ∧
             c'.ecn.timer_hold = false ∧
             c'.timers.retransmit.val = min (now.val + min (RttProofs.tcp c'.rtt).rto seq.FAR.val) U64.max ∧
             RttProofs.tcp c'.rtt = RttSpec.FiniteTcp.expire ⟨RttProofs.config c.rtt_config, hvalid⟩ (RttProofs.tcp c.rtt) true ∧
             (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
             (c.agreed.ecn = .Off → c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
             c'.retrans.r1_advised = (if r1Fire then true else c.retrans.r1_advised) ∧
             c'.retrans.negative_advice_owed = (if r1Fire then true else c.retrans.negative_advice_owed) ∧
             c'.reports.r1 = (if r1On then true else c.reports.r1) ∧
             c'.reports.pending = (if r1On then true else c.reports.pending)) ∧
           (c.timers.ack ≠ seq.FAR ∧ c.timers.ack.val ≤ now.val → c'.ack_owed = true ∧ c'.timers.ack = seq.FAR) ∧
           (c.timers.ack = seq.FAR ∨ now.val < c.timers.ack.val → c'.ack_owed = c.ack_owed ∧ c'.timers.ack = c.timers.ack) ∧
           (c.timers.persist ≠ seq.FAR ∧ c.timers.persist.val ≤ now.val → c'.timers.persist = seq.FAR) ∧
           (c.timers.persist = seq.FAR ∨ now.val < c.timers.persist.val → c'.timers.persist = c.timers.persist)) := by
  dsimp only
  unfold output.Conn.tick
  have hnow_step : (if now > c.now then ok now else ok c.now) = ok now := by
    by_cases hgt : now > c.now
    · simp [hgt]
    · have heq : c.now = now := UScalar.eq_of_val_eq (by
        have : ¬ now.val > c.now.val := hgt; omega)
      simp [hgt, heq]
  rw [hnow_step, bind_ok]
  have htw : conn.Conn.time_wait_due bR bM eR eM { c with now := now } now = ok false := by
    unfold conn.Conn.time_wait_due
    rcases hsyn with h | h <;> simp [h, bind_ok]
  rw [htw, bind_ok, reached_spec, bind_ok]
  by_cases hw : ((c.timers.wake != seq.FAR) && (c.timers.wake <= now)) = true
  · have hw_p : c.timers.wake ≠ seq.FAR ∧ c.timers.wake.val ≤ now.val := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hw
      exact ⟨hw.1, hw.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
    let c0 : conn.Conn B E := { c with owes := true, now := now }
    obtain ⟨b1, s1, hid_call, hid_ut, hid_not_ut⟩ := idle_due_syn_spec bR bM eR eM c0 now hsyn huna_eq hrst
    rw [hid_call, bind_ok, uncurry_apply_pair]
    by_cases hi_due : UtDueSyn c now
    · obtain ⟨hb1, rs, hrs_ft, hrs_tw, hrs_act, hs1_eq⟩ := hid_ut hi_due
      subst hb1; subst hs1_eq
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact ⟨_, .idleClosed hw_p hi_due, rfl, ⟨rs, hrs_ft, hrs_tw, hrs_act, rfl⟩⟩
    · obtain ⟨hid_not, hid_yes⟩ := hid_not_ut hi_due
      have hs1_facts : b1 = false ∧ s1.state = c.state ∧ s1.owes = true ∧ s1.now = now ∧
          s1.timers.retransmit = c.timers.retransmit ∧ s1.timers.persist = c.timers.persist ∧
          s1.timers.time_wait = seq.FAR ∧ s1.timers.ack = c.timers.ack ∧
          s1.timers.idle.val = min s1.keep_alive_at.val s1.user_timeout_at.val ∧
          s1.send = c.send ∧ s1.recv = c.recv ∧ s1.agreed = c.agreed ∧
          s1.congestion = c.congestion ∧ s1.rtt = c.rtt ∧ s1.rtt_config = c.rtt_config ∧
          s1.cc = c.cc ∧ s1.ecn = c.ecn ∧ s1.karn = c.karn ∧ s1.sacked = c.sacked ∧
          s1.retrans = c.retrans ∧ s1.reports = c.reports ∧ s1.reopen = c.reopen ∧
          s1.cold_mask = c.cold_mask ∧ s1.ack_owed = c.ack_owed ∧ s1.resend = c.resend ∧
          s1.opened = c.opened ∧ s1.nagle = c.nagle ∧ s1.idle = c.idle ∧
          s1.ack_delay_ms = c.ack_delay_ms ∧ s1.keep_alive_ms = c.keep_alive_ms ∧
          s1.user_timeout_ms = c.user_timeout_ms ∧ s1.keep_alive_owed = c.keep_alive_owed ∧
          s1.probes_unanswered = c.probes_unanswered ∧ s1.probe_answered = c.probe_answered ∧
          s1.last_heard = c.last_heard ∧ s1.outstanding_since = c.outstanding_since ∧
          s1.tos = c.tos ∧ s1.hop_limit = c.hop_limit ∧ s1.challenge = c.challenge ∧
          s1.offer_timestamps = c.offer_timestamps ∧ s1.generation = c.generation ∧
          s1.ends = c.ends ∧ s1.bound = c.bound ∧ s1.reset = c.reset ∧
          s1.tx_base_sum = c.tx_base_sum ∧ s1.tx_max_len = c.tx_max_len ∧
          s1.last_ack_sent = c.last_ack_sent ∧ s1.last_send = c.last_send ∧
          s1.ts_recent = c.ts_recent ∧ s1.recv_cold = c.recv_cold ∧ ColdMaskSound s1 := by
        by_cases hid : c.timers.idle ≠ seq.FAR ∧ c.timers.idle.val ≤ now.val
        · obtain ⟨hb1, ka, ut, idle1, w, hs1_eq, hka_far, _, hid_ut_eq, _⟩ := hid_yes hid
          subst hb1; subst hs1_eq
          have hmin_id : idle1.val = min ka.val ut.val := by
            rw [hid_ut_eq, hka_far, far_val]
            have hle : ut.val ≤ U64.max := by scalar_tac
            omega
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, htw_far.1, rfl, hmin_id,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms⟩
        · have hnid : c.timers.idle = seq.FAR ∨ now.val < c.timers.idle.val := by
            by_cases h1 : c.timers.idle = seq.FAR
            · exact Or.inl h1
            · right; by_contra hle; exact hid ⟨h1, by omega⟩
          obtain ⟨hb1, hs1_eq⟩ := hid_not hnid
          subst hb1; subst hs1_eq
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, htw_far.1, rfl, hid_min,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms⟩
      obtain ⟨hb1, hs1_st, hs1_owes, hs1_now, hs1_ret, hs1_per, hs1_tw, hs1_ack, hs1_id,
        hs1_send, hs1_recv, hs1_ag, hs1_cg, hs1_rtt, hs1_rcfg, hs1_cc, hs1_ecn, hs1_karn,
        hs1_sack, hs1_rtr, hs1_rep, hs1_reop, hs1_cm, hs1_ao, hs1_rsd, hs1_op, hs1_nag,
        hs1_idl, hs1_ad, hs1_km, hs1_um, hs1_ko, hs1_pu, hs1_pa, hs1_lh, hs1_os, hs1_tos,
        hs1_hl, hs1_ch, hs1_ot, hs1_gen, hs1_ends, hs1_bnd, hs1_rst, hs1_tbs, hs1_tml,
        hs1_las, hs1_ls, hs1_tsr, hs1_rc, hs1_cms⟩ := hs1_facts
      rw [hb1, ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
      rw [reached_spec, bind_ok, hs1_ret]
      by_cases hret_due : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val ∧
          c.send.una.val < c.send.max.val
      · have hret_b : ((c.timers.retransmit != seq.FAR) && (c.timers.retransmit <= now)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hret_due.1, hret_due.2.1⟩
        have hgt_b : s1.send.max > s1.send.una := by rw [hs1_send]; exact hret_due.2.2
        simp only [hret_b, hgt_b, ↓reduceIte]
        have hsyn1 : s1.state = .SynSent ∨ s1.state = .SynReceived := by rw [hs1_st]; exact hsyn
        have huna1 : s1.send.una = s1.send.iss := by rw [hs1_send]; exact huna_eq
        have hrst1 : s1.reset = .None := by rw [hs1_rst]; exact hrst
        have hval1 : (RttProofs.config s1.rtt_config).Valid := by rw [hs1_rcfg]; exact hvalid
        have hbnd1 : (RttProofs.tcp s1.rtt).Bounded := by rw [hs1_rtt]; exact hbnd
        have hcg1 : CongestionWf s1.congestion s1.cc.cubic := by rw [hs1_cg, hs1_cc]; exact hcg
        have hmax_lo1 : seq.CYCLE.val < s1.send.max.val := by
          have h := congrArg UScalar.val huna_eq
          rw [hs1_send]; omega
        have hmax_hi1 : s1.send.max.val < seq.LIMIT.val := by rw [hs1_send]; exact hmax_hi
        obtain ⟨s2, hs2_call, hs2_r2, hs2_bo⟩ :=
          retransmit_timeout_syn_spec bR bM eR eM s1 now hsyn1 huna1 hrst1 hval1 hbnd1 hcg1 hmax_lo1 hmax_hi1
        rw [hs2_call, bind_ok]
        by_cases hr2 : c.retrans.una_since.val < seq.FAR.val ∧ c.retrans.r2_syn_ms.val < seq.FAR.val ∧
            c.retrans.r2_syn_ms.val ≤ now.val - c.retrans.una_since.val
        · obtain ⟨hr2_tw, hr2_lis, hr2_cl⟩ := hs2_r2 (by rw [hs1_rtr]; exact hr2)
          have hfar_r : seq.reached seq.FAR now = ok false := by simp [seq.reached]
          have htimers_none : conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
              conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.time_wait = seq.FAR ∧
              conn.Timers.NONE.idle = seq.FAR ∧ conn.Timers.NONE.wake = seq.FAR := by
            simp [conn.Timers.NONE]
          have htail_noop : ∀ (x : conn.Conn B E),
              x.timers.ack = seq.FAR → x.timers.persist = seq.FAR →
              x.timers.wake.val = min x.timers.retransmit.val (min x.timers.persist.val
                (min x.timers.time_wait.val (min x.timers.ack.val x.timers.idle.val))) →
              (do
                let b3 ← seq.reached x.timers.ack now
                let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (x.ack_owed, x.timers.ack)
                let b5 ← seq.reached x.timers.persist now
                let i2 ← conn.Conn.unsent bR bM eR eM { x with ack_owed := b4, timers := { x.timers with ack := i1 } }
                let (s, b6) ← match x.state with
                  | conn.State.Closed => ok (conn.State.Closed, false) | conn.State.Listen => ok (conn.State.Listen, false)
                  | conn.State.SynSent => ok (conn.State.SynSent, true) | conn.State.SynReceived => ok (conn.State.SynReceived, true)
                  | conn.State.Established => ok (conn.State.Established, false) | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                  | conn.State.FinWait2 => ok (conn.State.FinWait2, false) | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                  | conn.State.Closing => ok (conn.State.Closing, false) | conn.State.LastAck => ok (conn.State.LastAck, false)
                  | conn.State.TimeWait => ok (conn.State.TimeWait, false)
                let i3 ← if b5 && (((i2 = 0#u64) || (x.send.next != x.send.una)) || b6) then ok seq.FAR else ok x.timers.persist
                let t ← conn.Timers.settle { x.timers with persist := i3, ack := i1 }
                ok { x with state := s, ack_owed := b4, timers := t }) = ok x := by
            intro x hx_ack hx_per hx_wake
            rw [hx_ack, hfar_r, bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
            rw [hx_per, hfar_r, bind_ok]
            obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM _
            rw [hu, bind_ok]
            apply bind_ok_congr (a := (x.state, match x.state with | .SynSent | .SynReceived => true | _ => false))
            · cases x.state <;> rfl
            · simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
              obtain ⟨w0, hw0, hw0_v⟩ := timers_settle_spec { x.timers with persist := seq.FAR, ack := seq.FAR }
              rw [hw0, bind_ok]
              have hw0_eq : w0 = x.timers.wake := by
                apply UScalar.eq_of_val_eq
                rw [hw0_v, hx_wake]; dsimp only; rw [hx_per, hx_ack]
              have ht_eq : ({ x.timers with persist := seq.FAR, ack := seq.FAR, wake := w0 } : conn.Timers) = x.timers := by
                cases hxt : x.timers
                rw [hxt] at hx_ack hx_per hw0_eq
                simp only at hx_ack hx_per hw0_eq
                simp [hx_ack, hx_per, hw0_eq]
              rw [ht_eq]
          let r1Fire1 := (s1.retrans.una_since < seq.FAR) && (s1.retrans.r1_ms.val ≤ now.val - s1.retrans.una_since.val)
          let r1On1 := (r1Fire1 && (!s1.retrans.r1_advised)) && repOn s1.reports.enabled
          let s1_r1 : conn.Conn B E :=
            { s1 with
              cold_mask := if (r1Fire1 && !s1.retrans.r1_advised) then s1.cold_mask ||| conn.COLD_RX
                else s1.cold_mask,
              retrans := { s1.retrans with
                r1_advised := if r1Fire1 then true else s1.retrans.r1_advised,
                negative_advice_owed := if r1Fire1 then true else s1.retrans.negative_advice_owed },
              reports := { s1.reports with
                r1 := if r1On1 then true else s1.reports.r1,
                pending := if r1On1 then true else s1.reports.pending } }
          rcases hsyn with hss | hsr
          · obtain ⟨rs, hrs_ft, hrs_tw, hrs_act, hs2_eq⟩ := hr2_cl (Or.inl (by rw [hs1_st]; exact hss))
            have htail : _ = ok s2 := htail_noop s2 (by rw [hs2_eq]; exact htimers_none.1)
              (by rw [hs2_eq]; exact htimers_none.2.1)
              (by rw [hs2_eq]; simp [htimers_none.1, htimers_none.2.1, htimers_none.2.2.1,
                htimers_none.2.2.2.1, htimers_none.2.2.2.2.1, htimers_none.2.2.2.2.2])
            refine ⟨s2, .r2Expired ⟨hret_due.1, hret_due.2.1⟩ hret_due.2.2 hr2, htail,
              (fun hc => by rw [hss] at hc; cases hc),
              (fun hc => by rw [hss] at hc; cases hc), fun _ => ?_⟩
            rw [hs2_eq]
            refine ⟨rfl, rfl, rfl, hrst1, rfl, clear_deferred_zero _,
              hs1_now, hs1_gen, rfl, rfl, rfl, hrs_ft, hrs_tw, hrs_act,
              by simp [hs1_rtr, hs1_rep], rfl, by rw [hs1_send], rfl, by rw [hs1_recv], rfl,
              by rw [hs1_recv], rfl, by rw [hs1_sack], rfl, by rw [hs1_recv], by rw [hs1_recv],
              hs1_ad, hs1_ch, hs1_km, hs1_um, hs1_idl, hs1_rcfg⟩
          · by_cases htw_re : c.reopen.from_tw = true ∧ c.reopen.saved.active = true
            · obtain ⟨c_tw, hrtw, hpost_tw⟩ :=
                hr2_tw (by rw [hs1_st]; exact hsr) (by rw [hs1_reop]; exact htw_re.1)
                  (by rw [hs1_reop]; exact htw_re.2)
              have hs2_timers := post_restore_tw_timers bR bM eR eM s1_r1 c_tw s2 now hrst1 hrtw hpost_tw
              have htail : _ = ok s2 := htail_noop s2 hs2_timers.1 hs2_timers.2.1 hs2_timers.2.2
              refine ⟨s2, .r2Expired ⟨hret_due.1, hret_due.2.1⟩ hret_due.2.2 hr2, htail,
                (fun _ _ _ => ⟨s1_r1, hs1_now, hs1_owes, hs1_reop,
                  by simp only [s1_r1, r1Fire1, hs1_rtr, hs1_cm], hs1_send, hs1_recv,
                  by simp only [s1_r1, r1Fire1, hs1_rtr],
                  by simp only [s1_r1, r1On1, r1Fire1, hs1_rtr, hs1_rep], c_tw, hrtw, hpost_tw⟩),
                (fun _ h _ => absurd htw_re h),
                (fun h => h.elim (fun hc => by rw [hsr] at hc; cases hc) (fun h1 => absurd htw_re h1.1))⟩
            · by_cases hop : c.opened = .Passive
              · have hla : arrive.Conn.listen_again bR bM eR eM s1_r1 = ok s2 :=
                  hr2_lis (by rw [hs1_st]; exact hsr) (by rw [hs1_reop]; exact htw_re) (by rw [hs1_op]; exact hop)
                obtain ⟨m0, rs0, hla_spec, hm0_z, hrs0_ft, hrs0_tw, hrs0_act⟩ := listen_again_spec bR bM eR eM s1_r1
                have hs2_eq := ok_inj (hla.symm.trans hla_spec)
                have htail : _ = ok s2 := htail_noop s2 (by rw [hs2_eq]; exact htimers_none.1)
                  (by rw [hs2_eq]; exact htimers_none.2.1)
                  (by rw [hs2_eq]; simp [htimers_none.1, htimers_none.2.1, htimers_none.2.2.1,
                    htimers_none.2.2.2.1, htimers_none.2.2.2.2.1, htimers_none.2.2.2.2.2])
                refine ⟨s2, .r2Expired ⟨hret_due.1, hret_due.2.1⟩ hret_due.2.2 hr2, htail,
                  (fun _ h1 h2 => absurd ⟨h1, h2⟩ htw_re), (fun _ _ _ => ?_),
                  (fun h => h.elim (fun hc => by rw [hsr] at hc; cases hc) (fun h1 => by have h2 := h1.2; rw [hop] at h2; cases h2))⟩
                rw [hs2_eq]
                refine ⟨rfl, hs1_owes, rfl, hrst1, rfl, hm0_z,
                  hs1_now, hs1_gen, hs1_ends, hs1_bnd, rfl, rfl, rfl,
                  hrs0_ft, hrs0_tw, hrs0_act, by simp only [s1_r1, r1On1, r1Fire1, hs1_rtr, hs1_rep],
                  rfl, by rw [hs1_send], rfl, by rw [hs1_recv], rfl, rfl, by rw [hs1_recv], rfl,
                  hs1_ad, hs1_ch, hs1_km, hs1_um, hs1_idl, hs1_rcfg⟩
              · have hop_act : c.opened = .Active := by cases h : c.opened <;> simp_all
                obtain ⟨rs, hrs_ft, hrs_tw, hrs_act, hs2_eq⟩ :=
                  hr2_cl (Or.inr ⟨by rw [hs1_reop]; exact htw_re, by rw [hs1_op]; exact hop_act⟩)
                have htail : _ = ok s2 := htail_noop s2 (by rw [hs2_eq]; exact htimers_none.1)
                  (by rw [hs2_eq]; exact htimers_none.2.1)
                  (by rw [hs2_eq]; simp [htimers_none.1, htimers_none.2.1, htimers_none.2.2.1,
                    htimers_none.2.2.2.1, htimers_none.2.2.2.2.1, htimers_none.2.2.2.2.2])
                refine ⟨s2, .r2Expired ⟨hret_due.1, hret_due.2.1⟩ hret_due.2.2 hr2, htail,
                  (fun _ h1 h2 => absurd ⟨h1, h2⟩ htw_re),
                  (fun _ _ hc => absurd hc hop), fun _ => ?_⟩
                rw [hs2_eq]
                refine ⟨rfl, rfl, rfl, hrst1, rfl, clear_deferred_zero _,
                  hs1_now, hs1_gen, rfl, rfl, rfl, hrs_ft, hrs_tw, hrs_act,
                  by simp [hs1_rtr, hs1_rep], rfl, by rw [hs1_send], rfl, by rw [hs1_recv], rfl,
                  by rw [hs1_recv], rfl, by rw [hs1_sack], rfl, by rw [hs1_recv], by rw [hs1_recv],
                  hs1_ad, hs1_ch, hs1_km, hs1_um, hs1_idl, hs1_rcfg⟩
        · have hr2_f : seq.FAR.val ≤ c.retrans.una_since.val ∨ seq.FAR.val ≤ c.retrans.r2_syn_ms.val ∨
              now.val - c.retrans.una_since.val < c.retrans.r2_syn_ms.val := by
            by_cases h1 : c.retrans.una_since.val < seq.FAR.val
            · by_cases h2 : c.retrans.r2_syn_ms.val < seq.FAR.val
              · right; right; by_contra hle; exact hr2 ⟨h1, h2, by omega⟩
              · right; left; omega
            · left; omega
          have hs2_f := hs2_bo (by rw [hs1_rtr]; exact hr2_f)
          rcases hs2_f with ⟨f_st, f_ow, f_ao, f_ch, f_nag, f_idl, f_rsd, f_ko, f_tsr, f_def, f_cms,
            _, _, f_now, f_las, f_ls, f_ad, f_ends, f_tbs, f_tml, f_ag,
            f_per, f_tw, f_ack, f_id, f_ret, f_send, f_recv, f_cg, _, _, _, f_rbnd, f_rexp, f_rcfg,
            f_op, _, f_pu, f_pa, f_bnd, f_rst, f_km, f_um, f_lh, _, f_os, f_ka, f_ut, f_gen,
            f_r1m, f_r2m, f_r2s, f_us, f_ps, f_karn, f_tos, f_hl, f_chl, f_reop, f_ee, f_eo, f_th,
            f_eon, f_eoff, f_sack, f_rc, f_alg, f_ot, f_ren, f_rcl, f_rurg, f_rur, f_ricmp,
            f_r1a, f_na, f_r1r, f_rpen⟩
          let ackDue := ((s2.timers.ack != seq.FAR) && (s2.timers.ack <= now))
          let b4 := if ackDue then true else s2.ack_owed
          let i1 := if ackDue then seq.FAR else s2.timers.ack
          let perDue := ((s2.timers.persist != seq.FAR) && (s2.timers.persist <= now))
          let i3 := if perDue then seq.FAR else s2.timers.persist
          obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM
            { s2 with ack_owed := b4, timers := { s2.timers with ack := i1 } }
          obtain ⟨w_out, hw_out, hw_out_v⟩ := timers_settle_spec { s2.timers with persist := i3, ack := i1 }
          let c_out : conn.Conn B E :=
            { s2 with ack_owed := b4, timers := { s2.timers with persist := i3, ack := i1, wake := w_out } }
          have hack_eq : ackDue = ((c.timers.ack != seq.FAR) && (c.timers.ack <= now)) := by
            simp only [ackDue, f_ack, hs1_ack]
          have hper_eq : perDue = ((c.timers.persist != seq.FAR) && (c.timers.persist <= now)) := by
            simp only [perDue, f_per, hs1_per]
          refine ⟨c_out, .stayedLive hw_p true (by simp [hret_due]) (fun _ => hr2_f), ?_, ?_⟩
          · rw [reached_spec, bind_ok]
            apply bind_ok_congr (a := (b4, i1))
            · dsimp only [b4, i1, ackDue]; split <;> rfl
            · simp only [uncurry_apply_pair]
              rw [reached_spec, bind_ok, hu, bind_ok]
              apply bind_ok_congr (a := (s2.state, true))
              · rw [f_st, hs1_st]; rcases hsyn with h | h <;> simp [h]
              · simp only [uncurry_apply_pair, Bool.or_true, Bool.and_true]
                apply bind_ok_congr (a := i3)
                · dsimp only [i3, perDue]; split <;> rfl
                · rw [hw_out, bind_ok]
          · refine ⟨f_st.trans hs1_st, f_ow.trans hs1_owes, f_now.trans hs1_now,
              f_gen.trans hs1_gen, f_ends.trans hs1_ends, f_bnd.trans hs1_bnd,
              f_tbs.trans hs1_tbs, f_tml.trans hs1_tml, f_ag.trans hs1_ag, f_rst.trans hs1_rst,
              f_def.trans (by rw [hs1_cm]), f_cms,
              f_tw.trans hs1_tw, by rw [f_reop, hs1_reop]; exact htw_far.2,
              hw_out_v, by rw [f_id, f_ka, f_ut]; exact hs1_id,
              by rw [f_send, hs1_send], by rw [f_send, hs1_send], by rw [f_send, hs1_send],
              by rw [f_send, hs1_send], by rw [f_send, hs1_send], by rw [f_send, hs1_send],
              by rw [f_send, hs1_send], by rw [f_send, hs1_send], by rw [f_send, hs1_send],
              f_recv.trans hs1_recv, f_las.trans hs1_las, f_ls.trans hs1_ls,
              f_tsr.trans hs1_tsr, f_rc.trans hs1_rc, f_rcfg.trans hs1_rcfg, f_rbnd,
              f_cg, f_alg.trans (by rw [hs1_cc]), f_op.trans hs1_op, f_reop.trans hs1_reop,
              f_nag.trans hs1_nag, f_idl.trans hs1_idl, f_ad.trans hs1_ad,
              f_km.trans hs1_km, f_um.trans hs1_um, f_ko.trans hs1_ko,
              f_pu.trans hs1_pu, f_pa.trans hs1_pa, f_lh.trans hs1_lh, f_os.trans hs1_os,
              f_tos.trans hs1_tos, f_hl.trans hs1_hl, f_chl.trans hs1_ch, f_ot.trans hs1_ot,
              f_r1m.trans (by rw [hs1_rtr]), f_r2m.trans (by rw [hs1_rtr]),
              f_r2s.trans (by rw [hs1_rtr]), f_us.trans (by rw [hs1_rtr]),
              f_ps.trans (by rw [hs1_rtr]),
              f_ee.trans (by rw [hs1_ecn]), f_eo.trans (by rw [hs1_ecn]),
              f_ren.trans (by rw [hs1_rep]), f_rcl.trans (by rw [hs1_rep]),
              f_rurg.trans (by rw [hs1_rep]), f_rur.trans (by rw [hs1_rep]),
              f_ricmp.trans (by rw [hs1_rep]),
              (fun hf => by cases hf),
              (fun _ => ⟨by rw [f_send, hs1_send], f_rsd, f_karn, by rw [f_sack, hs1_sack], f_th,
                f_ret, by simpa [hs1_rcfg, hs1_rtt] using f_rexp,
                (fun hon => by simpa [hs1_send] using f_eon (by rw [hs1_ag]; exact hon)),
                (fun hoff => by simpa [hs1_ecn] using f_eoff (by rw [hs1_ag]; exact hoff)),
                by simpa [hs1_rtr] using f_r1a, by simpa [hs1_rtr] using f_na,
                by simpa [hs1_rtr, hs1_rep] using f_r1r, by simpa [hs1_rtr, hs1_rep] using f_rpen⟩),
              (fun ha => by
                have htrue : ackDue = true := by rw [hack_eq]; simp [ha.1, ha.2]
                simp [c_out, b4, i1, htrue]),
              (fun ha => by
                have hfalse : ackDue = false := by
                  rw [hack_eq]; simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
                  rcases ha with h1 | h2
                  · left; exact h1
                  · right; intro hle; change c.timers.ack.val ≤ now.val at hle; omega
                simp [c_out, b4, i1, hfalse, f_ao, hs1_ao, f_ack, hs1_ack]),
              (fun hp => by
                have htrue : perDue = true := by rw [hper_eq]; simp [hp.1, hp.2]
                simp [c_out, i3, htrue]),
              (fun hp => by
                have hfalse : perDue = false := by
                  rw [hper_eq]; simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
                  rcases hp with h1 | h2
                  · left; exact h1
                  · right; intro hle; change c.timers.persist.val ≤ now.val at hle; omega
                simp [c_out, i3, hfalse, f_per, hs1_per])⟩
      · have hs2_ex : ∃ s2 : conn.Conn B E,
            (if ((c.timers.retransmit != seq.FAR) && (c.timers.retransmit <= now)) = true then
              if s1.send.max > s1.send.una then
                output.Conn.retransmit_timeout bR bM eR eM s1 now
              else
                conn.Conn.refresh_cold_mask bR bM eR eM
                  { s1 with timers := { s1.timers with retransmit := seq.FAR }, ecn := { s1.ecn with timer_hold := false } }
             else ok s1) = ok s2 ∧
            s2.state = c.state ∧ s2.owes = true ∧ s2.now = now ∧
            s2.timers.persist = c.timers.persist ∧ s2.timers.time_wait = seq.FAR ∧
            s2.timers.ack = c.timers.ack ∧ s2.timers.idle = s1.timers.idle ∧
            s2.keep_alive_at = s1.keep_alive_at ∧ s2.user_timeout_at = s1.user_timeout_at ∧
            (s2.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
            ColdMaskSound s2 ∧
            s2.send = c.send ∧ s2.recv = c.recv ∧ s2.agreed = c.agreed ∧
            s2.congestion = c.congestion ∧ s2.rtt = c.rtt ∧ s2.rtt_config = c.rtt_config ∧
            s2.cc = c.cc ∧ s2.karn = c.karn ∧ s2.sacked = c.sacked ∧
            s2.retrans = c.retrans ∧ s2.reports = c.reports ∧ s2.reopen = c.reopen ∧
            s2.ack_owed = c.ack_owed ∧ s2.resend = c.resend ∧
            s2.opened = c.opened ∧ s2.nagle = c.nagle ∧ s2.idle = c.idle ∧
            s2.ack_delay_ms = c.ack_delay_ms ∧ s2.keep_alive_ms = c.keep_alive_ms ∧
            s2.user_timeout_ms = c.user_timeout_ms ∧ s2.keep_alive_owed = c.keep_alive_owed ∧
            s2.probes_unanswered = c.probes_unanswered ∧ s2.probe_answered = c.probe_answered ∧
            s2.last_heard = c.last_heard ∧ s2.outstanding_since = c.outstanding_since ∧
            s2.tos = c.tos ∧ s2.hop_limit = c.hop_limit ∧ s2.challenge = c.challenge ∧
            s2.offer_timestamps = c.offer_timestamps ∧ s2.generation = c.generation ∧
            s2.ends = c.ends ∧ s2.bound = c.bound ∧ s2.reset = c.reset ∧
            s2.tx_base_sum = c.tx_base_sum ∧ s2.tx_max_len = c.tx_max_len ∧
            s2.last_ack_sent = c.last_ack_sent ∧ s2.last_send = c.last_send ∧
            s2.ts_recent = c.ts_recent ∧ s2.recv_cold = c.recv_cold ∧
            s2.ecn.enabled = c.ecn.enabled ∧ s2.ecn.ece_owed = c.ecn.ece_owed ∧
            s2.ecn.cwr_owed = c.ecn.cwr_owed ∧ s2.ecn.reduced_until = c.ecn.reduced_until ∧
            (c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val →
              s2.timers.retransmit = seq.FAR ∧ s2.ecn.timer_hold = false) ∧
            (c.timers.retransmit = seq.FAR ∨ now.val < c.timers.retransmit.val →
              s2.timers.retransmit = c.timers.retransmit ∧ s2.ecn.timer_hold = c.ecn.timer_hold) := by
          by_cases hr_b : ((c.timers.retransmit != seq.FAR) && (c.timers.retransmit <= now)) = true
          · have hr_p : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val := by
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hr_b; exact ⟨hr_b.1, hr_b.2⟩
            have hle_m : ¬ (s1.send.max > s1.send.una) := by
              rw [hs1_send]; intro hgt; exact hret_due ⟨hr_p.1, hr_p.2, hgt⟩
            simp only [hr_b, hle_m, ↓reduceIte]
            obtain ⟨m2, hm2, hm2_def⟩ := refresh_cold_mask_spec bR bM eR eM
              { s1 with timers := { s1.timers with retransmit := seq.FAR }, ecn := { s1.ecn with timer_hold := false } }
            have hcms2 := refresh_cold_mask_sound bR bM eR eM
              { s1 with timers := { s1.timers with retransmit := seq.FAR }, ecn := { s1.ecn with timer_hold := false } } m2 hm2
            exact ⟨_, hm2, hs1_st, hs1_owes, hs1_now, hs1_per, hs1_tw, hs1_ack, rfl, rfl, rfl,
              hm2_def.trans (by rw [hs1_cm]), hcms2,
              hs1_send, hs1_recv, hs1_ag, hs1_cg, hs1_rtt, hs1_rcfg, hs1_cc, hs1_karn, hs1_sack,
              hs1_rtr, hs1_rep, hs1_reop, hs1_ao, hs1_rsd, hs1_op, hs1_nag, hs1_idl,
              hs1_ad, hs1_km, hs1_um, hs1_ko, hs1_pu, hs1_pa, hs1_lh, hs1_os, hs1_tos, hs1_hl,
              hs1_ch, hs1_ot, hs1_gen, hs1_ends, hs1_bnd, hs1_rst, hs1_tbs, hs1_tml,
              hs1_las, hs1_ls, hs1_tsr, hs1_rc, by rw [hs1_ecn], by rw [hs1_ecn],
              by rw [hs1_ecn], by rw [hs1_ecn],
              (fun _ => ⟨rfl, rfl⟩),
              (fun hbad => by rcases hbad with h1 | h2 <;> [exact absurd h1 hr_p.1; omega])⟩
          · have hr_f : c.timers.retransmit = seq.FAR ∨ now.val < c.timers.retransmit.val := by
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hr_b
              by_cases h1 : c.timers.retransmit = seq.FAR; · exact Or.inl h1
              · right; have hle : ¬ (c.timers.retransmit.val ≤ now.val) := hr_b h1; omega
            simp only [hr_b, ↓reduceIte]
            exact ⟨s1, rfl, hs1_st, hs1_owes, hs1_now, hs1_per, hs1_tw, hs1_ack, rfl, rfl, rfl,
              by rw [hs1_cm], hs1_cms,
              hs1_send, hs1_recv, hs1_ag, hs1_cg, hs1_rtt, hs1_rcfg, hs1_cc, hs1_karn, hs1_sack,
              hs1_rtr, hs1_rep, hs1_reop, hs1_ao, hs1_rsd, hs1_op, hs1_nag, hs1_idl,
              hs1_ad, hs1_km, hs1_um, hs1_ko, hs1_pu, hs1_pa, hs1_lh, hs1_os, hs1_tos, hs1_hl,
              hs1_ch, hs1_ot, hs1_gen, hs1_ends, hs1_bnd, hs1_rst, hs1_tbs, hs1_tml,
              hs1_las, hs1_ls, hs1_tsr, hs1_rc, by rw [hs1_ecn], by rw [hs1_ecn],
              by rw [hs1_ecn], by rw [hs1_ecn],
              (fun hbad => by rcases hr_f with h1 | h2 <;> [exact absurd h1 hbad.1; omega]),
              (fun _ => ⟨hs1_ret, by rw [hs1_ecn]⟩)⟩
        obtain ⟨s2, hs2_eq, f_st, f_ow, f_now, f_per, f_tw, f_ack, f_id, f_ka, f_ut, f_def, f_cms,
          f_send, f_recv, f_ag, f_cg, f_rtt, f_rcfg, f_cc, f_karn, f_sack, f_rtr, f_rep, f_reop,
          f_ao, f_rsd, f_op, f_nag, f_idl, f_ad, f_km, f_um, f_ko, f_pu, f_pa, f_lh, f_os,
          f_tos, f_hl, f_ch, f_ot, f_gen, f_ends, f_bnd, f_rst, f_tbs, f_tml, f_las, f_ls,
          f_tsr, f_rc, f_ee, f_eo, f_cwr, f_red, f_ret_y, f_ret_n⟩ := hs2_ex
        rw [hs2_eq, bind_ok]
        let ackDue := ((s2.timers.ack != seq.FAR) && (s2.timers.ack <= now))
        let b4 := if ackDue then true else s2.ack_owed
        let i1 := if ackDue then seq.FAR else s2.timers.ack
        let perDue := ((s2.timers.persist != seq.FAR) && (s2.timers.persist <= now))
        let i3 := if perDue then seq.FAR else s2.timers.persist
        obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM
          { s2 with ack_owed := b4, timers := { s2.timers with ack := i1 } }
        obtain ⟨w_out, hw_out, hw_out_v⟩ := timers_settle_spec { s2.timers with persist := i3, ack := i1 }
        let c_out : conn.Conn B E :=
          { s2 with ack_owed := b4, timers := { s2.timers with persist := i3, ack := i1, wake := w_out } }
        have hack_eq : ackDue = ((c.timers.ack != seq.FAR) && (c.timers.ack <= now)) := by
          simp only [ackDue, f_ack]
        have hper_eq : perDue = ((c.timers.persist != seq.FAR) && (c.timers.persist <= now)) := by
          simp only [perDue, f_per]
        refine ⟨c_out, .stayedLive hw_p false ⟨(fun h => by cases h), (fun h => absurd h hret_due)⟩ (fun h => by cases h), ?_, ?_⟩
        · rw [reached_spec, bind_ok]
          apply bind_ok_congr (a := (b4, i1))
          · dsimp only [b4, i1, ackDue]; split <;> rfl
          · simp only [uncurry_apply_pair]
            rw [reached_spec, bind_ok, hu, bind_ok]
            apply bind_ok_congr (a := (s2.state, true))
            · rw [f_st]; rcases hsyn with h | h <;> simp [h]
            · simp only [uncurry_apply_pair, Bool.or_true, Bool.and_true]
              apply bind_ok_congr (a := i3)
              · dsimp only [i3, perDue]; split <;> rfl
              · rw [hw_out, bind_ok]
        · refine ⟨f_st, f_ow, f_now, f_gen, f_ends, f_bnd, f_tbs, f_tml, f_ag, f_rst, f_def, f_cms,
            f_tw, by rw [f_reop]; exact htw_far.2, hw_out_v, by rw [f_id, f_ka, f_ut]; exact hs1_id,
            by rw [f_send], by rw [f_send], by rw [f_send], by rw [f_send], by rw [f_send],
            by rw [f_send], by rw [f_send], by rw [f_send], by rw [f_send],
            f_recv, f_las, f_ls, f_tsr, f_rc, f_rcfg, by rw [f_rtt]; exact hbnd,
            by rw [f_cg, f_cc]; exact hcg, by rw [f_cc], f_op, f_reop, f_nag, f_idl, f_ad,
            f_km, f_um, f_ko, f_pu, f_pa, f_lh, f_os, f_tos, f_hl, f_ch, f_ot,
            by rw [f_rtr], by rw [f_rtr], by rw [f_rtr], by rw [f_rtr], by rw [f_rtr], f_ee, f_eo,
            by rw [f_rep], by rw [f_rep], by rw [f_rep], by rw [f_rep], by rw [f_rep],
            (fun _ => ⟨f_rtt, f_cg, f_cc, by rw [f_send], f_rsd, f_karn, f_sack, f_rtr, f_rep,
              f_cwr, f_red, f_ret_y, f_ret_n⟩),
            (fun h => by cases h),
            (fun ha => by
              have htrue : ackDue = true := by rw [hack_eq]; simp [ha.1, ha.2]
              simp [c_out, b4, i1, htrue]),
            (fun ha => by
              have hfalse : ackDue = false := by
                rw [hack_eq]; simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
                rcases ha with h1 | h2
                · left; exact h1
                · right; intro hle; change c.timers.ack.val ≤ now.val at hle; omega
              simp [c_out, b4, i1, hfalse, f_ao, f_ack]),
            (fun hp => by
              have htrue : perDue = true := by rw [hper_eq]; simp [hp.1, hp.2]
              simp [c_out, i3, htrue]),
            (fun hp => by
              have hfalse : perDue = false := by
                rw [hper_eq]; simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
                rcases hp with h1 | h2
                · left; exact h1
                · right; intro hle; change c.timers.persist.val ≤ now.val at hle; omega
              simp [c_out, i3, hfalse, f_per])⟩
  · have hw_f : c.timers.wake = seq.FAR ∨ now.val < c.timers.wake.val := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hw
      by_cases h1 : c.timers.wake = seq.FAR
      · exact Or.inl h1
      · right; have hle : ¬ (c.timers.wake.val ≤ now.val) := hw h1; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
    exact ⟨{ c with now := now }, .noTimerDue hw_f, rfl, rfl⟩

end TcpLayerTopHandshakeTickSpecs
