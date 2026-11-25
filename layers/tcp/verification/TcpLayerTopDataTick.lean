import TcpLayerTopDataArriveAck
import TcpLayerTopAssembly

/-! # Per-function `*_spec` lemmas for congestion timeout, `idle_due`, `retransmit_timeout`, `tick`, and `row_would_owe_reset`

Total, invariant-independent per-function specifications for:
* `congestion.flight`, `congestion.loss_threshold`, `congestion.timeout`,
  `congestion.cubic_ssthresh`, `congestion.cubic_timeout`
* `alive.Conn.keep_alive_due`, `alive.Conn.idle_due`
* `output.Conn.retransmit_timeout`, `output.Conn.tick`
* `Tcp.row_would_owe_reset` (for `IsOpenDataState`)

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTick

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv)

/-! ## Local U128 / U64 arithmetic helpers -/

theorem u64_max_val : U64.max = 2 ^ 64 - 1 := by
  simp only [U64.max_def, U64.numBits, UScalarTy.numBits]

theorem u64_scalar_max_val : UScalar.max .U64 = 2 ^ 64 - 1 := by
  rw [u64_max_eq, u64_max_val]

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]

private theorem u128_max_eq : UScalar.max .U128 = 2 ^ 128 - 1 := by
  simp only [UScalar.max, UScalar.size, UScalarTy.numBits]

private theorem u128_cast_u64_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hlt : x.val < 2 ^ 64 := x.bv.isLt
  have hsz : UScalarTy.U128.numBits = 128 := rfl
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_cast_u128_val (x : U128) (hx : x.val ≤ U64.max) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hm : U64.max = 2 ^ 64 - 1 := u64_max_val
  have hsz : UScalarTy.U64.numBits = 64 := rfl
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

theorem seq_reached_spec (at_ now : U64) :
    seq.reached at_ now = ok ((at_ <= now) && (at_ < seq.FAR)) := rfl

/-! ## `congestion.{flight, loss_threshold, timeout, cubic_ssthresh, cubic_timeout}` -/

theorem congestion_flight_spec (una next : U64) :
    ∃ f : U64, congestion.flight una next = ok f ∧ f.val = next.val - una.val := by
  unfold congestion.flight
  exact ok_of_spec (sub0_spec next una)

theorem congestion_loss_threshold_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.loss_threshold flight mss = ok t ∧
      t.val = max (flight.val / 2) (2 * mss.val) := by
  unfold congestion.loss_threshold
  have h2v : (2#u64).val = 2 := rfl
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := flight) (y := 2#u64) (by omega)
  obtain ⟨m, hm, hmv⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [h2v, u64_scalar_max_val]; omega))
  obtain ⟨t, ht, htv⟩ := max64_spec q m
  rw [hq, bind_ok, hm, bind_ok, ht]
  refine ⟨t, rfl, ?_⟩
  rw [htv, hqv, hmv, h2v]

theorem congestion_timeout_spec (c : congestion.Congestion) (flight next : U64)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' : congestion.Congestion, congestion.timeout c flight next = ok c' ∧
      c'.mss = c.mss ∧
      c'.cwnd = c.mss ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = .Timeout ∧
      c'.recover.val = next.val - 1 ∧
      c'.repair = c.repair ∧
      (0 < c.mss.val → 0 < c.ssthresh.val → 0 < c'.ssthresh.val) := by
  unfold congestion.timeout
  obtain ⟨rec, hrec, hrecv⟩ := ok_of_spec (sub0_spec next 1#u64)
  have h1v : (1#u64).val = 1 := rfl
  cases hrc : c.recovery with
  | Timeout =>
    simp only [bind_ok, ↓reduceIte, hrec]
    exact ⟨{ c with
      cwnd := c.mss, duplicate_acks := 0#u64, recovery := .Timeout, recover := rec },
      rfl, rfl, rfl, rfl, rfl, by rw [hrecv, h1v], rfl, fun _ hs => hs⟩
  | None | Fast =>
    obtain ⟨thr, hthr, hthrv⟩ := congestion_loss_threshold_spec flight c.mss hmss
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hthr, hrec]
    exact ⟨{ c with
      cwnd := c.mss, ssthresh := thr, duplicate_acks := 0#u64,
      recovery := .Timeout, recover := rec },
      rfl, rfl, rfl, rfl, rfl, by rw [hrecv, h1v], rfl,
      fun hm _ => by rw [hthrv]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)⟩

theorem congestion_cubic_ssthresh_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.cubic_ssthresh flight mss = ok t ∧
      t.val = max (flight.val * 7 / 10) (2 * mss.val) := by
  unfold congestion.cubic_ssthresh
  have h7v : (7#u128).val = 7 := rfl
  have h10v : (10#u128).val = 10 := rfl
  have h2v : (2#u64).val = 2 := rfl
  have hf_lt : flight.val < 2 ^ 64 := flight.bv.isLt
  have hf128 : (UScalar.cast .U128 flight).val = flight.val := u128_cast_u64_val flight
  obtain ⟨p, hp, hpv⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) (by rw [hf128, h7v, u128_max_eq]; omega))
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := p) (y := 10#u128) (by omega)
  have hq_u64 : q.val ≤ U64.max := by rw [hqv, hpv, hf128, h7v, h10v, u64_max_val]; omega
  have hsc : (UScalar.cast .U64 q).val = q.val := u64_cast_u128_val q hq_u64
  obtain ⟨m, hm, hmv⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [h2v, u64_scalar_max_val]; omega))
  obtain ⟨t, ht, htv⟩ := max64_spec (UScalar.cast .U64 q) m
  simp only [lift, hp, hq, hm, ht, bind_ok]
  refine ⟨t, rfl, ?_⟩
  rw [htv, hsc, hqv, hpv, hf128, h7v, h10v, hmv, h2v]

theorem congestion_cubic_timeout_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_timeout c cb flight next = ok (c', cb') ∧
      c'.mss = c.mss ∧
      c'.cwnd = c.mss ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = .Timeout ∧
      c'.recover.val = next.val - 1 ∧
      c'.repair = c.repair ∧
      (0 < c.mss.val → 0 < c.ssthresh.val → 0 < c'.ssthresh.val) := by
  unfold congestion.cubic_timeout
  obtain ⟨rec, hrec, hrecv⟩ := ok_of_spec (sub0_spec next 1#u64)
  have h1v : (1#u64).val = 1 := rfl
  cases hrc : c.recovery with
  | Timeout =>
    simp only [bind_ok, ↓reduceIte, hrec, uncurry_apply_pair]
    exact ⟨{ c with
      cwnd := c.mss, duplicate_acks := 0#u64, recovery := .Timeout, recover := rec },
      { cb with
      w_max := 0#u64, k_ms := 0#u64, epoch_active := false, cwnd_cnt := 0#u64, est_rem := 0#u64 },
      rfl, rfl, rfl, rfl, rfl, by rw [hrecv, h1v], rfl, fun _ hs => hs⟩
  | None | Fast =>
    obtain ⟨thr, hthr, hthrv⟩ := congestion_cubic_ssthresh_spec flight c.mss hmss
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hthr, hrec, uncurry_apply_pair]
    exact ⟨{ c with
      cwnd := c.mss, ssthresh := thr, duplicate_acks := 0#u64,
      recovery := .Timeout, recover := rec },
      { cb with
      w_max := 0#u64, cwnd_prior := c.cwnd, k_ms := 0#u64, epoch_active := false,
      cwnd_cnt := 0#u64, est_rem := 0#u64 },
      rfl, rfl, rfl, rfl, rfl, by rw [hrecv, h1v], rfl,
      fun hm _ => by rw [hthrv]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)⟩

/-! ## `alive.Conn.keep_alive_due` and `alive.Conn.idle_due` -/

theorem alive_keep_alive_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ c', alive.Conn.keep_alive_due bR bM eR eM c now = ok c' ∧
      c' = { c with keep_alive_owed := c'.keep_alive_owed, keep_alive_from := c'.keep_alive_from } := by
  unfold alive.Conn.keep_alive_due
  cases hst : c.state <;> simp only [bind_ok, uncurry_apply_pair] <;>
    (split <;> exact ⟨_, rfl, by simp [hst]⟩)

theorem alive_idle_due_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hwf_tx : RingWf lwB c.send.buffer) (hwf_rx : RingWf lwB c.recv.buffer) :
    ∃ closed c', alive.Conn.idle_due bR bM eR eM c now = ok (closed, c') ∧
      (closed = true →
        c'.state = .Closed ∧
        c'.ack_owed = false ∧
        c'.changed = true ∧
        c'.timers = conn.Timers.NONE ∧
        c'.send.fin = .None ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        RingWf lwB c'.send.buffer ∧
        RingWf lwB c'.recv.buffer ∧
        c'.send.buffer.storage = c.send.buffer.storage ∧
        c'.recv.buffer.storage = c.recv.buffer.storage ∧
        c'.recv.early.rows = c.recv.early.rows ∧
        c'.sacked.rows = c.sacked.rows ∧
        c'.sacked.len = 0#usize ∧
        c'.rtt_config = c.rtt_config ∧
        c'.rtt = c.rtt ∧
        c'.reports.pending = true ∧
        c'.generation = c.generation ∧
        c'.ends = c.ends ∧
        c'.now = c.now) ∧
      (closed = false →
        c' = { c with
          keep_alive_owed := c'.keep_alive_owed
          keep_alive_from := c'.keep_alive_from
          outstanding_since := c'.outstanding_since
          timers := c'.timers
          keep_alive_at := c'.keep_alive_at
          user_timeout_at := c'.user_timeout_at } ∧
        c'.timers.retransmit = c.timers.retransmit ∧
        c'.timers.ack = c.timers.ack ∧
        c'.timers.time_wait = c.timers.time_wait ∧
        c'.timers.persist = c.timers.persist ∧
        (c'.timers.wake.val =
          min c'.timers.retransmit.val
            (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers)) := by
  unfold alive.Conn.idle_due
  have hbind_cont2 {α β γ : Type} {m : Result α} {f : α → Result (β × γ)}
      {P : α → Prop} {Q : β → γ → Prop}
      (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b c, f a = ok (b, c) ∧ Q b c) :
      ∃ b c, Std.bind m f = ok (b, c) ∧ Q b c := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
  have hka_arm : ∀ (c0 : conn.Conn B E),
      c0 = { c with outstanding_since := c0.outstanding_since } →
      ∃ c2, (do
        let b4 ← seq.reached c.keep_alive_at now
        let self1 ←
          if b4 then alive.Conn.keep_alive_due bR bM eR eM c0 now else ok c0
        let self2 ← alive.Conn.arm_idle bR bM eR eM self1
        ok (false, self2)) = ok (false, c2) ∧
      c2 = { c with
        keep_alive_owed := c2.keep_alive_owed
        keep_alive_from := c2.keep_alive_from
        outstanding_since := c2.outstanding_since
        timers := c2.timers
        keep_alive_at := c2.keep_alive_at
        user_timeout_at := c2.user_timeout_at } ∧
      c2.timers.retransmit = c.timers.retransmit ∧
      c2.timers.ack = c.timers.ack ∧
      c2.timers.time_wait = c.timers.time_wait ∧
      c2.timers.persist = c.timers.persist ∧
      c2.timers.wake.val =
        min c2.timers.retransmit.val
          (min c2.timers.ack.val (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))) := by
    intro c0 hc0
    rw [seq_reached_spec, bind_ok]
    have hstep1 : ∃ c1,
        (if ((c.keep_alive_at <= now) && (c.keep_alive_at < seq.FAR)) = true
         then alive.Conn.keep_alive_due bR bM eR eM c0 now else ok c0) = ok c1 ∧
        c1 = { c with
          keep_alive_owed := c1.keep_alive_owed
          keep_alive_from := c1.keep_alive_from
          outstanding_since := c1.outstanding_since } := by
      by_cases hk : ((c.keep_alive_at <= now) && (c.keep_alive_at < seq.FAR)) = true
      · simp only [hk, ↓reduceIte]
        obtain ⟨c1, hc1, hc1eq⟩ := alive_keep_alive_due_spec bR bM eR eM c0 now
        exact ⟨c1, hc1, by rw [hc1eq, hc0]⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c0, rfl, by rw [hc0]⟩
    obtain ⟨c1, hc1, hc1eq⟩ := hstep1
    obtain ⟨t, ka, ut, harm, hret, hack, htw, hpers, -, hwake, -, -⟩ := alive_arm_idle_spec bR bM eR eM c1
    have hc1_tm : c1.timers = c.timers := by rw [hc1eq]
    rw [hc1, bind_ok, harm, bind_ok]
    refine ⟨{ c1 with timers := t, keep_alive_at := ka, user_timeout_at := ut }, rfl,
      by rw [hc1eq], by rw [hret, hc1_tm], by rw [hack, hc1_tm], by rw [htw, hc1_tm],
      by rw [hpers, hc1_tm], ?_⟩
    show t.wake.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val)))
    rw [hret, hack, htw, hpers]; exact hwake
  have hclose_br :
      ∃ closed c',
        (do
          let cr ← if c.send.max > c.send.una then ok conn.CloseReport.UserTimeout else ok conn.CloseReport.Aborted
          let r ← ring.Ring.clear bR bM c.send.buffer
          let r1 ← ring.Ring.clear bR bM c.recv.buffer
          let r2 ← assemble.Runs.clear eR eM c.recv.early
          let r3 ← assemble.Runs.clear eR eM c.sacked
          let self1 ← arrive.Conn.close_row bR bM eR eM
            { c with
              send := { c.send with buffer := r }
              recv := { c.recv with buffer := r1, early := r2 }
              reports := { c.reports with close := cr, pending := true }
              sacked := r3 }
          ok (true, self1)) = ok (closed, c') ∧
        (closed = true →
          c'.state = .Closed ∧ c'.ack_owed = false ∧ c'.changed = true ∧
          c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
          (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
          RingWf lwB c'.send.buffer ∧ RingWf lwB c'.recv.buffer ∧
          c'.send.buffer.storage = c.send.buffer.storage ∧
          c'.recv.buffer.storage = c.recv.buffer.storage ∧
          c'.recv.early.rows = c.recv.early.rows ∧ c'.sacked.rows = c.sacked.rows ∧
          c'.sacked.len = 0#usize ∧ c'.rtt_config = c.rtt_config ∧ c'.rtt = c.rtt ∧
          c'.reports.pending = true ∧ c'.generation = c.generation ∧ c'.ends = c.ends ∧
          c'.now = c.now) ∧
        (closed = false →
          c' = { c with
            keep_alive_owed := c'.keep_alive_owed, keep_alive_from := c'.keep_alive_from,
            outstanding_since := c'.outstanding_since, timers := c'.timers,
            keep_alive_at := c'.keep_alive_at, user_timeout_at := c'.user_timeout_at } ∧
          c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.ack = c.timers.ack ∧
          c'.timers.time_wait = c.timers.time_wait ∧ c'.timers.persist = c.timers.persist ∧
          (c'.timers.wake.val =
            min c'.timers.retransmit.val
              (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
           c'.timers = c.timers)) := by
    set cr := if c.send.max > c.send.una then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted
    have hcr : (if c.send.max > c.send.una then ok conn.CloseReport.UserTimeout else ok conn.CloseReport.Aborted) = ok cr := by
      dsimp only [cr]; split <;> rfl
    obtain ⟨rtx, hrtx, hrtx_st, -, -, hrtx_wf, -⟩ := ring_clear_spec lwB c.send.buffer hwf_tx
    obtain ⟨rrx, hrrx, hrrx_st, -, -, hrrx_wf, -⟩ := ring_clear_spec lwB c.recv.buffer hwf_rx
    have hcl_early : assemble.Runs.clear eR eM c.recv.early = ok { c.recv.early with len := 0#usize } := rfl
    have hcl_sack : assemble.Runs.clear eR eM c.sacked = ok { c.sacked with len := 0#usize } := rfl
    set c0 : conn.Conn B E :=
      { c with
        send := { c.send with buffer := rtx },
        recv := { c.recv with buffer := rrx, early := { c.recv.early with len := 0#usize } },
        reports := { c.reports with close := cr, pending := true },
        sacked := { c.sacked with len := 0#usize } }
    obtain ⟨c1, hc1, hc1eq, -, hdef1⟩ := arrive_close_row_spec bR bM eR eM c0
    dsimp only [c0] at hc1
    simp only [hcr, hrtx, hrrx, hcl_early, hcl_sack, bind_ok]
    rw [hc1, bind_ok]
    exact ⟨true, c1, rfl, fun _ =>
      ⟨by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], hdef1,
       by rw [hc1eq]; exact hrtx_wf, by rw [hc1eq]; exact hrrx_wf,
       by rw [hc1eq]; exact hrtx_st, by rw [hc1eq]; exact hrrx_st,
       by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
       by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]⟩,
      fun h => absurd h (by decide)⟩
  refine hbind_cont2 (P := fun _ : Bool => True) ?_ ?_
  · cases c.probe_answered <;> exact ⟨_, rfl, trivial⟩
  intro b _
  refine hbind_cont2 (P := fun x : conn.State × Bool => x.1 = c.state) ?_ ?_
  · cases c.state <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨s_st, b1⟩ hs_st; dsimp only at hs_st; subst hs_st; simp only [uncurry_apply_pair]
  obtain ⟨i_el, hi_el, -⟩ := ok_of_spec (sub0_spec now c.outstanding_since)
  rw [hi_el, bind_ok, seq_reached_spec, bind_ok, seq_reached_spec, bind_ok]
  split
  · split
    · split
      · obtain ⟨c2, hc2, hc2eq, hret, hack, htw, hper, hw⟩ :=
          hka_arm { c with outstanding_since := now } rfl
        exact ⟨false, c2, hc2, fun h => absurd h (by decide),
          fun _ => ⟨hc2eq, hret, hack, htw, hper, Or.inl hw⟩⟩
      · exact hclose_br
    · obtain ⟨c2, hc2, hc2eq, hret, hack, htw, hper, hw⟩ := hka_arm c rfl
      exact ⟨false, c2, hc2, fun h => absurd h (by decide),
        fun _ => ⟨hc2eq, hret, hack, htw, hper, Or.inl hw⟩⟩
  · split
    · split
      · obtain ⟨c2, hc2, hc2eq, hret, hack, htw, hper, hw⟩ :=
          hka_arm { c with outstanding_since := now } rfl
        exact ⟨false, c2, hc2, fun h => absurd h (by decide),
          fun _ => ⟨hc2eq, hret, hack, htw, hper, Or.inl hw⟩⟩
      · exact hclose_br
    · exact ⟨false, c, rfl, fun h => absurd h (by decide),
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩⟩

/-! ## `output.Conn.retransmit_timeout` and `output.Conn.tick` -/

private theorem conn_unsent_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM c = ok u := by
  unfold conn.Conn.unsent
  obtain ⟨s, hs, -⟩ := ok_of_spec (sub0_spec c.send.next c.send.una)
  obtain ⟨u, hu, -⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send.buffer.len) s)
  exact ⟨u, by simp only [hs, lift, hu, bind_ok]⟩

theorem output_retransmit_timeout_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send.buffer)
    (hwf_rx : RingWf lwB c.recv.buffer)
    (hmss : c.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.rtt).Bounded) :
    ∃ c', output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send.buffer ∧
      RingWf lwB c'.recv.buffer ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      (RttProofs.config c'.rtt_config).Valid ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.now = c.now ∧
      ((c'.state = .Closed ∧ c'.reports.pending = true) ∨
        (c'.state = c.state ∧
         c'.send.iss = c.send.iss ∧
         c'.send.una = c.send.una ∧
         c'.send.max = c.send.max ∧
         c'.send.window = c.send.window ∧
         c'.send.max_window = c.send.max_window ∧
         c'.send.buffer = c.send.buffer ∧
         c'.send.fin = c.send.fin ∧
         c'.recv = c.recv ∧
         c'.agreed = c.agreed ∧
         c'.owes = c.owes ∧
         c'.ack_owed = c.ack_owed ∧
         c'.reset = c.reset ∧
         c'.resend = .No ∧
         c'.idle = c.idle ∧
         c'.keep_alive_owed = c.keep_alive_owed ∧
         c'.keep_alive_at = c.keep_alive_at ∧
         c'.user_timeout_at = c.user_timeout_at ∧
         c'.probe_answered = c.probe_answered ∧
         c'.tx_base_sum = c.tx_base_sum ∧
         c'.tx_max_len = c.tx_max_len ∧
         (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.congestion.mss = c.congestion.mss ∧
         (c'.congestion.recover = c.congestion.recover ∨
           c'.congestion.recover.val = c.send.max.val - 1) ∧
         (c'.congestion.cwnd = c.congestion.mss ∨ c'.congestion.cwnd = c.congestion.cwnd) ∧
         (0 < c.congestion.mss.val → 0 < c.congestion.cwnd.val → 0 < c.congestion.ssthresh.val →
           0 < c'.congestion.cwnd.val ∧ 0 < c'.congestion.ssthresh.val) ∧
         c'.timers.ack = c.timers.ack ∧
         c'.timers.time_wait = c.timers.time_wait ∧
         c'.timers.idle = c.timers.idle ∧
         c'.send.next = c.send.una)) := by
  unfold output.Conn.retransmit_timeout
  set syn : Bool := decide (c.send.una = c.send.iss)
  set zwp : Bool := decide (¬ (c.send.una = c.send.iss)) && decide (c.send.window = 0#u64)
  set since := if zwp = true then c.retrans.probe_since else c.retrans.una_since
  have hsince : (if (decide (¬ (c.send.una = c.send.iss)) && decide (c.send.window = 0#u64)) = true
      then ok c.retrans.probe_since else ok c.retrans.una_since) = ok since := by
    by_cases h : zwp = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte, since, zwp]
  obtain ⟨elapsed, hel, -⟩ := ok_of_spec (sub0_spec now since)
  set r2 := if c.send.una = c.send.iss then c.retrans.r2_syn_ms else c.retrans.r2_ms
  have hr2 : (if c.send.una = c.send.iss then ok c.retrans.r2_syn_ms else ok c.retrans.r2_ms) = ok r2 := by
    by_cases h : c.send.una = c.send.iss <;> simp only [h, ↓reduceIte, r2]
  have hstep {α β : Type} {m : Result α} {a : α} {f : α → Result β} (hm : m = ok a) :
      Std.bind m f = f a := by rw [hm, bind_ok]
  have hbind_cont {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
      (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok b ∧ Q b) :
      ∃ b, Std.bind m f = ok b ∧ Q b := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
  set pa := match c.probe_answered with | .No => false | .Yes => true
  rw [hsince, bind_ok, hel, bind_ok, hr2, bind_ok]
  rw [hstep (a := pa) (by cases hpa' : c.probe_answered <;> simp [pa, hpa'])]
  refine hbind_cont
    (P := fun x : U8 × Bool × Bool × conn.Reports =>
      (x.1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c.reports.pending = true → x.2.2.2.pending = true))
    ?_ ?_
  · by_cases hr1 : (((since < seq.FAR) && (elapsed >= c.retrans.r1_ms)) && (¬ (zwp && pa))) = true
    · simp only [hr1, ↓reduceIte]
      cases hradv : c.retrans.r1_advised
      · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
        cases he : c.reports.enabled <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
        · exact ⟨(c.cold_mask ||| conn.COLD_RX, true, true, { c.reports with enabled := .Off }), rfl,
            or_cold_rx_deferred c.cold_mask, fun h => h⟩
        · exact ⟨(c.cold_mask ||| conn.COLD_RX, true, true,
            { c.reports with enabled := .On, r1 := true, pending := true }), rfl,
            or_cold_rx_deferred c.cold_mask, fun _ => rfl⟩
      · simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
        exact ⟨(c.cold_mask, true, true, c.reports), rfl, rfl, fun h => h⟩
    · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(c.cold_mask, c.retrans.r1_advised, c.retrans.negative_advice_owed, c.reports), rfl, rfl,
        fun h => h⟩
  rintro ⟨i, b1, b2, r⟩ ⟨hdef_i, hr1_pend⟩
  simp only [uncurry_apply_pair]
  by_cases hr2_hit : ((((since < seq.FAR) && (r2 < seq.FAR)) && (elapsed >= r2)) && (¬ (zwp && pa))) = true
  · simp only [hr2_hit, ↓reduceIte]
    have hstep_st {α β : Type} {m : Result α} {a : α} {f : α → Result β} (hm : m = ok a) :
        Std.bind m f = f a := by rw [hm, bind_ok]
    rw [hstep_st (a := (c.state, false)) (by cases hst : c.state <;> first | exact absurd hst hne_synr | rfl)]
    simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hstep_st (a := false) (by cases hst : c.state <;> first | exact absurd hst hne_synr | rfl)]
    rw [hstep_st (a := (c.opened, match c.opened with | .Passive => true | .Active => false))
      (by cases c.opened <;> rfl)]
    simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨rtx, hrtx, hrtx_st, -, -, hrtx_wf, -⟩ := ring_clear_spec lwB c.send.buffer hwf_tx
    obtain ⟨rrx, hrrx, hrrx_st, -, -, hrrx_wf, -⟩ := ring_clear_spec lwB c.recv.buffer hwf_rx
    have hcl_early : assemble.Runs.clear eR eM c.recv.early = ok { c.recv.early with len := 0#usize } := rfl
    have hcl_sack : assemble.Runs.clear eR eM c.sacked = ok { c.sacked with len := 0#usize } := rfl
    set c0 : conn.Conn B E := { c with
      cold_mask := i
      send := { c.send with buffer := rtx }
      recv := { c.recv with buffer := rrx, early := { c.recv.early with len := 0#usize } }
      retrans := { c.retrans with r1_advised := b1, negative_advice_owed := b2 }
      reports := { r with close := .Aborted, pending := true }
      sacked := { c.sacked with len := 0#usize } }
    obtain ⟨c', hc', hc'eq, -⟩ := arrive_close_row_spec bR bM eR eM c0
    simp only [hrtx, hrrx, hcl_early, hcl_sack, bind_ok]
    erw [hc']
    refine ⟨c', rfl, by rw [hc'eq]; exact hrtx_wf, by rw [hc'eq]; exact hrrx_wf,
      by rw [hc'eq]; exact hrtx_st, by rw [hc'eq]; exact hrrx_st,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq], Or.inl ⟨by rw [hc'eq], by rw [hc'eq]⟩⟩
  · simp only [hr2_hit, Bool.false_eq_true, ↓reduceIte]
    have hcl_sack : assemble.Runs.clear eR eM c.sacked = ok { c.sacked with len := 0#usize } := rfl
    rw [hcl_sack, bind_ok]
    refine hbind_cont
      (P := fun x =>
        x.1 = c.agreed ∧
        x.2.1.mss = c.congestion.mss ∧
        (x.2.1.recover = c.congestion.recover ∨ x.2.1.recover.val = c.send.max.val - 1) ∧
        (x.2.1.cwnd = c.congestion.mss ∨ x.2.1.cwnd = c.congestion.cwnd) ∧
        (0 < c.congestion.mss.val → 0 < c.congestion.cwnd.val → 0 < c.congestion.ssthresh.val →
          0 < x.2.1.cwnd.val ∧ 0 < x.2.1.ssthresh.val))
      ?_ ?_
    · by_cases hz : zwp = true
      · simp only [hz, ↓reduceIte]
        exact ⟨(c.agreed, { c.congestion with duplicate_acks := 0#u64, recovery := .None },
          c.ecn.cwr_owed, c.ecn.reduced_until, c.send_cold.prev_loss_start, c.send_cold.prev_loss_end, c.cc),
          rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, fun _ hcw hss => ⟨hcw, hss⟩⟩
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        rw [hstep (a := (c.agreed.ecn, match c.agreed.ecn with | .On => true | .Off => false))
          (by cases c.agreed.ecn <;> rfl)]
        simp only [uncurry_apply_pair]
        set b5 := if (match c.agreed.ecn with | .On => true | .Off => false) = true then true else c.ecn.cwr_owed
        set i3 := if (match c.agreed.ecn with | .On => true | .Off => false) = true then c.send.max else c.ecn.reduced_until
        rw [hstep (a := (b5, i3)) (by cases h : c.agreed.ecn <;> simp [b5, i3, h])]
        simp only [uncurry_apply_pair]
        rw [hstep (a := (c.congestion.recovery, match c.congestion.recovery with | .Fast => true | _ => false))
          (by cases c.congestion.recovery <;> rfl)]
        simp only [uncurry_apply_pair]
        have hprev : ∃ i4 i5,
            (if (match c.congestion.recovery with | .Fast => true | _ => false) = true then do
              let i6 ← lift (core.num.U64.saturating_add c.congestion.recover 1#u64)
              let span ← seq.max64 c.send_cold.loss_flight 1#u64
              let i7 ← lift (core.num.U64.saturating_add c.send.max span)
              ok (i6, i7)
             else ok (c.send_cold.prev_loss_start, c.send_cold.prev_loss_end)) = ok (i4, i5) := by
          cases c.congestion.recovery <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact ⟨_, _, rfl⟩
          · obtain ⟨sp, hsp, -⟩ := max64_spec c.send_cold.loss_flight 1#u64
            simp only [lift, hsp, bind_ok]; exact ⟨_, _, rfl⟩
          · exact ⟨_, _, rfl⟩
        obtain ⟨i4, i5, hprev_eq⟩ := hprev
        rw [hstep hprev_eq]
        simp only [uncurry_apply_pair]
        obtain ⟨fl, hfl, -⟩ := congestion_flight_spec c.send.una c.send.max
        rw [hfl, bind_ok]
        cases halg : c.cc.algorithm
        · obtain ⟨cg, hcg, hm, hcw, -, -, hrec, -, hss_pos⟩ := congestion_timeout_spec c.congestion fl c.send.max hmss
          erw [hcg]; simp only [bind_ok, uncurry_apply_pair]
          exact ⟨_, rfl, rfl, hm, Or.inr hrec, Or.inl hcw, fun hm_pos _ hss => ⟨by rw [hcw]; exact hm_pos, hss_pos hm_pos hss⟩⟩
        · obtain ⟨cg, cb1, hcg, hm, hcw, -, -, hrec, -, hss_pos⟩ := congestion_cubic_timeout_spec c.congestion c.cc.cubic fl c.send.max hmss
          erw [hcg]; simp only [bind_ok, uncurry_apply_pair]
          exact ⟨_, rfl, rfl, hm, Or.inr hrec, Or.inl hcw, fun hm_pos _ hss => ⟨by rw [hcw]; exact hm_pos, hss_pos hm_pos hss⟩⟩
    rintro ⟨a, cg, b3, i_ecn, i1_pl, i2_pl, cc1⟩ ⟨ha_eq, hcg_mss, hcg_rec, hcg_cw, hcg_pos⟩
    simp only [uncurry_apply_pair]
    set c1 : conn.Conn B E := { c with
      cold_mask := i
      agreed := a
      congestion := cg
      retrans := { c.retrans with r1_advised := b1, negative_advice_owed := b2 }
      karn := { c.karn with active := false }
      reports := r
      ecn := { c.ecn with cwr_owed := b3, reduced_until := i_ecn, timer_hold := false }
      send_cold := { c.send_cold with
        prev_loss_start := i1_pl, prev_loss_end := i2_pl,
        sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64, ep_round_end := 0#u64 }
      sacked := { c.sacked with len := 0#usize }
      cc := cc1 }
    obtain ⟨self1, hself1, hself1_eq, hdef1⟩ := refresh_cold_mask_spec bR bM eR eM c1
    dsimp only [c1] at hself1
    rw [hself1, bind_ok]
    have hs1_send : self1.send = c.send := by rw [hself1_eq]
    have hs1_rtt_cfg : self1.rtt_config = c.rtt_config := by rw [hself1_eq]
    have hs1_rtt : self1.rtt = c.rtt := by rw [hself1_eq]
    obtain ⟨t_rtt, ht_rtt, ht_rtt_eq⟩ := ok_of_spec
      (RttProofs.tcp_expire_spec self1.rtt_config self1.rtt (decide (c.send.una = c.send.iss))
        (by rw [hs1_rtt_cfg]; exact hrtt_cfg) (by rw [hs1_rtt]; exact hrtt_b))
    have ht_rtt_b : (RttProofs.tcp t_rtt).Bounded := by
      rw [ht_rtt_eq]
      exact RttSpec.FiniteTcp.expire_bounded
        ⟨RttProofs.config self1.rtt_config, by rw [hs1_rtt_cfg]; exact hrtt_cfg⟩
        (RttProofs.tcp self1.rtt) _ (by rw [hs1_rtt]; exact hrtt_b)
    set nxt := if c.send.una = c.send.iss then self1.send.iss else self1.send.una
    have hnxt : (if c.send.una = c.send.iss then ok self1.send.iss else ok self1.send.una) = ok nxt := by
      by_cases h : c.send.una = c.send.iss <;> simp only [h, ↓reduceIte, nxt]
    set c_uns : conn.Conn B E := { self1 with resend := .No, send := { self1.send with next := nxt }, rtt := t_rtt }
    obtain ⟨uns_v, huns⟩ := conn_unsent_ok bR bM eR eM c_uns
    set t1 := if ((self1.send.window = 0#u64) && (uns_v > 0#u64)) && (¬ (c.send.una = c.send.iss))
              then { self1.timers with persist := now } else self1.timers
    have ht1 : (if ((self1.send.window = 0#u64) && (uns_v > 0#u64)) && (¬ (c.send.una = c.send.iss))
                then ok { self1.timers with persist := now } else ok self1.timers) = ok t1 := by
      by_cases h : (((self1.send.window = 0#u64) && (uns_v > 0#u64)) && (¬ (c.send.una = c.send.iss))) = true <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, t1]
    set c_pre : conn.Conn B E := { self1 with resend := .No, timers := t1, send := { self1.send with next := nxt }, rtt := t_rtt }
    obtain ⟨rto_v, hrto, -⟩ := conn_rto_ms_spec bR bM eR eM c_pre
    rw [ht_rtt, bind_ok, hnxt, bind_ok]
    dsimp only [c_uns] at huns
    rw [huns, bind_ok, ht1, bind_ok]
    dsimp only [c_pre] at hrto
    rw [hrto, bind_ok, lift, bind_ok]
    refine ⟨_, rfl, by rw [hs1_send]; exact hwf_tx, by rw [hself1_eq]; exact hwf_rx,
      by rw [hs1_send], by rw [hself1_eq], by rw [hself1_eq], by rw [hself1_eq], by rw [hself1_eq],
      by rw [hs1_rtt_cfg]; exact hrtt_cfg, ht_rtt_b,
      by rw [hself1_eq], by rw [hself1_eq], by rw [hself1_eq], Or.inr ?_⟩
    refine ⟨by rw [hself1_eq], by rw [hs1_send], by rw [hs1_send], by rw [hs1_send],
      by rw [hs1_send], by rw [hs1_send], by rw [hs1_send], by rw [hs1_send], by rw [hself1_eq],
      by rw [hself1_eq]; exact ha_eq, by rw [hself1_eq], by rw [hself1_eq], by rw [hself1_eq], rfl,
      by rw [hself1_eq], by rw [hself1_eq], by rw [hself1_eq], by rw [hself1_eq],
      by rw [hself1_eq], by rw [hself1_eq], by rw [hself1_eq], hdef1.trans hdef_i,
      fun hp => by rw [hself1_eq]; exact hr1_pend hp,
      by rw [hself1_eq]; exact hcg_mss, by rw [hself1_eq]; exact hcg_rec,
      by rw [hself1_eq]; exact hcg_cw,
      fun hm hcw hss => by rw [hself1_eq]; exact hcg_pos hm hcw hss, ?_, ?_, ?_, ?_⟩
    · show t1.ack = c.timers.ack; dsimp only [t1]; split <;> rw [hself1_eq]
    · show t1.time_wait = c.timers.time_wait; dsimp only [t1]; split <;> rw [hself1_eq]
    · show t1.idle = c.timers.idle; dsimp only [t1]; split <;> rw [hself1_eq]
    · show nxt = c.send.una
      dsimp only [nxt]; split
      · rename_i h; rw [hs1_send, ← h]
      · rw [hs1_send]

private theorem conn_time_wait_due_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ tw_due, conn.Conn.time_wait_due bR bM eR eM c now = ok tw_due := by
  unfold conn.Conn.time_wait_due
  cases c.state <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  all_goals try exact ⟨false, rfl⟩
  rw [seq_reached_spec, bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem output_tick_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send.buffer)
    (hwf_rx : RingWf lwB c.recv.buffer)
    (hmss : c.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.rtt).Bounded) :
    ∃ c', output.Conn.tick bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send.buffer ∧
      RingWf lwB c'.recv.buffer ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (RttProofs.config c'.rtt_config).Valid ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.now.val = max now.val c.now.val ∧
      (c'.state = .Closed ∨
        (c'.state = c.state ∧
         c'.send.iss = c.send.iss ∧
         c'.send.una = c.send.una ∧
         c'.send.max = c.send.max ∧
         c'.send.window = c.send.window ∧
         c'.send.buffer = c.send.buffer ∧
         c'.send.fin = c.send.fin ∧
         c'.recv = c.recv ∧
         c'.agreed = c.agreed ∧
         c'.reset = c.reset ∧
         (c.owes = true → c'.owes = true) ∧
         (c.ack_owed = true → c'.ack_owed = true) ∧
         (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.congestion.mss = c.congestion.mss ∧
         c'.timers.time_wait = c.timers.time_wait)) := by
  unfold output.Conn.tick
  set now' := if now > c.now then now else c.now
  have hnow' : (if now > c.now then ok now else ok c.now) = ok now' := by
    by_cases h : now > c.now <;> simp only [h, ↓reduceIte, now']
  have hnow'v : now'.val = max now.val c.now.val := by
    dsimp only [now']
    by_cases h : now > c.now
    · have : c.now.val < now.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ c.now.val < now.val := h; simp only [h, ↓reduceIte]; omega
  obtain ⟨tw_due, htw_due⟩ := conn_time_wait_due_ok bR bM eR eM { c with now := now' } now
  rw [hnow', bind_ok, htw_due, bind_ok, seq_reached_spec, bind_ok]
  have hclose_tw : ∃ c',
      arrive.Conn.close_row bR bM eR eM
        { c with owes := true, now := now',
                 reports := { c.reports with close := .Normal, pending := true } } = ok c' ∧
      RingWf lwB c'.send.buffer ∧ RingWf lwB c'.recv.buffer ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧ c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.early.rows = c.recv.early.rows ∧ c'.sacked.rows = c.sacked.rows ∧
      (RttProofs.config c'.rtt_config).Valid ∧ (RttProofs.tcp c'.rtt).Bounded ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now.val = max now.val c.now.val ∧
      (c'.state = .Closed ∨
        (c'.state = c.state ∧ c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧
         c'.send.max = c.send.max ∧ c'.send.window = c.send.window ∧ c'.send.buffer = c.send.buffer ∧
         c'.send.fin = c.send.fin ∧ c'.recv = c.recv ∧ c'.agreed = c.agreed ∧ c'.reset = c.reset ∧
         (c.owes = true → c'.owes = true) ∧ (c.ack_owed = true → c'.ack_owed = true) ∧
         (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.congestion.mss = c.congestion.mss ∧ c'.timers.time_wait = c.timers.time_wait)) := by
    obtain ⟨c', hc', hc'eq, -⟩ := arrive_close_row_spec bR bM eR eM
      { c with owes := true, now := now',
               reports := { c.reports with close := .Normal, pending := true } }
    exact ⟨c', hc', by rw [hc'eq]; exact hwf_tx, by rw [hc'eq]; exact hwf_rx,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq]; exact hnow'v, Or.inl (by rw [hc'eq])⟩
  by_cases hw : ((c.timers.wake <= now) && (c.timers.wake < seq.FAR)) = true
  · simp only [hw, ↓reduceIte]
    cases tw_due
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨closed, c1, hidle, hcl_t, hcl_f⟩ :=
        alive_idle_due_spec lwB lwE { c with owes := true, now := now' } now hwf_tx hwf_rx
      simp only [hidle, bind_ok, uncurry_apply_pair]
      cases closed
      · simp only [Bool.false_eq_true, ↓reduceIte, seq_reached_spec, bind_ok]
        obtain ⟨hc1eq, -, -, hc1_tw, -, -⟩ := hcl_f rfl
        have hstep_ret : ∃ c2,
            (if ((c1.timers.retransmit <= now) && (c1.timers.retransmit < seq.FAR)) = true then
              if c1.send.max > c1.send.una then
                output.Conn.retransmit_timeout bR bM eR eM c1 now
              else
                conn.Conn.refresh_cold_mask bR bM eR eM
                  { c1 with
                    timers := { c1.timers with retransmit := seq.FAR }
                    ecn := { c1.ecn with timer_hold := false } }
            else ok c1) = ok c2 ∧
            RingWf lwB c2.send.buffer ∧ RingWf lwB c2.recv.buffer ∧
            c2.send.buffer.storage = c.send.buffer.storage ∧
            c2.recv.buffer.storage = c.recv.buffer.storage ∧
            c2.recv.early.rows = c.recv.early.rows ∧
            c2.sacked.rows = c.sacked.rows ∧
            (RttProofs.config c2.rtt_config).Valid ∧
            (RttProofs.tcp c2.rtt).Bounded ∧
            c2.generation = c.generation ∧ c2.ends = c.ends ∧ c2.now.val = max now.val c.now.val ∧
            (c2.state = .Closed ∨
              (c2.state = c.state ∧ c2.send.iss = c.send.iss ∧ c2.send.una = c.send.una ∧
               c2.send.max = c.send.max ∧ c2.send.window = c.send.window ∧
               c2.send.buffer = c.send.buffer ∧ c2.send.fin = c.send.fin ∧
               c2.recv = c.recv ∧ c2.agreed = c.agreed ∧ c2.reset = c.reset ∧
               c2.owes = true ∧ (c.ack_owed = true → c2.ack_owed = true) ∧
               (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               (c.reports.pending = true → c2.reports.pending = true) ∧
               c2.congestion.mss = c.congestion.mss ∧
               c2.timers.time_wait = c.timers.time_wait)) := by
          by_cases hr : ((c1.timers.retransmit <= now) && (c1.timers.retransmit < seq.FAR)) = true
          · simp only [hr, ↓reduceIte]
            by_cases hgt : c1.send.max > c1.send.una
            · simp only [hgt, ↓reduceIte]
              obtain ⟨c2, hc2, htx2, hrx2, htxst, hrxst, hest, hsst, -, hrtt_c2, hrtt_b2,
                hgen2, hends2, hnow2, hdisj⟩ :=
                output_retransmit_timeout_spec lwB lwE c1 now
                  (by rw [hc1eq]; exact hne_synr)
                  (by rw [hc1eq]; exact hwf_tx) (by rw [hc1eq]; exact hwf_rx)
                  (by rw [hc1eq]; exact hmss) (by rw [hc1eq]; exact hrtt_cfg) (by rw [hc1eq]; exact hrtt_b)
              refine ⟨c2, hc2, htx2, hrx2, by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
                by rw [hest, hc1eq], by rw [hsst, hc1eq], hrtt_c2, hrtt_b2,
                by rw [hgen2, hc1eq], by rw [hends2, hc1eq], by rw [hnow2, hc1eq]; exact hnow'v, ?_⟩
              rcases hdisj with ⟨hcl2, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, -, hbuf2, hfin2, hrecv2,
                hag2, howes2, hack2, hrst2, -, -, -, -, -, -, -, -, hdef2, hrep2, hm2, -, -, -, -, htw2, -, -⟩
              · exact Or.inl hcl2
              · exact Or.inr ⟨by rw [hst2, hc1eq], by rw [hiss2, hc1eq], by rw [huna2, hc1eq],
                  by rw [hmax2, hc1eq], by rw [hwin2, hc1eq], by rw [hbuf2, hc1eq], by rw [hfin2, hc1eq],
                  by rw [hrecv2, hc1eq], by rw [hag2, hc1eq], by rw [hrst2, hc1eq], by rw [howes2, hc1eq],
                  fun h => by rw [hack2, hc1eq]; exact h, by rw [hdef2, hc1eq],
                  fun h => hrep2 (by rw [hc1eq]; exact h), by rw [hm2, hc1eq], by rw [htw2, hc1_tw]⟩
            · simp only [hgt, ↓reduceIte]
              obtain ⟨c2, hc2, hc2eq, hdef2⟩ := refresh_cold_mask_spec bR bM eR eM
                { c1 with
                  timers := { c1.timers with retransmit := seq.FAR }
                  ecn := { c1.ecn with timer_hold := false } }
              exact ⟨c2, hc2, by rw [hc2eq, hc1eq]; exact hwf_tx, by rw [hc2eq, hc1eq]; exact hwf_rx,
                by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                by rw [hc2eq, hc1eq]; exact hrtt_cfg, by rw [hc2eq, hc1eq]; exact hrtt_b,
                by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hnow'v,
                Or.inr ⟨by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                  by rw [hc2eq, hc1eq], fun h => by rw [hc2eq, hc1eq]; exact h,
                  by rw [hdef2]; dsimp only; rw [hc1eq],
                  fun h => by rw [hc2eq, hc1eq]; exact h, by rw [hc2eq, hc1eq],
                  by rw [hc2eq]; exact hc1_tw⟩⟩
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]
            exact ⟨c1, rfl, by rw [hc1eq]; exact hwf_tx, by rw [hc1eq]; exact hwf_rx,
              by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
              by rw [hc1eq]; exact hrtt_cfg, by rw [hc1eq]; exact hrtt_b,
              by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]; exact hnow'v,
              Or.inr ⟨by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq], fun h => by rw [hc1eq]; exact h, by rw [hc1eq],
                fun h => by rw [hc1eq]; exact h, by rw [hc1eq], hc1_tw⟩⟩
        obtain ⟨c2, hc2, htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2,
          hgen2, hends2, hnow2, hdisj⟩ := hstep_ret
        rw [hc2, bind_ok]
        set ack_due := (c2.timers.ack <= now) && (c2.timers.ack < seq.FAR)
        set b5 := if ack_due = true then true else c2.ack_owed
        set i1 := if ack_due = true then seq.FAR else c2.timers.ack
        have hack_step : (if ack_due = true then ok (true, seq.FAR) else ok (c2.ack_owed, c2.timers.ack)) = ok (b5, i1) := by
          by_cases ha : ack_due = true <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, b5, i1]
        obtain ⟨uns2, huns2⟩ := conn_unsent_ok bR bM eR eM { c2 with ack_owed := b5, timers := { c2.timers with ack := i1 } }
        simp only [hack_step, bind_ok, uncurry_apply_pair]
        rw [huns2, bind_ok]
        have hfin_st : ∀ (s : conn.State) (b6 : Bool), s = c2.state →
            ∃ c', (do
              let i3 ←
                if ((c2.timers.persist <= now) && (c2.timers.persist < seq.FAR)) &&
                    (((uns2 = 0#u64) || (c2.send.next != c2.send.una)) || b6)
                then ok seq.FAR else ok c2.timers.persist
              let t ← conn.Timers.settle { c2.timers with persist := i3, ack := i1 }
              ok { c2 with state := s, ack_owed := b5, timers := t }) = ok c' ∧
            RingWf lwB c'.send.buffer ∧ RingWf lwB c'.recv.buffer ∧
            c'.send.buffer.storage = c.send.buffer.storage ∧ c'.recv.buffer.storage = c.recv.buffer.storage ∧
            c'.recv.early.rows = c.recv.early.rows ∧ c'.sacked.rows = c.sacked.rows ∧
            (RttProofs.config c'.rtt_config).Valid ∧ (RttProofs.tcp c'.rtt).Bounded ∧
            c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now.val = max now.val c.now.val ∧
            (c'.state = .Closed ∨
              (c'.state = c.state ∧ c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧
               c'.send.max = c.send.max ∧ c'.send.window = c.send.window ∧ c'.send.buffer = c.send.buffer ∧
               c'.send.fin = c.send.fin ∧ c'.recv = c.recv ∧ c'.agreed = c.agreed ∧ c'.reset = c.reset ∧
               (c.owes = true → c'.owes = true) ∧ (c.ack_owed = true → c'.ack_owed = true) ∧
               (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               (c.reports.pending = true → c'.reports.pending = true) ∧
               c'.congestion.mss = c.congestion.mss ∧ c'.timers.time_wait = c.timers.time_wait)) := by
          intro s b6 hs; subst hs
          set pers_due := ((c2.timers.persist <= now) && (c2.timers.persist < seq.FAR)) &&
            (((uns2 = 0#u64) || (c2.send.next != c2.send.una)) || b6)
          set i3 := if pers_due = true then seq.FAR else c2.timers.persist
          have hpers_step : (if pers_due = true then ok seq.FAR else ok c2.timers.persist) = ok i3 := by
            by_cases hp : pers_due = true <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, i3]
          obtain ⟨t', ht', ht'eq, -⟩ := timers_settle_spec { c2.timers with persist := i3, ack := i1 }
          rw [hpers_step, bind_ok, ht', bind_ok]
          refine ⟨{ c2 with ack_owed := b5, timers := t' }, rfl, htx2, hrx2, htxst, hrxst, hest, hsst,
            hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, ?_⟩
          rcases hdisj with hcl2 | ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2,
            hag2, hrst2, howes2, hack2, hdef2, hrep2, hm2, htw2⟩
          · exact Or.inl hcl2
          · refine Or.inr ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2, hag2, hrst2,
              fun _ => howes2, fun h => ?_, hdef2, hrep2, hm2, by rw [ht'eq]; exact htw2⟩
            dsimp only [b5]; split
            · rfl
            · exact hack2 h
        cases hst2 : c2.state <;> simp only [bind_ok, uncurry_apply_pair] <;> exact hfin_st _ _ hst2.symm
      · simp only [↓reduceIte]
        obtain ⟨hst1, -, -, -, -, -, htx1, hrx1, htxst1, hrxst1, he1, hs1, -, hrtt_c1, hrtt_b1, -, hgen1, hends1, hnow1⟩ := hcl_t rfl
        exact ⟨c1, rfl, htx1, hrx1, htxst1, hrxst1, he1, hs1,
          by rw [hrtt_c1]; exact hrtt_cfg, by rw [hrtt_b1]; exact hrtt_b,
          hgen1, hends1, by rw [hnow1]; exact hnow'v, Or.inl hst1⟩
    · simp only [↓reduceIte]; exact hclose_tw
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases tw_due
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ c with now := now' }, rfl, hwf_tx, hwf_rx, rfl, rfl, rfl, rfl,
        hrtt_cfg, hrtt_b, rfl, rfl, hnow'v,
        Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, fun h => h,
          rfl, fun h => h, rfl, rfl⟩⟩
    · simp only [↓reduceIte]; exact hclose_tw

/-! ## `Tcp.row_would_owe_reset` (for `IsOpenDataState`) -/

theorem row_would_owe_reset_open_data_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn)
    (seg : arrive.Seg)
    (hslot : SlotSome mem s at_ row)
    (hopen : TcpLayerTopAssembly.IsOpenDataState row.state) :
    Tcp.row_would_owe_reset mem s at_ seg = ok false := by
  unfold Tcp.row_would_owe_reset
  obtain ⟨_, _, _, hrow⟩ := hslot
  simp only [hrow, bind_ok, arrive_has_spec]
  by_cases hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · simp only [hrst, ↓reduceIte]
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte]
    cases hst : row.state <;> simp [TcpLayerTopAssembly.IsOpenDataState, hst] at hopen ⊢

#print axioms congestion_flight_spec
#print axioms congestion_loss_threshold_spec
#print axioms congestion_timeout_spec
#print axioms congestion_cubic_ssthresh_spec
#print axioms congestion_cubic_timeout_spec
#print axioms alive_keep_alive_due_spec
#print axioms alive_idle_due_spec
#print axioms output_retransmit_timeout_spec
#print axioms output_tick_spec
#print axioms row_would_owe_reset_open_data_spec

end TcpLayerTopDataTick
