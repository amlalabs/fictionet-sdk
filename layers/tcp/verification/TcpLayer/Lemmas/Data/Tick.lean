import TcpLayer.Lemmas.Data.Arrive.Ack
import TcpLayer.Lemmas.Handshake.Conn.Specs
import TcpLayer.Top.Assembly
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.BackoffIdle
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

theorem seq_reached_spec (at_ now : U64) :
    seq.reached at_ now = ok ((at_ <= now) && (at_ < seq.FAR)) := rfl

/-! ## `congestion.{flight, loss_threshold, timeout, cubic_ssthresh, cubic_timeout}` -/

theorem congestion_flight_spec (una next : U64) :
    ∃ f : U64, congestion.flight una next = ok f ∧ f.val = next.val - una.val := by
  unfold congestion.flight
  exact ok_of_spec (sub0_spec next una)

theorem congestion_loss_threshold_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.loss_threshold flight mss = ok t ∧
      t.val = max (flight.val / 2) (2 * mss.val) :=
  TcpLayerTopTimersTickRto.congestion_loss_threshold_spec flight mss hmss

theorem congestion_timeout_spec (c : congestion.Congestion) (flight next : U64)
    (resent : Bool) (hmss : c.mss.val ≤ 65535) :
    ∃ c' : congestion.Congestion, congestion.timeout c flight next resent = ok c' ∧
      c'.mss = c.mss ∧
      c'.cwnd = c.mss ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = .Timeout ∧
      c'.recover.val = next.val - 1 ∧
      c'.repair = c.repair ∧
      (0 < c.mss.val → 0 < c.ssthresh.val → 0 < c'.ssthresh.val) := by
  obtain ⟨c1, run, cwnd, mss, dup, recovery, recover, threshold, _, repair⟩ :=
    TcpLayerTopTimersTickRto.congestion_timeout_spec c flight next resent hmss
  refine ⟨c1, run, mss, cwnd, dup, recovery, recover, repair, ?_⟩
  intro mssPos thresholdPos
  cases resent <;> simp only [Bool.false_eq_true, ↓reduceIte] at threshold <;> omega

theorem congestion_cubic_ssthresh_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.cubic_ssthresh flight mss = ok t ∧
      t.val = max (flight.val * 7 / 10) (2 * mss.val) :=
  TcpLayerTopTimersTickRto.congestion_cubic_ssthresh_spec flight mss hmss

theorem congestion_cubic_timeout_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64) (resent : Bool) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_timeout c cb flight next resent = ok (c', cb') ∧
      c'.mss = c.mss ∧
      c'.cwnd = c.mss ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = .Timeout ∧
      c'.recover.val = next.val - 1 ∧
      c'.repair = c.repair ∧
      (0 < c.mss.val → 0 < c.ssthresh.val → 0 < c'.ssthresh.val) := by
  obtain ⟨c1, cb1, run, cwnd, mss, dup, recovery, recover, threshold, _, repair⟩ :=
    TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec c cb flight next resent hmss
  refine ⟨c1, cb1, run, mss, cwnd, dup, recovery, recover, repair, ?_⟩
  intro mssPos thresholdPos
  cases resent <;> simp only [Bool.false_eq_true, ↓reduceIte] at threshold <;> omega

/-! ## Continuation helpers -/

private theorem bind_cont {α β : Type} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa

private theorem bind_ok_cont {α β : Type} {m : Result α} {a : α} {f : α → Result β}
    {Q : β → Prop} (hm : m = ok a) (hf : ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  rw [hm, bind_ok]; exact hf

private theorem bind_exists_cont {α β : Type} {m : Result α} {f : α → Result β}
    {Q : β → Prop} (hm : ∃ a, m = ok a) (hf : ∀ a, ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  obtain ⟨a, ha⟩ := hm; rw [ha, bind_ok]; exact hf a

private theorem exists_ok_of {α : Type} {x : Result α} {P Q : α → Prop}
    (h : ∃ a, x = ok a ∧ P a) (hq : ∀ a, P a → Q a) : ∃ a, x = ok a ∧ Q a := by
  obtain ⟨a, ha, hp⟩ := h; exact ⟨a, ha, hq a hp⟩

private theorem max64_ok' (a b : U64) : ∃ m : U64, seq.max64 a b = ok m := by
  unfold seq.max64; split <;> exact ⟨_, rfl⟩

private theorem rto_ms_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) : ∃ r : U64, conn.Conn.rto_ms bR bM eR eM c = ok r := by
  obtain ⟨r, h, -⟩ := conn_rto_ms_spec bR bM eR eM c
  exact ⟨r, h⟩

/-! ## `alive.Conn.keep_alive_due` and `alive.Conn.idle_due` -/

theorem alive_keep_alive_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ c', alive.Conn.keep_alive_due bR bM eR eM c now = ok c' ∧
      c' = { c with
        incarnation.keep_alive_owed := c'.incarnation.keep_alive_owed
        incarnation.keep_alive_from := c'.incarnation.keep_alive_from } := by
  refine ⟨_, TcpLayerTopTimersTickRow.keep_alive_due_spec bR bM eR eM c now, ?_⟩
  split <;> (split <;> rfl)

theorem alive_idle_due_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hwf_tx : RingWf lwB c.send_buffer) (hwf_rx : RingWf lwB c.recv_buffer) :
    ∃ closed c', alive.Conn.idle_due bR bM eR eM c now = ok (closed, c') ∧
      (closed = true →
        c'.incarnation.state = .Closed ∧
        c'.incarnation.ack_owed = false ∧
        c'.changed = true ∧
        c'.incarnation.timers = conn.Timers.NONE ∧
        c'.incarnation.send.fin = .None ∧
        (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        RingWf lwB c'.send_buffer ∧
        RingWf lwB c'.recv_buffer ∧
        c'.send_buffer.storage = c.send_buffer.storage ∧
        c'.recv_buffer.storage = c.recv_buffer.storage ∧
        c'.early.rows = c.early.rows ∧
        c'.sacked.rows = c.sacked.rows ∧
        c'.sacked.len = 0#usize ∧
        c'.incarnation.rtt_config = c.incarnation.rtt_config ∧
        c'.incarnation.rtt = c.incarnation.rtt ∧
        c'.reports.pending = true ∧
        c'.generation = c.generation ∧
        c'.incarnation.ends = c.incarnation.ends ∧
        c'.now = c.now) ∧
      (closed = false →
        c' = { c with
          incarnation.keep_alive_owed := c'.incarnation.keep_alive_owed
          incarnation.keep_alive_from := c'.incarnation.keep_alive_from
          incarnation.outstanding_since := c'.incarnation.outstanding_since
          incarnation.timers := c'.incarnation.timers
          incarnation.keep_alive_at := c'.incarnation.keep_alive_at
          incarnation.user_timeout_at := c'.incarnation.user_timeout_at } ∧
        c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
        c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
        c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
        c'.incarnation.timers.persist = c.incarnation.timers.persist ∧
        (c'.incarnation.timers.wake.val =
          min c'.incarnation.timers.retransmit.val
            (min c'.incarnation.timers.ack.val
              (min c'.incarnation.timers.time_wait.val
                (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
         c'.incarnation.timers = c.incarnation.timers)) := by
  unfold alive.Conn.idle_due
  have hbind_cont2 {α β γ : Type} {m : Result α} {f : α → Result (β × γ)}
      {P : α → Prop} {Q : β → γ → Prop}
      (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b c, f a = ok (b, c) ∧ Q b c) :
      ∃ b c, Std.bind m f = ok (b, c) ∧ Q b c := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
  have hka_arm : ∀ (c0 : conn.Conn B E),
      c0 = { c with incarnation.outstanding_since := c0.incarnation.outstanding_since } →
      ∃ c2, (do
        let b4 ← seq.reached c.incarnation.keep_alive_at now
        let self1 ←
          if b4 then alive.Conn.keep_alive_due bR bM eR eM c0 now else ok c0
        let self2 ← alive.Conn.arm_idle bR bM eR eM self1
        ok (false, self2)) = ok (false, c2) ∧
      c2 = { c with
        incarnation.keep_alive_owed := c2.incarnation.keep_alive_owed
        incarnation.keep_alive_from := c2.incarnation.keep_alive_from
        incarnation.outstanding_since := c2.incarnation.outstanding_since
        incarnation.timers := c2.incarnation.timers
        incarnation.keep_alive_at := c2.incarnation.keep_alive_at
        incarnation.user_timeout_at := c2.incarnation.user_timeout_at } ∧
      c2.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
      c2.incarnation.timers.ack = c.incarnation.timers.ack ∧
      c2.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c2.incarnation.timers.persist = c.incarnation.timers.persist ∧
      c2.incarnation.timers.wake.val =
        min c2.incarnation.timers.retransmit.val
          (min c2.incarnation.timers.ack.val
            (min c2.incarnation.timers.time_wait.val
              (min c2.incarnation.timers.persist.val c2.incarnation.timers.idle.val))) := by
    intro c0 hc0
    rw [seq_reached_spec, bind_ok]
    have hstep1 : ∃ c1,
        (if ((c.incarnation.keep_alive_at <= now) && (c.incarnation.keep_alive_at < seq.FAR)) = true
         then alive.Conn.keep_alive_due bR bM eR eM c0 now else ok c0) = ok c1 ∧
        c1 = { c with
          incarnation.keep_alive_owed := c1.incarnation.keep_alive_owed
          incarnation.keep_alive_from := c1.incarnation.keep_alive_from
          incarnation.outstanding_since := c1.incarnation.outstanding_since } := by
      split
      · obtain ⟨c1, hc1, hc1eq⟩ := alive_keep_alive_due_spec bR bM eR eM c0 now
        exact ⟨c1, hc1, by rw [hc1eq, hc0]⟩
      · exact ⟨c0, rfl, by rw [hc0]⟩
    obtain ⟨c1, hc1, hc1eq⟩ := hstep1
    obtain ⟨t, ka, ut, harm, hret, hack, htw, hpers, -, hwake, -, -⟩ :=
      alive_arm_idle_spec bR bM eR eM c1
    have hc1_tm : c1.incarnation.timers = c.incarnation.timers := by rw [hc1eq]
    rw [hc1, bind_ok, harm, bind_ok]
    refine ⟨{ c1 with
        incarnation.timers := t, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut },
      rfl, by rw [hc1eq], by rw [hret, hc1_tm], by rw [hack, hc1_tm], by rw [htw, hc1_tm],
      by rw [hpers, hc1_tm], ?_⟩
    show t.wake.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val)))
    rw [hret, hack, htw, hpers]; exact hwake
  have hclose_br :
      ∃ closed c',
        (do
          let cr ←
            if c.incarnation.send.max > c.incarnation.send.una then ok conn.CloseReport.UserTimeout
            else ok conn.CloseReport.Aborted
          let r ← ring.Ring.clear bR bM c.send_buffer
          let r1 ← ring.Ring.clear bR bM c.recv_buffer
          let r2 ← assemble.Runs.clear eR eM c.early
          let r3 ← assemble.Runs.clear eR eM c.sacked
          let self1 ← arrive.Conn.close_row bR bM eR eM
            { c with
              incarnation := { c.incarnation with state := c.incarnation.state }
              reports := { c.reports with close := cr, pending := true }
              sacked := r3
              send_buffer := r
              recv_buffer := r1
              early := r2 }
          ok (true, self1)) = ok (closed, c') ∧
        (closed = true →
          c'.incarnation.state = .Closed ∧ c'.incarnation.ack_owed = false ∧ c'.changed = true ∧
          c'.incarnation.timers = conn.Timers.NONE ∧ c'.incarnation.send.fin = .None ∧
          (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
          RingWf lwB c'.send_buffer ∧ RingWf lwB c'.recv_buffer ∧
          c'.send_buffer.storage = c.send_buffer.storage ∧
          c'.recv_buffer.storage = c.recv_buffer.storage ∧
          c'.early.rows = c.early.rows ∧ c'.sacked.rows = c.sacked.rows ∧
          c'.sacked.len = 0#usize ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config ∧
          c'.incarnation.rtt = c.incarnation.rtt ∧
          c'.reports.pending = true ∧ c'.generation = c.generation ∧
          c'.incarnation.ends = c.incarnation.ends ∧ c'.now = c.now) ∧
        (closed = false →
          c' = { c with
            incarnation.keep_alive_owed := c'.incarnation.keep_alive_owed,
            incarnation.keep_alive_from := c'.incarnation.keep_alive_from,
            incarnation.outstanding_since := c'.incarnation.outstanding_since,
            incarnation.timers := c'.incarnation.timers,
            incarnation.keep_alive_at := c'.incarnation.keep_alive_at,
            incarnation.user_timeout_at := c'.incarnation.user_timeout_at } ∧
          c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
          c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
          c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
          c'.incarnation.timers.persist = c.incarnation.timers.persist ∧
          (c'.incarnation.timers.wake.val =
            min c'.incarnation.timers.retransmit.val
              (min c'.incarnation.timers.ack.val
                (min c'.incarnation.timers.time_wait.val
                  (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
           c'.incarnation.timers = c.incarnation.timers)) := by
    obtain ⟨cr, hcr⟩ : ∃ cr, (if c.incarnation.send.max > c.incarnation.send.una
        then ok conn.CloseReport.UserTimeout else ok conn.CloseReport.Aborted) = ok cr := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨rtx, hrtx, hrtx_st, -, -, hrtx_wf, -⟩ := ring_clear_spec lwB c.send_buffer hwf_tx
    obtain ⟨rrx, hrrx, hrrx_st, -, -, hrrx_wf, -⟩ := ring_clear_spec lwB c.recv_buffer hwf_rx
    have hcl_early : assemble.Runs.clear eR eM c.early = ok { c.early with len := 0#usize, dropped := 0#u64 } := rfl
    have hcl_sack : assemble.Runs.clear eR eM c.sacked = ok { c.sacked with len := 0#usize, dropped := 0#u64 } := rfl
    obtain ⟨c1, hc1, hc1eq, -, hdef1⟩ := arrive_close_row_spec bR bM eR eM
      { c with
        incarnation := { c.incarnation with state := c.incarnation.state }
        reports := { c.reports with close := cr, pending := true }
        sacked := { c.sacked with len := 0#usize, dropped := 0#u64 }
        send_buffer := rtx
        recv_buffer := rrx
        early := { c.early with len := 0#usize, dropped := 0#u64 } }
    refine ⟨true, c1, ?_, fun _ =>
      ⟨by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], hdef1,
       by rw [hc1eq]; exact hrtx_wf, by rw [hc1eq]; exact hrrx_wf,
       by rw [hc1eq]; exact hrtx_st, by rw [hc1eq]; exact hrrx_st,
       by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
       by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]⟩,
      fun h => absurd h (by decide)⟩
    rw [hcr, bind_ok, hrtx, bind_ok, hrrx, bind_ok, hcl_early, bind_ok, hcl_sack, bind_ok, hc1, bind_ok]
  refine hbind_cont2 (P := fun _ : Bool => True) ?_ ?_
  · cases c.incarnation.probe_answered <;> exact ⟨_, rfl, trivial⟩
  intro b _
  refine hbind_cont2 (P := fun x : conn.State × Bool => x.1 = c.incarnation.state) ?_ ?_
  · cases c.incarnation.state <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨s_st, b1⟩ hs_st; dsimp only at hs_st; subst hs_st; simp only [uncurry_apply_pair]
  obtain ⟨i_el, hi_el, -⟩ := ok_of_spec (sub0_spec now c.incarnation.outstanding_since)
  rw [hi_el, bind_ok, seq_reached_spec, bind_ok, seq_reached_spec, bind_ok]
  split
  · split
    · split
      · obtain ⟨c2, hc2, hc2eq, hret, hack, htw, hper, hw⟩ :=
          hka_arm { c with
            incarnation := { c.incarnation with
              state := c.incarnation.state, outstanding_since := now } } rfl
        exact ⟨false, c2, hc2, fun h => absurd h (by decide),
          fun _ => ⟨hc2eq, hret, hack, htw, hper, Or.inl hw⟩⟩
      · exact hclose_br
    · obtain ⟨c2, hc2, hc2eq, hret, hack, htw, hper, hw⟩ :=
        hka_arm { c with incarnation := { c.incarnation with state := c.incarnation.state } } rfl
      exact ⟨false, c2, hc2, fun h => absurd h (by decide),
        fun _ => ⟨hc2eq, hret, hack, htw, hper, Or.inl hw⟩⟩
  · split
    · split
      · obtain ⟨c2, hc2, hc2eq, hret, hack, htw, hper, hw⟩ :=
          hka_arm { c with
            incarnation := { c.incarnation with
              state := c.incarnation.state, outstanding_since := now } } rfl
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
  obtain ⟨s, hs, -⟩ := ok_of_spec (sub0_spec c.incarnation.send.next c.incarnation.send.una)
  obtain ⟨u, hu, -⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) s)
  exact ⟨u, by simp only [hs, lift, hu, bind_ok]⟩

private theorem clear_limited_transmit_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ m sc, conn.Conn.clear_limited_transmit bR bM eR eM c =
        ok { c with incarnation.cold_mask := m, incarnation.send_cold := sc } ∧
      (m.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold conn.Conn.clear_limited_transmit
  simp only [lift, bind_ok]
  split
  · refine ⟨_, _, rfl, ?_⟩
    rw [UScalar.val_and, Nat.and_assoc]
    congr 1
    unfold conn.COLD_LIMITED conn.COLD_DEFERRED
    decide
  · exact ⟨c.incarnation.cold_mask, c.incarnation.send_cold, rfl, rfl⟩

/-- Every branch of `retransmit_timeout` apart from SYN-RECEIVED. When nothing
is outstanding (`send.max = send.una`) the timer only backs off: the send
cursor, the resend mark and the SACK table stay as they were. Otherwise the
SACK table is emptied. -/
theorem output_retransmit_timeout_guarded_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ c', output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (c.incarnation.send.max ≠ c.incarnation.send.una → c'.sacked.len = 0#usize) ∧
      (c'.sacked.len = 0#usize ∨ c'.sacked = c.sacked) ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.now = c.now ∧
      ((c'.incarnation.state = .Closed ∧ c'.reports.pending = true ∧ c'.sacked.len = 0#usize) ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.incarnation.send.max_window = c.incarnation.send.max_window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧
         c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧
         c'.owes = c.owes ∧
         c'.incarnation.ack_owed = c.incarnation.ack_owed ∧
         c'.reset = c.reset ∧
         (c.incarnation.send.max ≠ c.incarnation.send.una →
           (c'.incarnation.resend = .No ∨
           (c'.incarnation.resend = .First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
             c.incarnation.send.window = 0#u64))) ∧
         c'.incarnation.idle = c.incarnation.idle ∧
         (c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
           c.incarnation.send.max = c.incarnation.send.una) ∧
         (c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.keep_alive_at.val = keepAliveDeadline c')) ∧
         (c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             ((c.incarnation.probe_answered = .Yes →
                c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
               c'.incarnation.user_timeout_at.val = userTimeoutDeadline c'))) ∧
         c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
         c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧
         c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         ((c'.incarnation.congestion.recover = c.incarnation.congestion.recover ∨
           (c.incarnation.send.max ≠ c.incarnation.send.una ∧
             c'.incarnation.congestion.recover.val = c.incarnation.send.max.val - 1)) ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧
             c'.incarnation.congestion.recover = c.incarnation.send.una)) ∧
         (c'.incarnation.congestion.cwnd = c.incarnation.congestion.mss ∨
           c'.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd) ∧
         (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
           0 < c.incarnation.congestion.ssthresh.val →
           0 < c'.incarnation.congestion.cwnd.val ∧ 0 < c'.incarnation.congestion.ssthresh.val) ∧
         c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
         (c'.incarnation.timers.idle = c.incarnation.timers.idle ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.timers.idle.val =
               min c'.incarnation.keep_alive_at.val c'.incarnation.user_timeout_at.val)) ∧
         (c.incarnation.send.max ≠ c.incarnation.send.una →
           c'.incarnation.send.next = c.incarnation.send.una) ∧
         (c.incarnation.send.max = c.incarnation.send.una →
           c'.incarnation.send.next = c.incarnation.send.next))) := by
  unfold output.Conn.retransmit_timeout
  obtain ⟨m0, sc0, hcl, hm0⟩ := clear_limited_transmit_spec bR bM eR eM c
  rw [hcl, bind_ok]
  dsimp only
  refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
  intro since _
  obtain ⟨el, hel, -⟩ := ok_of_spec (sub0_spec now since)
  refine bind_ok_cont hel ?_
  refine bind_cont (P := fun p : conn.Settings × U64 => p.1 = c.settings)
    (by split <;> exact ⟨_, rfl, rfl⟩) ?_
  rintro ⟨s, r2⟩ hs
  dsimp only at hs
  subst hs
  refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
  intro pa _
  refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
  intro cnt _
  refine bind_cont
    (P := fun x : U8 × Bool × Bool × conn.Settings × conn.Reports =>
      (x.1.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      x.2.2.2.1 = c.settings ∧
      (c.reports.pending = true → x.2.2.2.2.pending = true)) ?_ ?_
  · split
    · split
      · simp only [bind_ok]
        refine ⟨_, rfl, ?_⟩
        exact ⟨hm0, rfl, fun h => h⟩
      · cases c.settings.reports <;>
          simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · refine ⟨_, rfl, ?_⟩
          exact ⟨(or_cold_rx_deferred m0).trans hm0, rfl, fun h => h⟩
        · refine ⟨_, rfl, ?_⟩
          exact ⟨(or_cold_rx_deferred m0).trans hm0, rfl, fun _ => rfl⟩
    · refine ⟨_, rfl, ?_⟩
      exact ⟨hm0, rfl, fun h => h⟩
  rintro ⟨i1, b1, b2, s1, r⟩ ⟨hdef_i, hs1, hr1_pend⟩
  dsimp only at hdef_i hs1 hr1_pend
  subst hs1
  split
  · -- The second retry limit: the connection closes.
    refine bind_cont (P := fun p : conn.State × Bool => p.1 = c.incarnation.state ∧ p.2 = false) ?_ ?_
    · cases hst : c.incarnation.state <;> first | exact absurd hst hne_synr | exact ⟨_, rfl, rfl, rfl⟩
    rintro ⟨s2, b3⟩ ⟨hs2, hb3⟩
    dsimp only at hs2 hb3
    subst hs2 hb3
    refine bind_cont (P := fun _ => True)
      (by unfold conn.ReopenState.has_saved; split <;> exact ⟨_, rfl, trivial⟩) ?_
    intro b4 _
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine bind_cont (P := fun b5 => b5 = false) ?_ ?_
    · cases hst : c.incarnation.state <;> first | exact absurd hst hne_synr | exact ⟨_, rfl, rfl⟩
    rintro b5 rfl
    refine bind_cont (P := fun p : conn.Opened × Bool => p.1 = c.incarnation.opened) ?_ ?_
    · cases c.incarnation.opened <;> exact ⟨_, rfl, rfl⟩
    rintro ⟨o, b6⟩ ho
    dsimp only at ho
    subst ho
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨rtx, hrtx, hrtx_st, -, -, hrtx_wf, -⟩ := ring_clear_spec lwB c.send_buffer hwf_tx
    obtain ⟨rrx, hrrx, hrrx_st, -, -, hrrx_wf, -⟩ := ring_clear_spec lwB c.recv_buffer hwf_rx
    refine bind_ok_cont hrtx ?_
    refine bind_ok_cont hrrx ?_
    refine bind_ok_cont (rfl : assemble.Runs.clear eR eM c.early = ok { c.early with len := 0#usize, dropped := 0#u64 }) ?_
    refine bind_ok_cont (rfl : assemble.Runs.clear eR eM c.sacked = ok { c.sacked with len := 0#usize, dropped := 0#u64 }) ?_
    refine exists_ok_of (arrive_close_row_spec bR bM eR eM _) ?_
    rintro c' ⟨hc'eq, -, -⟩
    exact ⟨by rw [hc'eq]; exact hrtx_wf, by rw [hc'eq]; exact hrrx_wf,
      by rw [hc'eq]; exact hrtx_st, by rw [hc'eq]; exact hrrx_st,
      by rw [hc'eq], by rw [hc'eq], fun _ => by rw [hc'eq], Or.inl (by rw [hc'eq]),
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      Or.inl ⟨by rw [hc'eq], by rw [hc'eq], by rw [hc'eq]⟩⟩
  · split
    · -- Back off the RTO and rearm enabled idle deadlines.
      rename_i hmu
      unfold output.Conn.backoff_waiting_first
      refine bind_ok_cont (TcpLayerTier1.waiting_first_ecn_read _ _) ?_
      obtain ⟨t_rtt, ht_rtt, ht_rtt_eq⟩ := ok_of_spec
        (RttProofs.tcp_expire_spec c.incarnation.rtt_config c.incarnation.rtt
          (decide (c.incarnation.send.una = c.incarnation.send.iss)) hrtt_cfg hrtt_b)
      have ht_rtt_b : (RttProofs.tcp t_rtt).Bounded := by
        rw [ht_rtt_eq]
        exact RttSpec.FiniteTcp.expire_bounded
          ⟨RttProofs.config c.incarnation.rtt_config, hrtt_cfg⟩ (RttProofs.tcp c.incarnation.rtt) _ hrtt_b
      refine bind_ok_cont ht_rtt ?_
      refine bind_exists_cont (rto_ms_ok bR bM eR eM _) ?_
      intro rto
      refine bind_ok_cont rfl ?_
      let backed : conn.Conn B E :=
        { c with
          incarnation.cold_mask := i1
          incarnation.send_cold := sc0
          incarnation.retrans := { c.incarnation.retrans with
            retransmissions := cnt, r1_advised := b1, negative_advice_owed := b2 }
          reports := r
          incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil c.send (decide (c.send.una = c.send.iss))
          incarnation.timers.retransmit := core.num.U64.saturating_add now rto
          incarnation.rtt := t_rtt
          incarnation.congestion.recover := c.incarnation.send.una
          incarnation.keep_alive_owed := conn.KeepAlive.No }
      have rearm : ∃ (ko : conn.KeepAlive) (ka ut idle wake : U64),
          (do
            let active ← alive.Conn.idle_on bR bM eR eM backed
            if active then do
              let s1 ← alive.Conn.arm_idle bR bM eR eM backed
              let b1 ← seq.reached s1.incarnation.keep_alive_at now
              if b1 then do
                let s2 ← alive.Conn.keep_alive_due bR bM eR eM s1 now
                alive.Conn.arm_idle bR bM eR eM s2
              else ok s1
            else ok backed) =
            ok { backed with
              incarnation.keep_alive_owed := ko
              incarnation.keep_alive_at := ka
              incarnation.user_timeout_at := ut
              incarnation.timers.idle := idle
              incarnation.timers.wake := wake } ∧
          ((ka = c.incarnation.keep_alive_at ∧ ut = c.incarnation.user_timeout_at ∧
              idle = c.incarnation.timers.idle) ∨
            (c.incarnation.idle = .On ∧
              ka.val = keepAliveDeadline { backed with incarnation.keep_alive_owed := ko } ∧
              ((c.incarnation.probe_answered = .Yes →
                  c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
                ut.val = userTimeoutDeadline backed) ∧ idle.val = min ka.val ut.val)) := by
        rw [alive_idle_on_spec, bind_ok]
        cases mode : c.incarnation.idle with
        | Off =>
          refine ⟨conn.KeepAlive.No, c.incarnation.keep_alive_at, c.incarnation.user_timeout_at,
            c.incarnation.timers.idle, c.incarnation.timers.wake, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
          rfl
        | On =>
          obtain ⟨after, tail⟩ :=
            TcpLayerTopTimersBackoffIdle.backoff_idle_tail_ok bR bM eR eM backed now
          obtain ⟨ko, -, arm⟩ :=
            TcpLayerTopTimersBackoffIdle.backoff_idle_tail bR bM eR eM backed after now rfl tail
          obtain ⟨ka, ut, idle, wake, arm', deadline, _, _, keepAlive, userTimeout⟩ :=
            TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
              { backed with incarnation.keep_alive_owed := ko }
          refine ⟨ko, ka, ut, idle, wake, ?_, Or.inr ⟨rfl, keepAlive, userTimeout, deadline⟩⟩
          exact (ite_eq_left rfl).trans (tail.trans (arm.symm.trans arm'))
      obtain ⟨ko, ka, ut, idle, wake, arm, deadlines⟩ := rearm
      let after : conn.Conn B E :=
        { backed with
          incarnation.keep_alive_owed := ko
          incarnation.keep_alive_at := ka
          incarnation.user_timeout_at := ut
          incarnation.timers.idle := idle
          incarnation.timers.wake := wake }
      have kaFrame : ka = c.incarnation.keep_alive_at ∨
          (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
            ka.val = keepAliveDeadline after) := by
        rcases deadlines with ⟨keepAlive, _, _⟩ | ⟨enabled, keepAlive, _, _⟩
        · exact Or.inl keepAlive
        · exact Or.inr ⟨hmu, enabled, keepAlive⟩
      have utFrame : ut = c.incarnation.user_timeout_at ∨
          (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
            ((c.incarnation.probe_answered = .Yes →
                c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
              ut.val = userTimeoutDeadline after)) := by
        rcases deadlines with ⟨_, userTimeout, _⟩ | ⟨enabled, _, userTimeout, _⟩
        · exact Or.inl userTimeout
        · exact Or.inr ⟨hmu, enabled, userTimeout⟩
      have idleFrame : idle = c.incarnation.timers.idle ∨
          (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
            idle.val = min ka.val ut.val) := by
        rcases deadlines with ⟨_, _, old⟩ | ⟨enabled, _, _, rearmed⟩
        · exact Or.inl old
        · exact Or.inr ⟨hmu, enabled, rearmed⟩
      refine ⟨after, arm, hwf_tx, hwf_rx, rfl, rfl, rfl, rfl, fun h => absurd hmu h,
        Or.inr rfl, hrtt_cfg, ht_rtt_b, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd hmu h, rfl, Or.inr hmu,
        kaFrame, utFrame, rfl, rfl, rfl, hdef_i, hr1_pend, rfl, Or.inr ⟨hmu, rfl⟩,
        Or.inr rfl, fun _ hcw hss => ⟨hcw, hss⟩, rfl, rfl, idleFrame,
        fun h => absurd hmu h, fun _ => rfl⟩⟩
    · -- Data outstanding: back off congestion, rewind the send cursor, rearm.
      rename_i hmu
      refine bind_ok_cont (rfl : assemble.Runs.clear eR eM c.sacked = ok { c.sacked with len := 0#usize, dropped := 0#u64 }) ?_
      refine bind_cont (P := fun p : congestion.Recovery × Bool => p.1 = c.incarnation.congestion.recovery) ?_ ?_
      · cases c.incarnation.congestion.recovery <;> exact ⟨_, rfl, rfl⟩
      rintro ⟨rec, b3⟩ hrec
      dsimp only at hrec
      subst hrec
      refine bind_cont (P := fun _ => True) ?_ ?_
      · split
        · simp only [lift, bind_ok]
          exact bind_exists_cont (max64_ok' _ _) (fun _ => ⟨_, rfl, trivial⟩)
        · exact ⟨_, rfl, trivial⟩
      rintro ⟨pls, ple⟩ -
      dsimp only
      refine bind_cont (P := fun _ => True) ⟨_, TcpLayerTier1.flight_beyond_probe_ok _, trivial⟩ ?_
      intro beyond _
      refine bind_cont
        (P := fun x : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings =>
          x.1 = c.incarnation.agreed ∧
          x.2.1.mss = c.incarnation.congestion.mss ∧
          (x.2.1.recover = c.incarnation.congestion.recover ∨
            (c.incarnation.send.max ≠ c.incarnation.send.una ∧
              x.2.1.recover.val = c.incarnation.send.max.val - 1)) ∧
          (x.2.1.cwnd = c.incarnation.congestion.mss ∨ x.2.1.cwnd = c.incarnation.congestion.cwnd) ∧
          (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
            0 < c.incarnation.congestion.ssthresh.val →
            0 < x.2.1.cwnd.val ∧ 0 < x.2.1.ssthresh.val) ∧
          x.2.2.2.2 = c.settings) ?_ ?_
      · split
        · obtain ⟨recover, hrecover, hrecover_val⟩ :=
            ok_of_spec (sub0_spec c.incarnation.send.max 1#u64)
          refine bind_ok_cont hrecover ?_
          exact ⟨_, rfl, rfl, rfl, Or.inr ⟨hmu, hrecover_val⟩, Or.inr rfl, fun _ hcw hss => ⟨hcw, hss⟩, rfl⟩
        · refine bind_cont (P := fun p : conn.Ecn × Bool => p.1 = c.incarnation.agreed.ecn) ?_ ?_
          · cases c.incarnation.agreed.ecn <;> exact ⟨_, rfl, rfl⟩
          rintro ⟨e, b5⟩ he
          dsimp only at he
          subst he
          refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
          intro b6 _
          obtain ⟨fl, hfl, -⟩ := congestion_flight_spec c.incarnation.send.una c.incarnation.send.max
          refine bind_ok_cont hfl ?_
          split
          · obtain ⟨cg, hcg, hm, hcw, -, -, hrec, -, hss_pos⟩ :=
              congestion_timeout_spec
                { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
                fl c.incarnation.send.max (c.incarnation.send.una < sc0.timer_resent_end) hmss
            simp only [hcg, bind_ok, uncurry_apply_pair]
            split <;> (simp only [bind_ok]; exact ⟨_, rfl, rfl, hm, Or.inr ⟨hmu, hrec⟩, Or.inl hcw,
              fun hm_pos _ hss => ⟨by simpa [hcw] using hm_pos, hss_pos hm_pos hss⟩, rfl⟩)
          · obtain ⟨cg, cb1, hcg, hm, hcw, -, -, hrec, -, hss_pos⟩ :=
              congestion_cubic_timeout_spec
                { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
                c.incarnation.cc.cubic fl c.incarnation.send.max
                (c.incarnation.send.una < sc0.timer_resent_end) hmss
            simp only [hcg, bind_ok, uncurry_apply_pair]
            split <;> (simp only [bind_ok]; exact ⟨_, rfl, rfl, hm, Or.inr ⟨hmu, hrec⟩, Or.inl hcw,
              fun hm_pos _ hss => ⟨by simpa [hcw] using hm_pos, hss_pos hm_pos hss⟩, rfl⟩)
      rintro ⟨a, cg, b4, cc1, s2⟩ ⟨ha_eq, hcg_mss, hcg_rec, hcg_cw, hcg_pos, hs2⟩
      dsimp only at ha_eq hcg_mss hcg_rec hcg_cw hcg_pos hs2
      subst hs2
      refine bind_cont (refresh_cold_mask_spec bR bM eR eM _) ?_
      rintro self2 ⟨hs2eq, hdef2⟩
      obtain ⟨t_rtt, ht_rtt, ht_rtt_eq⟩ := ok_of_spec
        (RttProofs.tcp_expire_spec self2.incarnation.rtt_config self2.incarnation.rtt
          (decide (c.incarnation.send.una = c.incarnation.send.iss))
          (by rw [hs2eq]; exact hrtt_cfg) (by rw [hs2eq]; exact hrtt_b))
      have ht_rtt_b : (RttProofs.tcp t_rtt).Bounded := by
        rw [ht_rtt_eq]
        exact RttSpec.FiniteTcp.expire_bounded
          ⟨RttProofs.config self2.incarnation.rtt_config, by rw [hs2eq]; exact hrtt_cfg⟩
          (RttProofs.tcp self2.incarnation.rtt) _ (by rw [hs2eq]; exact hrtt_b)
      refine bind_ok_cont ht_rtt ?_
      refine bind_cont (P := fun n => n = c.incarnation.send.una) ?_ ?_
      · split
        · rename_i h; exact ⟨_, rfl, by rw [hs2eq]; exact h.symm⟩
        · exact ⟨_, rfl, by rw [hs2eq]⟩
      rintro nxt rfl
      refine bind_exists_cont (conn_unsent_ok bR bM eR eM _) ?_
      intro uns
      refine bind_cont (P := fun r : conn.Resend => r = .No ∨
          (r = .First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
            c.incarnation.send.window = 0#u64)) ?_ ?_
      · split
        · rename_i h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨_, rfl, Or.inr ⟨rfl, h.1.1, h.1.2⟩⟩
        · exact ⟨_, rfl, Or.inl rfl⟩
      rintro r4 hr4
      refine bind_exists_cont (rto_ms_ok bR bM eR eM _) ?_
      intro rto
      refine bind_ok_cont rfl ?_
      refine ⟨_, rfl, by rw [hs2eq]; exact hwf_tx, by rw [hs2eq]; exact hwf_rx,
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], fun _ => by rw [hs2eq],
        Or.inl (by rw [hs2eq]), by rw [hs2eq]; exact hrtt_cfg, ht_rtt_b,
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], Or.inr ?_⟩
      exact ⟨by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq],
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq],
        by rw [hs2eq]; exact ha_eq, by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], fun _ => hr4,
        by rw [hs2eq], Or.inl (by rw [hs2eq]), Or.inl (by rw [hs2eq]), Or.inl (by rw [hs2eq]),
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], hdef2.trans hdef_i, fun hp => by rw [hs2eq]; exact hr1_pend hp,
        by rw [hs2eq]; exact hcg_mss, by rw [hs2eq]; exact Or.inl hcg_rec, by rw [hs2eq]; exact hcg_cw,
        fun h1 h2 h3 => by rw [hs2eq]; exact hcg_pos h1 h2 h3, by rw [hs2eq], by rw [hs2eq],
        Or.inl (by rw [hs2eq]), fun _ => rfl,
        fun h => absurd h hmu⟩

theorem output_retransmit_timeout_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hflight : c.incarnation.send.max ≠ c.incarnation.send.una)
    (hwf_tx : RingWf lwB c.send_buffer)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ c', output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.now = c.now ∧
      ((c'.incarnation.state = .Closed ∧ c'.reports.pending = true) ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.incarnation.send.max_window = c.incarnation.send.max_window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧
         c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧
         c'.owes = c.owes ∧
         c'.incarnation.ack_owed = c.incarnation.ack_owed ∧
         c'.reset = c.reset ∧
         (c'.incarnation.resend = .No ∨
          (c'.incarnation.resend = .First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
            c.incarnation.send.window = 0#u64)) ∧
         c'.incarnation.idle = c.incarnation.idle ∧
         c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
         (c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.keep_alive_at.val = keepAliveDeadline c')) ∧
         (c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             ((c.incarnation.probe_answered = .Yes →
                c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
               c'.incarnation.user_timeout_at.val = userTimeoutDeadline c'))) ∧
         c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
         c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧
         c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         (c'.incarnation.congestion.recover = c.incarnation.congestion.recover ∨
           c'.incarnation.congestion.recover.val = c.incarnation.send.max.val - 1) ∧
         (c'.incarnation.congestion.cwnd = c.incarnation.congestion.mss ∨
           c'.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd) ∧
         (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
           0 < c.incarnation.congestion.ssthresh.val →
           0 < c'.incarnation.congestion.cwnd.val ∧ 0 < c'.incarnation.congestion.ssthresh.val) ∧
         c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
         (c'.incarnation.timers.idle = c.incarnation.timers.idle ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.timers.idle.val =
               min c'.incarnation.keep_alive_at.val c'.incarnation.user_timeout_at.val)) ∧
         c'.incarnation.send.next = c.incarnation.send.una)) := by
  obtain ⟨c', hc', htx, hrx, htxst, hrxst, hest, hsst, hsack, -, hcfg, hb, hgen, hends, hnow, hdisj⟩ :=
    output_retransmit_timeout_guarded_spec lwB lwE c now hne_synr hwf_tx hwf_rx hmss hrtt_cfg hrtt_b
  refine ⟨c', hc', htx, hrx, htxst, hrxst, hest, hsst, hsack hflight, hcfg, hb, hgen, hends, hnow, ?_⟩
  rcases hdisj with ⟨hcl, hpend, -⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩
  · exact Or.inl ⟨hcl, hpend⟩
  · exact Or.inr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16 hflight,
      h17, h18.resolve_right hflight, h19, h20, h21, h22, h23, h24, h25, h26, (h27.resolve_right (fun h => hflight h.1)).imp_right (fun h => h.2), h28, h29, h30, h31, h32, h33.1 hflight⟩

private theorem conn_time_wait_due_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ tw_due, conn.Conn.time_wait_due bR bM eR eM c now = ok tw_due := by
  unfold conn.Conn.time_wait_due
  cases c.incarnation.state <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  all_goals try exact ⟨false, rfl⟩
  rw [seq_reached_spec, bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem output_tick_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ c', output.Conn.tick bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.now.val = max now.val c.now.val ∧
      (c'.incarnation.state = .Closed ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧
         c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧
         c'.reset = c.reset ∧
         (c.owes = true → c'.owes = true) ∧
         (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait)) := by
  unfold output.Conn.tick
  obtain ⟨now', hnow', hnow'v⟩ : ∃ now' : U64,
      (if now > c.now then ok now else ok c.now) = ok now' ∧ now'.val = max now.val c.now.val := by
    by_cases h : now > c.now
    · have : c.now.val < now.val := h
      exact ⟨now, by simp only [h, ↓reduceIte], by omega⟩
    · have : ¬ c.now.val < now.val := h
      exact ⟨c.now, by simp only [h, ↓reduceIte], by omega⟩
  obtain ⟨tw_due, htw_due⟩ := conn_time_wait_due_ok bR bM eR eM { c with now := now' } now
  rw [hnow', bind_ok, htw_due, bind_ok, seq_reached_spec, bind_ok]
  have hclose_tw : ∃ c',
      arrive.Conn.close_row bR bM eR eM
        { c with owes := true, now := now',
                 reports := { c.reports with close := .Normal, pending := true } } = ok c' ∧
      RingWf lwB c'.send_buffer ∧ RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧ c'.sacked.rows = c.sacked.rows ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧ c'.incarnation.ends = c.incarnation.ends ∧
      c'.now.val = max now.val c.now.val ∧
      (c'.incarnation.state = .Closed ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧ c'.reset = c.reset ∧
         (c.owes = true → c'.owes = true) ∧
         (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait)) := by
    obtain ⟨c', hc', hc'eq, -⟩ := arrive_close_row_spec bR bM eR eM
      { c with owes := true, now := now',
               reports := { c.reports with close := .Normal, pending := true } }
    exact ⟨c', hc', by rw [hc'eq]; exact hwf_tx, by rw [hc'eq]; exact hwf_rx,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq]; exact hnow'v, Or.inl (by rw [hc'eq])⟩
  split
  · cases tw_due
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨closed, c1, hidle, hcl_t, hcl_f⟩ :=
        alive_idle_due_spec lwB lwE { c with owes := true, now := now' } now hwf_tx hwf_rx
      simp only [hidle, bind_ok, uncurry_apply_pair]
      cases closed
      · simp only [Bool.false_eq_true, ↓reduceIte, seq_reached_spec, bind_ok]
        obtain ⟨hc1eq, -, -, hc1_tw, -, -⟩ := hcl_f rfl
        refine bind_cont (P := fun c2 : conn.Conn B E =>
            RingWf lwB c2.send_buffer ∧ RingWf lwB c2.recv_buffer ∧
            c2.send_buffer.storage = c.send_buffer.storage ∧
            c2.recv_buffer.storage = c.recv_buffer.storage ∧
            c2.early.rows = c.early.rows ∧
            c2.sacked.rows = c.sacked.rows ∧
            (RttProofs.config c2.incarnation.rtt_config).Valid ∧
            (RttProofs.tcp c2.incarnation.rtt).Bounded ∧
            c2.generation = c.generation ∧ c2.incarnation.ends = c.incarnation.ends ∧
            c2.now.val = max now.val c.now.val ∧
            (c2.incarnation.state = .Closed ∨
              (c2.incarnation.state = c.incarnation.state ∧
               c2.incarnation.send.iss = c.incarnation.send.iss ∧
               c2.incarnation.send.una = c.incarnation.send.una ∧
               c2.incarnation.send.max = c.incarnation.send.max ∧
               c2.incarnation.send.window = c.incarnation.send.window ∧
               c2.send_buffer = c.send_buffer ∧ c2.incarnation.send.fin = c.incarnation.send.fin ∧
               c2.incarnation.recv = c.incarnation.recv ∧
               c2.recv_buffer = c.recv_buffer ∧ c2.early = c.early ∧
               c2.incarnation.agreed = c.incarnation.agreed ∧ c2.reset = c.reset ∧
               c2.owes = true ∧
               (c.incarnation.ack_owed = true → c2.incarnation.ack_owed = true) ∧
               (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
                 (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               (c.reports.pending = true → c2.reports.pending = true) ∧
               c2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
               c2.incarnation.timers.time_wait = c.incarnation.timers.time_wait))) ?_ ?_
        · split
          · split
            · -- The hold release restores a retained deadline, then runs a due retry.
              rw [TcpLayerTier1.eceDataEnd_read]
              refine bind_cont (P := fun _ : conn.FirstHandoff × Bool => True) ?_ ?_
              · cases c1.incarnation.retrans.first_handoff <;> exact ⟨_, rfl, trivial⟩
              rintro ⟨fh, pending⟩ -
              refine bind_exists_cont ?_ ?_
              · split
                · obtain ⟨r, hr⟩ := rto_ms_ok bR bM eR eM
                    ({ c1 with
                      incarnation.retrans.first_handoff := fh,
                      incarnation.ecn.timer_hold := false } : conn.Conn B E)
                  exact ⟨_, by rw [hr, bind_ok]⟩
                · exact ⟨_, rfl⟩
              intro deadline
              refine bind_exists_cont (by split <;> exact ⟨_, rfl⟩) ?_
              intro reduced
              refine bind_cont (refresh_cold_mask_spec bR bM eR eM _) ?_
              rintro c2 ⟨hc2eq, hdef2⟩
              split
              · refine exists_ok_of (output_retransmit_timeout_guarded_spec lwB lwE c2 now
                  (by rw [hc2eq, hc1eq]; exact hne_synr)
                  (by rw [hc2eq, hc1eq]; exact hwf_tx) (by rw [hc2eq, hc1eq]; exact hwf_rx)
                  (by rw [hc2eq, hc1eq]; exact hmss) (by rw [hc2eq, hc1eq]; exact hrtt_cfg)
                  (by rw [hc2eq, hc1eq]; exact hrtt_b)) ?_
                rintro c3 ⟨htx3, hrx3, htxst, hrxst, hest, hsst, -, -, hrtt_c3, hrtt_b3,
                  hgen3, hends3, hnow3, hdisj⟩
                refine ⟨htx3, hrx3, by rw [htxst, hc2eq, hc1eq], by rw [hrxst, hc2eq, hc1eq],
                  by rw [hest, hc2eq, hc1eq], by rw [hsst, hc2eq, hc1eq], hrtt_c3, hrtt_b3,
                  by rw [hgen3, hc2eq, hc1eq], by rw [hends3, hc2eq, hc1eq],
                  by rw [hnow3, hc2eq, hc1eq]; exact hnow'v, ?_⟩
                rcases hdisj with ⟨hcl3, -, -⟩ | ⟨hst3, hiss3, huna3, hmax3, hwin3, -, hbuf3, hfin3,
                  hrecv3, hrb3, hear3, hag3, howes3, hack3, hrst3, -, -, -, -, -, -, -, -, hdef3, hrep3,
                  hm3, -, -, -, -, htw3, -, -⟩
                · exact Or.inl hcl3
                · exact Or.inr ⟨by rw [hst3, hc2eq, hc1eq], by rw [hiss3, hc2eq, hc1eq],
                    by rw [huna3, hc2eq, hc1eq], by rw [hmax3, hc2eq, hc1eq],
                    by rw [hwin3, hc2eq, hc1eq], by rw [hbuf3, hc2eq, hc1eq],
                    by rw [hfin3, hc2eq, hc1eq], by rw [hrecv3, hc2eq, hc1eq],
                    by rw [hrb3, hc2eq, hc1eq], by rw [hear3, hc2eq, hc1eq],
                    by rw [hag3, hc2eq, hc1eq], by rw [hrst3, hc2eq, hc1eq],
                    by rw [howes3, hc2eq, hc1eq],
                    fun h => by rw [hack3, hc2eq, hc1eq]; exact h,
                    by rw [hdef3]; exact hdef2.trans (by rw [hc1eq]),
                    fun h => hrep3 (by rw [hc2eq, hc1eq]; exact h), by rw [hm3, hc2eq, hc1eq],
                    by rw [htw3, hc2eq]; exact hc1_tw⟩
              · exact ⟨c2, rfl, by rw [hc2eq, hc1eq]; exact hwf_tx, by rw [hc2eq, hc1eq]; exact hwf_rx,
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                  by rw [hc2eq, hc1eq]; exact hrtt_cfg, by rw [hc2eq, hc1eq]; exact hrtt_b,
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hnow'v,
                  Or.inr ⟨by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], fun h => by rw [hc2eq, hc1eq]; exact h,
                    hdef2.trans (by rw [hc1eq]),
                    fun h => by rw [hc2eq, hc1eq]; exact h, by rw [hc2eq, hc1eq],
                    by rw [hc2eq]; exact hc1_tw⟩⟩
            · refine exists_ok_of (output_retransmit_timeout_guarded_spec lwB lwE c1 now
                (by rw [hc1eq]; exact hne_synr)
                (by rw [hc1eq]; exact hwf_tx) (by rw [hc1eq]; exact hwf_rx)
                (by rw [hc1eq]; exact hmss) (by rw [hc1eq]; exact hrtt_cfg)
                (by rw [hc1eq]; exact hrtt_b)) ?_
              rintro c2 ⟨htx2, hrx2, htxst, hrxst, hest, hsst, -, -, hrtt_c2, hrtt_b2,
                hgen2, hends2, hnow2, hdisj⟩
              refine ⟨htx2, hrx2, by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
                by rw [hest, hc1eq], by rw [hsst, hc1eq], hrtt_c2, hrtt_b2,
                by rw [hgen2, hc1eq], by rw [hends2, hc1eq], by rw [hnow2, hc1eq]; exact hnow'v, ?_⟩
              rcases hdisj with ⟨hcl2, -, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, -, hbuf2, hfin2,
                hrecv2, hrb2, hear2, hag2, howes2, hack2, hrst2, -, -, -, -, -, -, -, -, hdef2, hrep2,
                hm2, -, -, -, -, htw2, -, -⟩
              · exact Or.inl hcl2
              · exact Or.inr ⟨by rw [hst2, hc1eq], by rw [hiss2, hc1eq], by rw [huna2, hc1eq],
                  by rw [hmax2, hc1eq], by rw [hwin2, hc1eq], by rw [hbuf2, hc1eq], by rw [hfin2, hc1eq],
                  by rw [hrecv2, hc1eq], by rw [hrb2, hc1eq], by rw [hear2, hc1eq],
                  by rw [hag2, hc1eq], by rw [hrst2, hc1eq], by rw [howes2, hc1eq],
                  fun h => by rw [hack2, hc1eq]; exact h, by rw [hdef2, hc1eq],
                  fun h => hrep2 (by rw [hc1eq]; exact h), by rw [hm2, hc1eq], by rw [htw2, hc1_tw]⟩
          · exact ⟨c1, rfl, by rw [hc1eq]; exact hwf_tx, by rw [hc1eq]; exact hwf_rx,
              by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
              by rw [hc1eq]; exact hrtt_cfg, by rw [hc1eq]; exact hrtt_b,
              by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]; exact hnow'v,
              Or.inr ⟨by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], fun h => by rw [hc1eq]; exact h,
                by rw [hc1eq], fun h => by rw [hc1eq]; exact h, by rw [hc1eq], hc1_tw⟩⟩
        rintro c2 ⟨htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, hdisj⟩
        refine bind_cont (P := fun p : Bool × U64 => c2.incarnation.ack_owed = true → p.1 = true) ?_ ?_
        · split
          · exact ⟨_, rfl, fun _ => rfl⟩
          · exact ⟨_, rfl, fun h => h⟩
        rintro ⟨b5, i1⟩ hb5
        dsimp only at hb5 ⊢
        refine bind_exists_cont (conn_unsent_ok bR bM eR eM _) ?_
        intro uns2
        refine bind_cont (P := fun p : conn.State × Bool => p.1 = c2.incarnation.state) ?_ ?_
        · cases c2.incarnation.state <;> exact ⟨_, rfl, rfl⟩
        rintro ⟨s, b6⟩ hs
        dsimp only at hs
        subst hs
        refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
        intro i3 _
        obtain ⟨t', ht', ht'eq, -⟩ := timers_settle_spec { c2.incarnation.timers with persist := i3, ack := i1 }
        refine bind_ok_cont ht' ?_
        refine ⟨_, rfl, htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, ?_⟩
        rcases hdisj with hcl2 | ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2, hrb2, hear2,
          hag2, hrst2, howes2, hack2, hdef2, hrep2, hm2, htw2⟩
        · exact Or.inl hcl2
        · exact Or.inr ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2, hrb2, hear2, hag2, hrst2,
            fun _ => howes2, fun h => hb5 (hack2 h), hdef2, hrep2, hm2, by rw [ht'eq]; exact htw2⟩
      · simp only [↓reduceIte]
        obtain ⟨hst1, -, -, -, -, -, htx1, hrx1, htxst1, hrxst1, he1, hs1, -, hrtt_c1, hrtt_b1, -,
          hgen1, hends1, hnow1⟩ := hcl_t rfl
        exact ⟨c1, rfl, htx1, hrx1, htxst1, hrxst1, he1, hs1,
          by rw [hrtt_c1]; exact hrtt_cfg, by rw [hrtt_b1]; exact hrtt_b,
          hgen1, hends1, by rw [hnow1]; exact hnow'v, Or.inl hst1⟩
    · simp only [↓reduceIte]; exact hclose_tw
  · cases tw_due
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ c with now := now' }, rfl, hwf_tx, hwf_rx, rfl, rfl, rfl, rfl,
        hrtt_cfg, hrtt_b, rfl, rfl, hnow'v,
        Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, fun h => h,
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
#print axioms output_retransmit_timeout_guarded_spec
#print axioms output_retransmit_timeout_spec
#print axioms output_tick_spec
#print axioms row_would_owe_reset_open_data_spec

end TcpLayerTopDataTick
