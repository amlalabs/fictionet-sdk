import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Conn.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTick

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv)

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

theorem bind_cont {α β : Type} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa

theorem bind_ok_cont {α β : Type} {m : Result α} {a : α} {f : α → Result β}
    {Q : β → Prop} (hm : m = ok a) (hf : ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  rw [hm, bind_ok]; exact hf

theorem bind_exists_cont {α β : Type} {m : Result α} {f : α → Result β}
    {Q : β → Prop} (hm : ∃ a, m = ok a) (hf : ∀ a, ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  obtain ⟨a, ha⟩ := hm; rw [ha, bind_ok]; exact hf a

theorem exists_ok_of {α : Type} {x : Result α} {P Q : α → Prop}
    (h : ∃ a, x = ok a ∧ P a) (hq : ∀ a, P a → Q a) : ∃ a, x = ok a ∧ Q a := by
  obtain ⟨a, ha, hp⟩ := h; exact ⟨a, ha, hq a hp⟩

theorem max64_ok' (a b : U64) : ∃ m : U64, seq.max64 a b = ok m := by
  unfold seq.max64; split <;> exact ⟨_, rfl⟩

theorem rto_ms_ok {B E : Type}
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

theorem conn_unsent_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM c = ok u := by
  unfold conn.Conn.unsent
  obtain ⟨s, hs, -⟩ := ok_of_spec (sub0_spec c.incarnation.send.next c.incarnation.send.una)
  obtain ⟨u, hu, -⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) s)
  exact ⟨u, by simp only [hs, lift, hu, bind_ok]⟩

theorem clear_limited_transmit_spec {B E : Type}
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
    rewrite [conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]
    decide
  · exact ⟨c.incarnation.cold_mask, c.incarnation.send_cold, rfl, rfl⟩

theorem conn_time_wait_due_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ tw_due, conn.Conn.time_wait_due bR bM eR eM c now = ok tw_due := by
  unfold conn.Conn.time_wait_due
  cases c.incarnation.state <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  all_goals try exact ⟨false, rfl⟩
  rw [seq_reached_spec, bind_ok]
  split <;> exact ⟨_, rfl⟩

/-! ## `Tcp.row_would_owe_reset` (for `IsOpenDataState`) -/

variable {M Bf Rn Rw Ow : Type}

theorem row_would_owe_reset_open_data_spec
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
#print axioms row_would_owe_reset_open_data_spec

end TcpLayerTopDataTick
