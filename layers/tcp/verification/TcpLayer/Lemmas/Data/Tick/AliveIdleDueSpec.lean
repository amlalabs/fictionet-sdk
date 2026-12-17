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
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.TimeWaitDue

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
* `alive.Conn.idle_due` (what the tick proofs read of it)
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


/-! ## `congestion.{flight, loss_threshold, timeout, cubic_ssthresh, cubic_timeout}` -/

theorem congestion_flight_spec (una next : U64) :
    ∃ f : U64, congestion.flight una next = ok f ∧ f.val = next.val - una.val := by
  rw [TcpEffect.Congestion.flight_eq]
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

/-! ## What the tick proofs read of `alive.Conn.idle_due`

`idle_due` is read through `TcpEffect.idle_due_effect`. These are the facts the
tick proofs use of its two kinds of outcome: a closed row (from `close_row`) and a
row kept open (from `keep_alive_due` and `arm_idle`). -/

/-- Closing after flushing the queues preserves their backing storage, and the
octets received in order. -/
structure FlushAndCloseFrame {B E : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lwB : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) : Prop where
  state_closed : c'.incarnation.state = .Closed
  ack_owed : c'.incarnation.ack_owed = false
  changed : c'.changed = true
  timers_none : c'.incarnation.timers = conn.Timers.NONE
  fin_none : c'.incarnation.send.fin = .None
  deferred_clear : (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  send_wf : RingWf lwB c'.send_buffer
  recv_wf : RingWf lwB c'.recv_buffer
  send_storage : c'.send_buffer.storage = c.send_buffer.storage
  recv_kept : c'.recv_buffer = c.recv_buffer
  early_rows : c'.early.rows = c.early.rows
  sacked_rows : c'.sacked.rows = c.sacked.rows
  sacked_len : c'.sacked.len = 0#usize
  rtt_config : c'.incarnation.rtt_config = c.incarnation.rtt_config
  rtt : c'.incarnation.rtt = c.incarnation.rtt
  generation : c'.generation = c.generation
  ends : c'.incarnation.ends = c.incarnation.ends
  now : c'.now = c.now

/-- A row closed by the idle timeout also has a pending report. -/
structure IdleDueClosed {B E : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lwB : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) : Prop extends FlushAndCloseFrame lwB c c' where
  pending : c'.reports.pending = true

/-- Clear each queue but the octets received in order and close the row,
preserving its storage and existing reports. -/
theorem flush_and_close_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (c : conn.Conn B E)
    (sendWf : RingWf lwB c.send_buffer) (recvWf : RingWf lwB c.recv_buffer) :
    ∃ c', alive.Conn.flush_and_close bR bM eR eM c = ok c' ∧
      FlushAndCloseFrame lwB c c' ∧ c'.reports = c.reports := by
  obtain ⟨send, sendRun, sendStorage, -, -, sendWf', -⟩ := ring_clear_spec lwB c.send_buffer sendWf
  obtain ⟨c', closeRun, closeEq, -, deferred⟩ := arrive_close_row_spec bR bM eR eM
    (TcpEffect.discardedRow c send
      { c.early with len := 0#usize, dropped := 0#u64 }
      { c.sacked with len := 0#usize, dropped := 0#u64 })
  refine ⟨c', (TcpEffect.flush_and_close_effect bR bM eR eM c c').2
    ⟨_, _, _, sendRun, rfl, rfl, closeRun⟩, ?_, by rw [closeEq]; rfl⟩
  exact
    { state_closed := by rw [closeEq]
      ack_owed := by rw [closeEq]
      changed := by rw [closeEq]
      timers_none := by rw [closeEq]
      fin_none := by rw [closeEq]
      deferred_clear := deferred
      send_wf := by rw [closeEq]; exact sendWf'
      recv_wf := by rw [closeEq]; exact recvWf
      send_storage := by rw [closeEq]; exact sendStorage
      recv_kept := by rw [closeEq]; rfl
      early_rows := by rw [closeEq]; rfl
      sacked_rows := by rw [closeEq]; rfl
      sacked_len := by rw [closeEq]; rfl
      rtt_config := by rw [closeEq]; rfl
      rtt := by rw [closeEq]; rfl
      generation := by rw [closeEq]; rfl
      ends := by rw [closeEq]; rfl
      now := by rw [closeEq]; rfl }

/-- A row `idle_due` kept open, as the tick proofs read it: only the keep-alive
bookkeeping, `outstanding_since`, the idle deadlines and the wake time move. -/
structure IdleDueKept {B E : Type} (c c' : conn.Conn B E) : Prop where
  row_eq : c' = { c with
    incarnation.keep_alive_owed := c'.incarnation.keep_alive_owed
    incarnation.keep_alive_from := c'.incarnation.keep_alive_from
    incarnation.ack_owed := c'.incarnation.ack_owed
    incarnation.outstanding_since := c'.incarnation.outstanding_since
    incarnation.timers := c'.incarnation.timers
    incarnation.keep_alive_at := c'.incarnation.keep_alive_at
    incarnation.user_timeout_at := c'.incarnation.user_timeout_at }
  delayed_ack : TcpEffect.DelayedAck c c'
  retransmit : c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit
  time_wait : c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait
  persist : c'.incarnation.timers.persist = c.incarnation.timers.persist
  wake : c'.incarnation.timers.wake.val =
      min c'.incarnation.timers.retransmit.val
        (min c'.incarnation.timers.ack.val
          (min c'.incarnation.timers.time_wait.val
            (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
    c'.incarnation.timers = c.incarnation.timers

/-- `idle_due` always answers, with a closed row or one kept open. -/
theorem alive_idle_due_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hwf_tx : RingWf lwB c.send_buffer) (hwf_rx : RingWf lwB c.recv_buffer) :
    ∃ closed c', alive.Conn.idle_due bR bM eR eM c now = ok (closed, c') ∧
      (closed = true → IdleDueClosed lwB c c') ∧ (closed = false → IdleDueKept c c') := by
  obtain ⟨gap, gapCall, -⟩ := ok_of_spec (sub0_spec now c.incarnation.outstanding_since)
  have armed : ∀ c1 : conn.Conn B E,
      c1 = { c with
        incarnation.keep_alive_owed := c1.incarnation.keep_alive_owed
        incarnation.keep_alive_from := c1.incarnation.keep_alive_from
        incarnation.ack_owed := c1.incarnation.ack_owed
        incarnation.timers := c1.incarnation.timers
        incarnation.outstanding_since := c1.incarnation.outstanding_since } →
      TcpEffect.DelayedAck c c1 →
      c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit →
      c1.incarnation.timers.time_wait = c.incarnation.timers.time_wait →
      c1.incarnation.timers.persist = c.incarnation.timers.persist →
      ∃ c2, alive.Conn.arm_idle bR bM eR eM c1 = ok c2 ∧ IdleDueKept c c2 := by
    intro c1 hc1 hda hret1 htw1 hpers1
    obtain ⟨t, ka, ut, harm, hret, hack, htw, hpers, -, hwake, -, -⟩ :=
      alive_arm_idle_spec bR bM eR eM c1
    refine ⟨_, harm,
      { row_eq := by rw [hc1]
        delayed_ack := hda.trans_same rfl hack
        retransmit := by rw [hret, hret1]
        time_wait := by rw [htw, htw1]
        persist := by rw [hpers, hpers1]
        wake := Or.inl ?_ }⟩
    show t.wake.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val)))
    rw [hret, hack, htw, hpers]; exact hwake
  have rearmed : ∀ r0 : conn.Conn B E,
      r0 = { c with incarnation.outstanding_since := r0.incarnation.outstanding_since } →
      ∃ closed c2, TcpEffect.IdleDueRearm bR bM eR eM r0 now (closed, c2) ∧
        (closed = true → IdleDueClosed lwB c c2) ∧ (closed = false → IdleDueKept c c2) := by
    intro r0 hr0
    cases hk : ((r0.incarnation.keep_alive_at <= now) && (r0.incarnation.keep_alive_at < seq.FAR))
    · obtain ⟨c2, harm, kept⟩ := armed r0 (by rw [hr0]) (.kept (by rw [hr0]) (by rw [hr0]))
        (by rw [hr0]) (by rw [hr0]) (by rw [hr0])
      exact ⟨false, c2, .noKeepAlive (by rw [TcpLayerTier1.reached_eq_le_lt, hk]) harm,
        fun h => absurd h (by decide), fun _ => kept⟩
    · by_cases owed : TcpEffect.KeepAliveEligible r0.incarnation.state ∧
          r0.incarnation.send.max = r0.incarnation.send.una
      · by_cases habort : TcpEffect.KeepAliveAbortCond r0
        · obtain ⟨sequence, stamp, _, _, queue⟩ :=
            TcpLayerTopCloseSpec.queue_active_reset_spec bR bM eR eM r0
          let queued : conn.Conn B E := { r0 with
            reset := .Owed r0.ends sequence (r0.tos &&& 252#u8) r0.hop_limit
              (match r0.agreed.stamps with | .On => true | .Off => false)
              (match r0.agreed.stamps with | .On => stamp | .Off => 0#u32) 0#u32 }
          let reported := { queued with
            incarnation.ended := some .ConnectionTimedOut
            reports := { queued.reports with close := .Aborted, pending := true } }
          obtain ⟨closed, discard, frame, reports⟩ := flush_and_close_spec (eR := eR) (eM := eM)
            lwB reported (by change RingWf lwB r0.send_buffer; rw [hr0]; exact hwf_tx)
              (by change RingWf lwB r0.recv_buffer; rw [hr0]; exact hwf_rx)
          have delete : alive.Conn.delete_timed_out bR bM eR eM queued .Aborted = ok closed := discard
          have run := TcpEffect.keep_alive_due_of_run bR bM eR eM
            (now := now) (.abort owed.1 owed.2 habort queue delete)
          refine ⟨true, closed, .keepAliveClosed (by rw [TcpLayerTier1.reached_eq_le_lt, hk]) run,
            fun _ => ?_, fun impossible => by cases impossible⟩
          unfold reported queued at frame
          rw [hr0] at frame
          exact { toFlushAndCloseFrame := { frame with }, pending := by rw [reports] }
        · by_cases hack : r0.incarnation.timers.ack = seq.FAR
          · obtain ⟨c2, harm, kept⟩ := armed { r0 with incarnation.keep_alive_owed := conn.KeepAlive.Owed }
              (by rw [hr0]) (.kept (by rw [hr0]) (by rw [hr0]))
              (by rw [hr0]) (by rw [hr0]) (by rw [hr0])
            exact ⟨false, c2, .keepAlive (by rw [TcpLayerTier1.reached_eq_le_lt, hk])
              (TcpEffect.keep_alive_due_owed_eq bR bM eR eM r0 now owed.1 owed.2 habort hack) harm,
              fun h => absurd h (by decide), fun _ => kept⟩
          · have hsettle := TcpEffect.settle_eq { r0.incarnation.timers with ack := seq.FAR }
            have hst0 : r0.incarnation.state = c.incarnation.state := by rw [hr0]
            have hsend0 : r0.incarnation.send = c.incarnation.send := by rw [hr0]
            have hack0 : r0.incarnation.timers.ack = c.incarnation.timers.ack := by rw [hr0]
            obtain ⟨c2, harm, kept⟩ := armed
              (TcpEffect.owedAckRow r0 (TcpEffect.wakeOf { r0.incarnation.timers with ack := seq.FAR }))
              (by unfold TcpEffect.owedAckRow; rw [hr0])
              (.owedNow (hst0 ▸ owed.1) (hsend0 ▸ owed.2) (hack0 ▸ hack) rfl rfl)
              (by unfold TcpEffect.owedAckRow; rw [hr0])
              (by unfold TcpEffect.owedAckRow; rw [hr0])
              (by unfold TcpEffect.owedAckRow; rw [hr0])
            exact ⟨false, c2, .keepAlive (by rw [TcpLayerTier1.reached_eq_le_lt, hk])
              (TcpEffect.keep_alive_due_owed_ack_eq bR bM eR eM r0 now owed.1 owed.2 habort hack hsettle) harm,
              fun h => absurd h (by decide), fun _ => kept⟩
      · obtain ⟨c2, harm, kept⟩ := armed { r0 with incarnation.keep_alive_from := now }
          (by rw [hr0]) (.kept (by rw [hr0]) (by rw [hr0]))
          (by rw [hr0]) (by rw [hr0]) (by rw [hr0])
        exact ⟨false, c2, .keepAlive (by rw [TcpLayerTier1.reached_eq_le_lt, hk])
          (TcpEffect.keep_alive_due_restart_eq bR bM eR eM r0 now owed) harm,
          fun h => absurd h (by decide), fun _ => kept⟩
  by_cases timedOut :
      ((c.incarnation.user_timeout_at <= now) && (c.incarnation.user_timeout_at < seq.FAR)) = true ∨
        TcpEffect.UserTimeoutAtFar c now gap
  · by_cases answered : TcpEffect.ProbeAnswered c
    · have utTrue :
          ((c.incarnation.user_timeout_at <= now) && (c.incarnation.user_timeout_at < seq.FAR)) = true :=
        timedOut.resolve_right (fun far => far.not_answered answered)
      obtain ⟨closed, c2, rearm, hcl, hkp⟩ := rearmed { c with incarnation.outstanding_since := now } rfl
      exact ⟨closed, c2, (TcpEffect.idle_due_effect bR bM eR eM c now _).mpr
          (.answered gapCall (by rw [TcpLayerTier1.reached_eq_le_lt, utTrue]) (TcpLayerTier1.seq_reached_eq _ _) answered rearm),
        hcl, hkp⟩
    · let reported := { c with
        incarnation.ended := some .ConnectionTimedOut
        reports := { c.reports with close := TcpEffect.closeReport c, pending := true } }
      obtain ⟨c1, discard, frame, reports⟩ := flush_and_close_spec (eR := eR) (eM := eM)
        lwB reported hwf_tx hwf_rx
      obtain ⟨_, _, _, htx, hearly, hsacked, hclose⟩ :=
        (TcpEffect.flush_and_close_effect bR bM eR eM reported c1).mp discard
      exact ⟨true, c1, (TcpEffect.idle_due_effect bR bM eR eM c now _).mpr
          (.close gapCall (TcpLayerTier1.seq_reached_eq _ _) (TcpLayerTier1.seq_reached_eq _ _) timedOut answered
            htx hearly hsacked hclose),
        fun _ => { toFlushAndCloseFrame := { frame with }
                   pending := by rw [reports] },
        fun h => absurd h (by decide)⟩
  · have utFalse : seq.reached c.incarnation.user_timeout_at now = ok false := by
      rw [TcpLayerTier1.reached_eq_le_lt, Bool.eq_false_iff.mpr (fun h => timedOut (.inl h))]
    have notFar : ¬ TcpEffect.UserTimeoutAtFar c now gap := fun far => timedOut (.inr far)
    cases hi : ((c.incarnation.timers.idle <= now) && (c.incarnation.timers.idle < seq.FAR))
    · exact ⟨false, c, TcpEffect.idle_due_quiet_eq bR bM eR eM c now gap gapCall utFalse
          (by rw [TcpLayerTier1.reached_eq_le_lt, hi]) notFar,
        fun h => absurd h (by decide),
        fun _ => { row_eq := rfl, delayed_ack := .kept rfl rfl, retransmit := rfl, time_wait := rfl, persist := rfl,
                   wake := Or.inr rfl }⟩
    · obtain ⟨closed, c2, rearm, hcl, hkp⟩ := rearmed c rfl
      exact ⟨closed, c2, (TcpEffect.idle_due_effect bR bM eR eM c now _).mpr
          (.rearm gapCall utFalse (by rw [TcpLayerTier1.reached_eq_le_lt, hi]) notFar rearm),
        hcl, hkp⟩

/-! ## `output.Conn.retransmit_timeout` and `output.Conn.tick` -/

theorem conn_unsent_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM c = ok u := by
  rewrite [conn.Conn.unsent_eq]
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
  rewrite [conn.Conn.clear_limited_transmit_eq]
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
  rewrite [conn.Conn.time_wait_due_eq]
  cases c.incarnation.state <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  all_goals try exact ⟨false, rfl⟩
  rw [TcpLayerTier1.seq_reached_eq, bind_ok]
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
  obtain ⟨_, _, _, hrow⟩ := hslot
  apply TcpLayerRowWouldOweReset.synchronized_eq mem hrow <;> intro hs <;>
    simp [TcpLayerTopAssembly.IsOpenDataState, hs] at hopen

#print axioms congestion_flight_spec
#print axioms congestion_loss_threshold_spec
#print axioms congestion_timeout_spec
#print axioms congestion_cubic_ssthresh_spec
#print axioms congestion_cubic_timeout_spec
#print axioms alive_idle_due_spec
#print axioms row_would_owe_reset_open_data_spec

end TcpLayerTopDataTick
