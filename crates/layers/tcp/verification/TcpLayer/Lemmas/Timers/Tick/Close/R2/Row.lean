import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.TimersNone

/-! # Phase 4 (`TcpLayerTopTimersTickCloseR2Row`): row facts for the R2 abort of a row tick

Facts about the rows `Conn::tick` passes through on the way to the R2 abort in
`retransmit_timeout` (`crates/layers/tcp/src/output.rs`):

* `idle_kept_shape`: when `idle_due` (`crates/layers/tcp/src/alive.rs`) does not close the row,
  it changes only the keep-alive bookkeeping and the idle and wake deadlines;
* `coldMaskSound_r2_cleared`: the R1 write (`r1_advised := true`, with `COLD_RX` marked the
  first time) and `close_row` keep the cold mask sound;
* `reached_elapsed_mono`: an elapsed-time threshold that is reached stays reached for
  any smaller threshold (R1 is reached when R2 is);
* `tick_tail_closed`: the tail of `Conn::tick` (delayed ACK, persist, wake) leaves a row
  whose timers are all stopped as it is.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopTimersTickCalmIdle (IdleRearmDeadlines IdleRearmed)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseR2Row

/-- `idle_due` without a close changes only `keep_alive_owed`, `keep_alive_from`, the delayed
ACK fields, the idle and wake deadlines and the keep-alive and user-timeout deadlines. -/
theorem idle_kept_shape {Bf Rn : Type} {row rowI : conn.Conn Bf Rn} {now : U64}
    (h : (¬ (row.timers.idle.val ≤ now.val ∧ row.timers.idle.val < seq.FAR.val) ∧ rowI = row) ∨
      IdleRearmed row rowI now) :
    ∃ (k : conn.KeepAlive) (f : U64) (ackOwed : Bool) (ackAt : U64)
      (deadlines : IdleRearmDeadlines),
      TcpEffect.DelayedAck row rowI ∧
      rowI = { row with
        incarnation.keep_alive_owed := k, incarnation.keep_alive_from := f,
        incarnation.ack_owed := ackOwed,
        incarnation.timers :=
          { row.timers with ack := ackAt, idle := deadlines.idle_at, wake := deadlines.wake_at },
        incarnation.keep_alive_at := deadlines.keep_alive_at,
        incarnation.user_timeout_at := deadlines.user_timeout_at } := by
  rcases h with ⟨_, hI⟩ | ⟨_, deadlines, hI, rearmed⟩
  · exact ⟨row.keep_alive_owed, row.keep_alive_from, row.ack_owed, row.timers.ack,
      { keep_alive_at := row.keep_alive_at, user_timeout_at := row.user_timeout_at,
        idle_at := row.timers.idle, wake_at := row.timers.wake },
      .kept (by rw [hI]) (by rw [hI]), hI⟩
  · rcases rearmed.row_change with h1 | ⟨_, _, run⟩
    · rw [h1] at hI
      exact ⟨row.keep_alive_owed, row.keep_alive_from, row.ack_owed, row.timers.ack,
        deadlines, .kept (by rw [hI]) (by rw [hI]), hI⟩
    · have hda : TcpEffect.DelayedAck row rowI := run.delayed_ack.trans_same (by rw [hI]) (by rw [hI])
      match run with
      | .owed .. =>
        exact ⟨conn.KeepAlive.Owed, row.keep_alive_from, row.ack_owed, row.timers.ack,
          deadlines, hda, hI⟩
      | .owedAck .. =>
        exact ⟨conn.KeepAlive.Owed, row.keep_alive_from, true, seq.FAR,
          deadlines, hda, hI⟩
      | .restart .. =>
        exact ⟨row.keep_alive_owed, now, row.ack_owed, row.timers.ack,
          deadlines, hda, hI⟩

private theorem or_rx_tx (x : Nat) : ((x ||| 2) &&& 1) = (x &&& 1) := by
  rw [Nat.and_or_distrib_right]
  have h21 : (2 &&& 1 : Nat) = 0 := by decide
  rw [h21, Nat.or_zero]

private theorem or_rx_rx (x : Nat) : ((x ||| 2) &&& 2) ≠ 0 := by
  intro h0
  have hb := congrArg (fun n => n.testBit 1) h0
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hb
  have h2 : (2 : Nat).testBit 1 = true := by decide
  rw [h2] at hb
  simp at hb

/-- The R1 receive bit and the transmit bit survive clearing the masks
used by the R2 abort and its return to LISTEN. -/
theorem coldMaskSound_r2_cleared {Bf Rn : Type} {row rowC : conn.Conn Bf Rn}
    (h : ColdMaskSound row) (mask : U8)
    (maskTx : mask.val &&& conn.COLD_TX.val = conn.COLD_TX.val)
    (maskRx : mask.val &&& conn.COLD_RX.val = conn.COLD_RX.val)
    (hmask : rowC.cold_mask =
      (if row.retrans.r1_advised then row.cold_mask else row.cold_mask ||| conn.COLD_RX) &&& mask)
    (htx : coldTx rowC = true → coldTx row = true)
    (hrx : row.retrans.r1_advised = true → coldRx rowC = true → coldRx row = true) :
    ColdMaskSound rowC := by
  have htx1 : conn.COLD_TX.val = 1 := conn.COLD_TX_val
  have hrx2 : conn.COLD_RX.val = 2 := conn.COLD_RX_val
  have hor : ∀ m : U8, (m ||| conn.COLD_RX).val = m.val ||| conn.COLD_RX.val := fun _ => rfl
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hmask, UScalar.val_and, Nat.and_assoc, maskTx]
    have hrow := h.1 (htx hc)
    cases hadv : row.retrans.r1_advised
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hor, hrx2, htx1, or_rx_tx]
      rwa [htx1] at hrow
    · simp only [↓reduceIte]
      exact hrow
  · rw [hmask, UScalar.val_and, Nat.and_assoc, maskRx]
    cases hadv : row.retrans.r1_advised
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hor, hrx2]
      exact or_rx_rx _
    · simp only [↓reduceIte]
      exact h.2 (hrx hadv hc)

/-- Clearing Limited Transmit preserves the cold-mask bits used by ordinary
receive and transmit processing. -/
theorem coldMaskSound_clearLimitedTransmit {B E : Type} (row : conn.Conn B E)
    (sound : ColdMaskSound row) :
    ColdMaskSound (TcpLayerTopTimersTickRto.clearLimitedTransmit row) := by
  unfold ColdMaskSound TcpLayerTopTimersTickRto.clearLimitedTransmit
  dsimp only
  split
  · refine ⟨fun tx => ?_, fun rx => ?_⟩
    · have kept : (~~~conn.COLD_LIMITED).val &&& conn.COLD_TX.val = conn.COLD_TX.val := by
        rewrite [conn.COLD_LIMITED_eq, conn.COLD_TX_eq]
        decide
      rw [UScalar.val_and, Nat.and_assoc, kept]
      exact sound.1 tx
    · have kept : (~~~conn.COLD_LIMITED).val &&& conn.COLD_RX.val = conn.COLD_RX.val := by
        rewrite [conn.COLD_LIMITED_eq, conn.COLD_RX_eq]
        decide
      rw [UScalar.val_and, Nat.and_assoc, kept]
      exact sound.2 rx
  · exact sound

/-- An elapsed-time threshold that is reached stays reached for any smaller one. -/
theorem reached_elapsed_mono {M : Type} (a : Agreed) (tr : List (Entry M)) (y : UInt32)
    (now m m' : Nat) (hle : m' ≤ m)
    (h : reached a tr y now (.elapsed m) = true) :
    reached a tr y now (.elapsed m') = true := by
  have hany : ∀ o : Option Nat, o.any (fun f => decide (f + m ≤ now)) = true →
      o.any (fun f => decide (f + m' ≤ now)) = true := by
    intro o ho
    cases o with
    | none => cases ho
    | some f => simp only [Option.any_some, decide_eq_true_eq] at ho ⊢; omega
  exact hany (rtoStallSince a tr y) h

/-- The tail of `Conn::tick` after a closing `retransmit_timeout` (every timer
stopped): nothing is due, so the row is unchanged. -/
theorem tick_tail_closed {Bf Rn : Type} {row2 : conn.Conn Bf Rn} {now : U64}
    (htim : row2.timers = conn.Timers.NONE)
    {ack_owed' : Bool} {ack_t' persist_t' wake_t' : U64}
    {iack : Decidable (row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val)}
    (hack : @ite Prop (row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val) iack
      (ack_owed' = true ∧ ack_t' = seq.FAR)
      (ack_owed' = row2.ack_owed ∧ ack_t' = row2.timers.ack))
    {P : Prop} {ipers : Decidable ((row2.timers.persist.val ≤ now.val ∧
        row2.timers.persist.val < seq.FAR.val) ∧ P)}
    (hpers : @ite Prop ((row2.timers.persist.val ≤ now.val ∧
        row2.timers.persist.val < seq.FAR.val) ∧ P) ipers
      (persist_t' = seq.FAR) (persist_t' = row2.timers.persist))
    (hwake : wake_t'.val = min row2.timers.retransmit.val
      (min ack_t'.val (min row2.timers.time_wait.val
        (min persist_t'.val row2.timers.idle.val)))) :
    { row2 with
      incarnation.ack_owed := ack_owed',
      incarnation.timers := { row2.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } =
      row2 := by
  obtain ⟨hN1, hN2, hN3, hN4, hN5, hN6⟩ := TcpLayerTopTimersTickCloseSlot.timers_none
  have hnd : ∀ x : U64, x = seq.FAR → ¬ (x.val ≤ now.val ∧ x.val < seq.FAR.val) :=
    fun x hx h0 => by rw [hx] at h0; exact absurd h0.2 (lt_irrefl _)
  rw [ite_eq_right (hnd _ (by rw [htim, hN4]))] at hack
  rw [ite_eq_right (fun h0 => hnd _ (by rw [htim, hN2]) h0.1)] at hpers
  obtain ⟨hao, hat⟩ := hack
  rw [htim, hN4] at hat
  rw [htim, hN2] at hpers
  rw [htim, hN1, hN3, hN5, hat, hpers] at hwake
  have hw : wake_t' = seq.FAR := by
    apply UScalar.eq_of_val_eq; rw [hwake]; simp
  have ht' : ({ row2.timers with ack := seq.FAR, persist := seq.FAR, wake := seq.FAR } :
      conn.Timers) = row2.timers := by
    rw [htim]; rewrite [conn.Timers.NONE_eq]; rfl
  rw [hao, hat, hpers, hw, ht']

end TcpLayerTopTimersTickCloseR2Row
