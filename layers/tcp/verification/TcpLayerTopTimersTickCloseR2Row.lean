import TcpLayerTopTimersTickCloseRow
import TcpLayerTopTimersTickCloseR2Rfc

/-! # Phase 4 (`TcpLayerTopTimersTickCloseR2Row`): row facts for the R2 abort of a row tick

Facts about the rows `Conn::tick` passes through on the way to the R2 abort in
`retransmit_timeout` (`layers/tcp/src/output.rs`):

* `idle_kept_shape`: when `idle_due` (`layers/tcp/src/alive.rs`) does not close the row,
  it changes only the keep-alive bookkeeping and the idle and wake deadlines;
* `coldMaskSound_r1`: the R1 write (`r1_advised := true`, with `COLD_RX` marked the
  first time) keeps the cold mask sound;
* `reached_elapsed_mono`: an elapsed-time threshold that is reached stays reached for
  any smaller threshold (R1 is reached when R2 is);
* `tick_tail_closed`: the tail of `Conn::tick` (delayed ACK, persist, wake) leaves a row
  whose timers are all stopped as it is.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseR2Row

/-- `idle_due` without a close changes only `keep_alive_owed`, `keep_alive_from`, the
idle and wake deadlines and the keep-alive and user-timeout deadlines. -/
theorem idle_kept_shape {Bf Rn : Type} {row rowI : conn.Conn Bf Rn} {now : U64}
    (h : (¬ (row.timers.idle.val ≤ now.val ∧ row.timers.idle.val < seq.FAR.val) ∧ rowI = row) ∨
      (row.idle = conn.Idle.On ∧
        ∃ row1 ka ut idle_t wake_t,
          (row1 = row ∨
           (row.keep_alive_at.val ≤ now.val ∧ row.keep_alive_at.val < seq.FAR.val ∧
            ((row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2) ∧
              row.send.max = row.send.una ∧
              row1 = { row with keep_alive_owed := conn.KeepAlive.Owed } ∨
             row1 = { row with keep_alive_from := now }))) ∧
          rowI = { row1 with
            timers := { row1.timers with idle := idle_t, wake := wake_t },
            keep_alive_at := ka,
            user_timeout_at := ut } ∧
          ka.val = keepAliveDeadline row1 ∧
          ut.val = userTimeoutDeadline row1 ∧
          idle_t.val = min ka.val ut.val ∧
          wake_t.val = min row1.timers.retransmit.val
            (min row1.timers.ack.val (min row1.timers.time_wait.val
              (min row1.timers.persist.val idle_t.val))))) :
    ∃ (k : conn.KeepAlive) (f it wt ka ut : U64),
      rowI = { row with
        keep_alive_owed := k, keep_alive_from := f,
        timers := { row.timers with idle := it, wake := wt },
        keep_alive_at := ka, user_timeout_at := ut } := by
  rcases h with ⟨_, hI⟩ | ⟨_, r1, ka, ut, it, wt, hr1, hI, _⟩
  · exact ⟨row.keep_alive_owed, row.keep_alive_from, row.timers.idle, row.timers.wake,
      row.keep_alive_at, row.user_timeout_at, hI⟩
  · rcases hr1 with h1 | ⟨_, _, ⟨_, _, h1⟩ | h1⟩ <;> rw [h1] at hI
    · exact ⟨row.keep_alive_owed, row.keep_alive_from, it, wt, ka, ut, hI⟩
    · exact ⟨conn.KeepAlive.Owed, row.keep_alive_from, it, wt, ka, ut, hI⟩
    · exact ⟨row.keep_alive_owed, now, it, wt, ka, ut, hI⟩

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

/-- The R1 write of `retransmit_timeout` (`r1_advised := true`, `COLD_RX` marked when it
was not yet set, any reports) keeps the cold mask sound. -/
theorem coldMaskSound_r1 {Bf Rn : Type} (row : conn.Conn Bf Rn) (rep : conn.Reports)
    (h : ColdMaskSound row) :
    ColdMaskSound { row with
      cold_mask := if row.retrans.r1_advised then row.cold_mask else row.cold_mask ||| conn.COLD_RX,
      retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
      reports := rep } := by
  have htx1 : conn.COLD_TX.val = 1 := by simp [conn.COLD_TX]
  have hrx2 : conn.COLD_RX.val = 2 := by simp [conn.COLD_RX]
  have hor : ∀ m : U8, (m ||| conn.COLD_RX).val = m.val ||| conn.COLD_RX.val := fun _ => rfl
  have htx_eq : coldTx { row with
      cold_mask := if row.retrans.r1_advised then row.cold_mask else row.cold_mask ||| conn.COLD_RX,
      retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
      reports := rep } = coldTx row := rfl
  cases hadv : row.retrans.r1_advised
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => ?_, fun _ => ?_⟩
    · have hc' : coldTx row = true := by rw [← htx_eq]; simpa [hadv] using hc
      dsimp only
      rw [hor, hrx2, htx1, or_rx_tx]
      have := h.1 hc'
      rwa [htx1] at this
    · dsimp only
      rw [hor, hrx2]
      exact or_rx_rx _
  · simp only [↓reduceIte]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hc' : coldTx row = true := by rw [← htx_eq]; simpa [hadv] using hc
      exact h.1 hc'
    · have hc' : coldRx row = true := by
        unfold coldRx at hc ⊢
        simp only [hadv, Bool.or_true, Bool.true_or] at hc ⊢
      exact h.2 hc'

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
  unfold reached at h ⊢
  cases hw : peerAckWindow a (proj tr) with
  | none => simp only [hw] at h ⊢; exact hany _ h
  | some p =>
    obtain ⟨b, n⟩ := p
    cases n with
    | zero => simp only [hw] at h ⊢; exact hany _ h
    | succ k => simp only [hw] at h ⊢; exact hany _ h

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
      ack_owed := ack_owed',
      timers := { row2.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } =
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
    rw [htim]; unfold conn.Timers.NONE; rfl
  rw [hao, hat, hpers, hw, ht']

end TcpLayerTopTimersTickCloseR2Row
