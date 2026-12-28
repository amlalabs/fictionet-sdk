import TcpLayer.Inv.TopInv.RowDefs.ColdMask
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Waits

/-! # The last step of `Conn::sent`

The deadlines, the wake time, the debt and the cold mask of the row the tail leaves.
`TcpLayerTopTimersBurstSent.sent_tail_frame` gives every other field. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (sent_tail_kept sent_tail_frame sent_tail_clocks)
open TcpLayerTopTimersWaits (Waits waitsWith_iff waitsWith_false_iff)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row sent : conn.Conn B E} {plan : output.Plan} {now : U64} {idle changed : Bool}

/-- The persist deadline after the tail. -/
theorem sent_tail_persist
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) :
    (¬ Waits sent ∨ sent.incarnation.send.max ≠ sent.incarnation.send.una →
      sent.incarnation.timers.persist = seq.FAR) ∧
    (Waits sent ∧ sent.incarnation.send.max = sent.incarnation.send.una →
      (sent.incarnation.timers.persist = row.incarnation.timers.persist ∧
        row.incarnation.timers.persist ≠ seq.FAR) ∨
      sent.incarnation.timers.persist.val =
        min (now.val + TcpLayerTopTimersEmitRow.persistDelay sent) seq.FAR.val ∨
      sent.incarnation.timers.persist.val = min (now.val + (TcpEffect.sentProbeMs row).val) seq.FAR.val) := by
  obtain ⟨unsent, left, kept⟩ := sent_tail_kept run
  obtain ⟨_, left', value⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM row
  obtain rfl := Library.ok_inj (left.symm.trans left')
  have frame := sent_tail_frame run
  have waits : Waits sent ↔ Waits row := iff_of_eq ((congrArg Waits frame).trans rfl)
  have send : sent.incarnation.send = row.incarnation.send := congrArg (·.incarnation.send) frame
  have persist := congrArg (·.incarnation.timers.persist) kept.frame
  have delay : (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val =
      TcpLayerTopTimersEmitRow.persistDelay sent := by
    obtain ⟨_, ran, value⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec iR iM eR eM row
    rw [Library.ok_inj ((TcpEffect.persist_ms_eq iR iM eR eM row).symm.trans ran), value]
    exact ((congrArg TcpLayerTopTimersEmitRow.persistDelay frame).trans rfl).symm
  obtain ⟨off, on⟩ := TcpEffect.sentPersist_timer row plan unsent now changed
  rw [waits, send, persist, ← waitsWith_iff value, Bool.not_eq_true, ← delay]
  refine ⟨off, fun ⟨waiting, flat⟩ => (on waiting flat).imp_right (Or.imp ?_ ?_)⟩ <;>
    exact fun set => (congrArg UScalar.val set).trans (TcpLayerTopTimersTickRow.u64_sat_add_val _ _)

/-- With the idle timer off, the tail keeps its deadlines. -/
theorem sent_tail_idle_off
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) (off : idle = false) :
    sent.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
      sent.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
      sent.incarnation.timers.idle = row.incarnation.timers.idle := by
  obtain ⟨unsent, _, kept⟩ := sent_tail_kept run
  obtain ⟨idled, asks, gives⟩ := kept.idle_off off
  rw [idled, asks, gives]
  rcases TcpEffect.sentPersist_cases row plan unsent now changed with ⟨same, _⟩ | ⟨same, _⟩ | ⟨_, same, _⟩ <;>
    rw [same]
  · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_⟩
    change (TcpEffect.sentProbeTimers row).idle = _
    unfold TcpEffect.sentProbeTimers
    split <;> rfl
  · exact ⟨rfl, rfl, rfl⟩

/-- With the idle timer on, the tail arms it from the row it leaves. -/
theorem sent_tail_idle_on
    (ordered : HasFourTuple sent.incarnation.state → sent.incarnation.send.iss.val ≤ sent.incarnation.send.una.val)
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) (on : idle = true) :
    sent.incarnation.keep_alive_at.val = keepAliveDeadline sent ∧
      sent.incarnation.user_timeout_at.val = userTimeoutDeadline sent ∧
      sent.incarnation.timers.idle.val =
        min sent.incarnation.keep_alive_at.val sent.incarnation.user_timeout_at.val := by
  obtain ⟨_, _, kept⟩ := sent_tail_kept run
  obtain ⟨idled, asks, gives⟩ := kept.idle_on on
  rw [kept.frame] at ordered
  rw [idled, asks, gives]
  exact ⟨(TcpLayerTopTimersTickRow.keepAliveAt_val_eq _).trans (congrArg keepAliveDeadline kept.frame).symm,
    (TcpLayerTopTimersTickRow.userTimeoutAt_val_eq _ ordered).trans (congrArg userTimeoutDeadline kept.frame).symm,
    TcpEffect.lesser_val _ _⟩

/-- The wake time is the first deadline after the tail, if it was before a send that moved no timer. -/
theorem sent_tail_wake
    (settled : changed = false → idle = false →
      row.incarnation.timers.wake = TcpEffect.wakeOf row.incarnation.timers)
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) :
    sent.incarnation.timers.wake = TcpEffect.wakeOf sent.incarnation.timers := by
  cases run with
  | @mk unsent _ self8 self9 _ arm settle _ =>
    have wake : self9.incarnation.timers.wake = TcpEffect.wakeOf self9.incarnation.timers := by
      cases settle with
      | settle _ ran =>
        rw [TcpEffect.settle_eq] at ran
        obtain rfl := Library.ok_inj ran
        rfl
      | unchanged still =>
        obtain ⟨same, still⟩ := TcpEffect.sentPersist_unmoved still
        cases arm with
        | off off => rw [same]; exact settled still off
        | on _ ran =>
          obtain rfl := Library.ok_inj ((TcpEffect.arm_idle_eq iR iM eR eM _).symm.trans ran)
          rfl
    unfold TcpEffect.sentFinalRow
    split <;> exact wake

/-- The tail keeps `owes` while the row owes something else, or text waits with nothing in flight. -/
theorem sent_tail_owes
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent)
    (left : sent.incarnation.ack_owed = true ∨ TcpEffect.finUnsent sent = true ∨
      sent.incarnation.resend ≠ .No ∨ sent.incarnation.keep_alive_owed = .Owed ∨ sent.reset ≠ .None ∨
      sent.incarnation.send.next = sent.incarnation.send.iss ∨
      (0 < sent.send_buffer.len.val - (sent.incarnation.send.next.val - sent.incarnation.send.una.val) ∧
        sent.incarnation.send.next = sent.incarnation.send.una)) :
    sent.owes = row.owes := by
  obtain ⟨_, unsentRun, value⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM row
  cases run with
  | @mk unsent moreText self8 self9 unsentOk arm settle more =>
    obtain rfl := Library.ok_inj (unsentOk.symm.trans unsentRun)
    let read (r : conn.Conn B E) := (r.owes, r.incarnation.send, r.send_buffer)
    have persisted : read (TcpEffect.sentPersist row plan unsent now changed).1 = read row := by
      rcases TcpEffect.sentPersist_cases row plan unsent now changed with ⟨same, _⟩ | ⟨same, _⟩ | ⟨_, same, _⟩ <;>
        exact (congrArg read same).trans rfl
    have idled : read self8 = read row := by
      cases arm with
      | off _ => exact persisted
      | on _ ran =>
        obtain rfl := Library.ok_inj ((TcpEffect.arm_idle_eq iR iM eR eM _).symm.trans ran)
        exact persisted
    have same : read self9 = read row := by
      cases settle <;> exact idled
    obtain ⟨owes, same⟩ := Prod.mk.inj same
    obtain ⟨send, buffer⟩ := Prod.mk.inj same
    unfold TcpEffect.sentFinalRow at left ⊢
    split
    · rename_i clears
      rw [ite_eq_left clears] at left
      dsimp only at left
      simp only [TcpEffect.sentClearsOwes, Bool.and_eq_true, and_assoc, Bool.not_eq_true', bne_iff_ne] at clears
      obtain ⟨noMore, noAck, _, noResend, noAsk, noReset, begun, noFin⟩ := clears
      refine absurd left ?_
      rintro (ack | fin | resend | ask | reset | fresh | ⟨text, flat⟩)
      · exact Bool.noConfusion (noAck.symm.trans ack)
      · exact Bool.noConfusion (noFin.symm.trans fin)
      · split at noResend <;> simp_all
      · simp only [ask] at noAsk; cases noAsk
      · split at noReset <;> simp_all
      · exact begun fresh
      · cases more with
        | has_unsent _ _ => simp [TcpEffect.sentMoreText, flat] at noMore
        | no_unsent none =>
          refine none (?_ : 0 < unsent.val)
          rw [value, ← send, ← buffer]
          exact text
    · exact owes

theorem sent_tail_r2 (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) :
    sent.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms :=
  congrArg (·.incarnation.retrans.r2_syn_ms) (sent_tail_frame run)

/-- The tail writes nothing the cold mask sums up, but the R1 mark, which it only clears. -/
theorem sent_tail_sound (sound : ColdMaskSound row)
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) : ColdMaskSound sent := by
  have frame := sent_tail_frame run
  have mask : sent.cold_mask = row.cold_mask := congrArg (·.cold_mask) frame
  have advised : sent.incarnation.retrans.r1_advised = true → row.incarnation.retrans.r1_advised = true := by
    rcases sent_tail_clocks run with same | ⟨_, _, _, same⟩ <;> rw [same]
    · exact id
    · unfold TcpEffect.sentProbeRow
      dsimp only
      split
      · exact nofun
      · exact id
  rw [ColdMaskSound, mask]
  refine ⟨fun cold => sound.1 ((congrArg coldTx frame).symm.trans cold), fun cold => sound.2 ?_⟩
  rw [congrArg coldRx frame] at cold
  unfold coldRx at cold ⊢
  simp only [Bool.or_eq_true] at cold ⊢
  tauto

end TcpLayerTopTimersRowEmitResidual
