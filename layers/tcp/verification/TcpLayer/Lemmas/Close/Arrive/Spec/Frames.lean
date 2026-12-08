import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.TimeWaitAgain
import TcpLayer.Effect.Congestion.InitialWindow
import TcpLayer.Effect.Congestion.New
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Tw.Enter
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTimeWait
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveSpec

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `time_wait_again_spec` -/

theorem time_wait_again_spec (c : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) (htext : text.val ≤ 65535) :
    ∃ c', arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok c' ∧
      let fires := c.incarnation.state = conn.State.TimeWait ∧
        ((flags &&& arrive.FIN) != 0#u8) = true ∧
        ((flags &&& arrive.SYN) != 0#u8) = false ∧
        c.incarnation.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq c.incarnation.recv.next sequence = ok lifted ∧
          lifted.val + text.val + 1 = c.incarnation.recv.next.val
      (fires → ∃ tm : conn.Timers,
        c' = { c with
          incarnation.state := conn.State.TimeWait, changed := true, incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) ∧
      (¬ fires → c' = c) := by
  by_cases guard : c.incarnation.state = .TimeWait ∧ (flags &&& arrive.FIN) ≠ 0#u8 ∧
      (flags &&& arrive.SYN) = 0#u8 ∧ c.incarnation.recv.fin = true
  · obtain ⟨state, fin, syn, received⟩ := guard
    have limit : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have max64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]
      simp [UScalarTy.numBits]
    obtain ⟨position, lift, positionVal⟩ :=
      ok_of_spec (lift_seq_spec c.incarnation.recv.next sequence (by omega))
    have upper : position.val ≤ c.incarnation.recv.next.val + 2 ^ 31 := by
      rw [positionVal]
      unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
      have residue : (sequence.val + 2 ^ 32 - c.incarnation.recv.next.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 :=
        Nat.mod_lt _ (by decide)
      split_ifs <;> omega
    have textVal : (UScalar.cast .U64 text).val = text.val := by
      rw [UScalar.cast_val_eq]
      simp [UScalarTy.numBits]
      omega
    obtain ⟨finStart, addText, finStartVal⟩ := ok_of_spec
      (UScalar.add_spec (x := position) (y := UScalar.cast .U64 text) (by rw [max64, textVal]; omega))
    obtain ⟨finEnd, addFin, finEndVal⟩ := ok_of_spec
      (UScalar.add_spec (x := finStart) (y := 1#u64)
        (by rw [max64, finStartVal, show (1#u64).val = 1 from rfl]; omega))
    have endVal : finEnd.val = position.val + text.val + 1 := by
      rw [finEndVal, finStartVal, textVal]
      rfl
    by_cases next : finEnd = c.incarnation.recv.next
    · obtain ⟨timers, entered, ret, ack, persist, idle, timeout, wake⟩ :=
        enter_time_wait_spec iR iM eR eM c c.now
      have restarted := TcpEffect.time_wait_again_of_run iR iM eR eM
        (.restarted state fin syn received lift addText (next ▸ addFin) entered)
      refine ⟨_, restarted, fun _ => ⟨timers, rfl, ret, ack, persist, idle, timeout, wake⟩,
        fun noFire => False.elim (noFire ?_)⟩
      exact ⟨state, by simp [bne_iff_ne, fin], by simp [syn], received, position, lift, by rw [next] at endVal; exact endVal.symm⟩
    · have stayed := TcpEffect.time_wait_again_of_run iR iM eR eM
        (.not_at_next state fin syn received lift addText addFin next)
      refine ⟨c, stayed, fun fire => False.elim ?_, fun _ => rfl⟩
      obtain ⟨_, _, _, _, samePosition, read, ends⟩ := fire
      have same := Result.ok_injective (read.symm.trans lift)
      rw [same] at ends
      exact next (UScalar.eq_of_val_eq (endVal.trans ends))
  · refine ⟨c, TcpEffect.time_wait_again_skip_eq iR iM eR eM c flags sequence text guard,
      fun fire => False.elim (guard ?_), fun _ => rfl⟩
    exact ⟨fire.1, by simpa [bne_iff_ne] using fire.2.1,
      by simpa using fire.2.2.1, fire.2.2.2.1⟩

/-! ## The cold mask -/

theorem refresh_cold_mask_spec (c : conn.Conn B E) :
    ∃ cm : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation.cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with incarnation.cold_mask := cm } := by
  obtain ⟨mask, run, deferred⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM c
  exact ⟨mask, run, deferred,
    (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM c _ run).2⟩

theorem congestion_opened_ok (mss iss : U64) (repair : congestion.Repair)
    (hmss : mss.val ≤ 65535) (hiss_lo : seq.CYCLE.val ≤ iss.val) (hiss_hi : iss.val < seq.LIMIT.val) :
    ∃ cg : congestion.Congestion, congestion.Congestion.opened mss iss repair = ok cg ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mss ∧ cg.recover = iss ∧ cg.repair = repair ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if mss.val > 2190 then 2 * mss.val else if mss.val > 1095 then 3 * mss.val else 4 * mss.val) := by
  obtain ⟨iw, hiw, -⟩ := TcpEffect.Congestion.initial_window_ok mss (by rw [U64.max_eq]; omega)
  have hiwv : iw.val = (if mss.val > 2190 then 2 * mss.val else if mss.val > 1095 then 3 * mss.val
      else 4 * mss.val) := by
    rw [TcpEffect.Congestion.initial_window_val hiw]; split_ifs <;> omega
  exact ⟨_, TcpEffect.Congestion.opened_of_new (TcpEffect.Congestion.new_of_iw hiw), ⟨hmss, hiss_lo, hiss_hi⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, hiwv⟩

end TcpLayerTopCloseArriveSpec
