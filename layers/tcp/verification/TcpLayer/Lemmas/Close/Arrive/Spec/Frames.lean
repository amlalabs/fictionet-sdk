import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.TimeWaitAgain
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
  unfold arrive.Conn.time_wait_again
  simp only [TcpLayerHas.has_eq, bind_ok]
  cases hst : c.incarnation.state with
  | TimeWait =>
    have heta : { c with incarnation.state := conn.State.TimeWait } = c := by rw [← hst]
    simp only [hst, Bool.true_and, bind_ok]
    cases hf : ((flags &&& arrive.FIN) != 0#u8) <;> cases hs : ((flags &&& arrive.SYN) != 0#u8) <;>
      cases hrf : c.incarnation.recv.fin
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · -- Only firing-eligible case: `TimeWait`, `FIN = true`, `SYN = false`, `recv.fin = true`
      simp only [hf, hs, hrf, Bool.not_false, Bool.and_self, ↓reduceIte, lift]
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have h64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
        rw [UScalar.size_def]; simp [UScalarTy.numBits]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      obtain ⟨lifted, hlift, hlv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sequence (by omega))
      have hlift_le : lifted.val ≤ c.incarnation.recv.next.val + 2 ^ 31 := by
        rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
        have : (sequence.val + 2 ^ 32 - c.incarnation.recv.next.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        split_ifs <;> omega
      have hcast_v : (UScalar.cast .U64 text).val = text.val := by
        rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨fin_at, hfa, hfav⟩ := ok_of_spec
        (UScalar.add_spec (x := lifted) (y := UScalar.cast .U64 text) (by rw [hmax, hcast_v]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
        (UScalar.add_spec (x := fin_at) (y := 1#u64) (by rw [hmax, hfav, h1v]; omega))
      by_cases heq : i2 = c.incarnation.recv.next
      · obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ := enter_time_wait_spec iR iM eR eM c c.now
        refine ⟨_, ?_, (fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), fun hnot => ?_⟩
        · simp only [uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
            ↓reduceIte, hlift, bind_ok, hfa, hi2, heq]
          rw [heta, htw]
        · exfalso; apply hnot
          exact ⟨trivial, trivial, trivial, trivial, lifted, hlift, by have := congrArg UScalar.val heq; omega⟩
      · refine ⟨c, ?_, fun hfires => ?_, fun _ => rfl⟩
        · simp only [uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
            ↓reduceIte, hlift, bind_ok, hfa, hi2, heq]
          rw [heta]
        · exfalso
          obtain ⟨_, _, _, _, l', hl', hsum⟩ := hfires
          rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
          exact heq (UScalar.eq_of_val_eq (by omega))
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    refine ⟨c, ?_, (fun h => by cases h.1), (fun _ => rfl)⟩
    simp [hst]; rw [← hst]

/-! ## The cold mask -/

theorem refresh_cold_mask_spec (c : conn.Conn B E) :
    ∃ cm : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation.cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with incarnation.cold_mask := cm } := by
  obtain ⟨mask, run, deferred⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM c
  exact ⟨mask, run, deferred,
    (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM c _ run).2⟩

end TcpLayerTopCloseArriveSpec
