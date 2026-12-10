import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.AfterTupleCong
import TcpLayer.Effect.Seq.Max64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_tail_shape
  ResentCongKeep)

/-- **`Conn::sent` and the loss-recovery bookkeeping.** With `e1` the end of the segment's
sequence space: the previous loss window's start, the loss flight and the round's budget
are kept; outside fast recovery, a send that occupies sequence space while SND.UNA is at the
window's start takes the window's end to the new SND.MAX when it is past it; in fast
recovery such a send is counted in the round and becomes its last. Nothing else changes
them. (`ColdMaskSound`: with `COLD_TX` clear there is no window and no fast recovery.) -/
theorem sent_cong (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) (sound : ColdMaskSound old) :
    ∃ e1 : U64, e1.val = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1
          else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1
          else 0) ∧
      sent.incarnation.send_cold.prev_loss_start = old.incarnation.send_cold.prev_loss_start ∧
      sent.incarnation.send_cold.loss_flight = old.incarnation.send_cold.loss_flight ∧
      sent.incarnation.send_cold.ep_seg_budget = old.incarnation.send_cold.ep_seg_budget ∧
      ((old.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
          old.incarnation.congestion.recovery ≠ .Fast ∧
          old.incarnation.send.una = old.incarnation.send_cold.prev_loss_start ∧
          old.incarnation.send_cold.prev_loss_end.val < max e1.val old.incarnation.send.max.val ∧
          built.plan.seq.val < e1.val) →
        sent.incarnation.send_cold.prev_loss_end.val = max e1.val old.incarnation.send.max.val) ∧
      (¬ (old.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
          old.incarnation.congestion.recovery ≠ .Fast ∧
          old.incarnation.send.una = old.incarnation.send_cold.prev_loss_start ∧
          old.incarnation.send_cold.prev_loss_end.val < max e1.val old.incarnation.send.max.val ∧
          built.plan.seq.val < e1.val) →
        sent.incarnation.send_cold.prev_loss_end = old.incarnation.send_cold.prev_loss_end) ∧
      ((old.incarnation.congestion.recovery = .Fast ∧ built.plan.seq.val < e1.val) →
        sent.incarnation.send_cold.ep_seg_sent =
          core.num.U64.saturating_add old.incarnation.send_cold.ep_seg_sent 1#u64 ∧
        sent.incarnation.send_cold.ep_last_seq = built.plan.seq ∧
        ∃ (mrs : Option U64) (rr : U64),
          sent.incarnation.send_cold.ep_min_until =
            TcpEffect.greater old.incarnation.send_cold.ep_min_until
              (core.num.U64.saturating_add now (mrs.getD 0#u64)) ∧
          sent.incarnation.send_cold.ep_round_until =
            TcpEffect.greater old.incarnation.send_cold.ep_round_until
              (core.num.U64.saturating_add now (TcpEffect.greater rr 1#u64))) ∧
      (¬ (old.incarnation.congestion.recovery = .Fast ∧ built.plan.seq.val < e1.val) →
        sent.incarnation.send_cold.ep_seg_sent = old.incarnation.send_cold.ep_seg_sent ∧
        sent.incarnation.send_cold.ep_last_seq = old.incarnation.send_cold.ep_last_seq ∧
        (sent.incarnation.send_cold.ep_min_until, sent.incarnation.send_cold.ep_round_until) =
    (old.incarnation.send_cold.ep_min_until, old.incarnation.send_cold.ep_round_until)) := by
  apply TcpLayerTopTimersBurstSent.sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState hend hendNe _next hmax _acked _unacked tupleRun
    remainder _cold1 _karn keep _cwnd5
  refine ⟨end1, hend, ?_⟩
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have cong5 : self5.incarnation.congestion.recovery = old.incarnation.congestion.recovery := by
    rw [shape5, shape4, shape3, shape2]
    exact congrArg (·.recovery) keep.2.2.2.2.2.2.2.1
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have max5 : self5.incarnation.send.max = max1 := by rw [shape5]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, -⟩ := keep
  -- What `sent_cold` wrote on `self5`, read back on `old`.
  have hend_ge : built.plan.seq.val ≤ end1.val := by rw [hend]; omega
  have occ_iff : built.plan.seq.val < end1.val ↔
      (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
    rw [← hendNe]
    constructor
    · intro hlt heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
    · intro hne; have : end1.val ≠ built.plan.seq.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      omega
  -- With `COLD_TX` clear: no window and no fast recovery.
  have quiet : (old.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 →
      old.incarnation.send_cold.prev_loss_end = 0#u64 ∧
      old.incarnation.congestion.recovery ≠ .Fast := by
    intro h0
    have hnot : coldTx old = false := by
      cases hct : coldTx old
      · rfl
      · exfalso
        apply sound.1 hct
        have := congrArg UScalar.val h0
        rw [UScalar.val_and] at this
        exact this
    unfold coldTx at hnot
    simp only [Bool.or_eq_false_iff] at hnot
    have hple := hnot.1.1.1.1.2
    have hrec := hnot.1.1.1.2
    refine ⟨?_, fun hf => ?_⟩
    · simpa using hple
    · simp only [conn.Conn.congestion] at hrec
      rw [hf] at hrec
      cases hrec
  have hres : (built.plan.seq.val < end1.val ∧ CongCold self5 sent built.plan end1 now) ∨
      (CongSame self5 sent ∧
        (old.incarnation.send_cold.prev_loss_end = 0#u64 ∧
          old.incarnation.congestion.recovery ≠ .Fast ∨ ¬ built.plan.seq.val < end1.val)) := by
    have T := tup_cong iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple
      tupleRun
    have A := after_tuple_cong iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
    have cold5' : self5.incarnation.send_cold.prev_loss_end = old.incarnation.send_cold.prev_loss_end :=
      by rw [cold5]; exact k2
    by_cases ht : 0 < built.plan.text.val
    · have ht0 : built.plan.text ≠ 0#u64 := fun h0 => by rw [h0] at ht; exact absurd ht (by decide)
      have same := A.1 (fun c => ht0 c.2)
      by_cases htx : (old.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
      · obtain ⟨q1, q2⟩ := quiet htx
        refine Or.inr ⟨?_, Or.inl ⟨q1, q2⟩⟩
        rcases (T.2 ht).2 with c | c
        · exact (c.same_of (by rw [cold5']; exact q1) (by rw [cong5]; exact q2)).trans same
        · exact c.trans same
      · exact Or.inl ⟨occ_iff.mpr (Or.inl ht),
          ((T.2 ht).1 (by rw [mask5]; exact htx)).trans_same same⟩
    · obtain ⟨tc, ts, tg, tm⟩ := T.1 ht
      by_cases hsf : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · have ht0 : built.plan.text = 0#u64 := by
          apply UScalar.eq_of_val_eq; have := Nat.eq_zero_of_not_pos ht; simpa using this
        obtain ⟨a1, a2⟩ := A.2 hsf ht0
        by_cases htx : (old.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
        · refine Or.inr ⟨CongSame.of_row tc (a2 (by rw [tm, mask5]; exact htx)),
            Or.inl (quiet htx)⟩
        · exact Or.inl ⟨occ_iff.mpr (Or.inr hsf),
            CongCold.of_row tc ts tg (a1 (by rw [tm, mask5]; exact htx))⟩
      · have same := A.1 (fun c => hsf c.1)
        refine Or.inr ⟨CongSame.of_row tc same, Or.inr ?_⟩
        rw [occ_iff]
        rintro (h | h)
        · exact ht h
        · exact hsf h
  rcases hres with ⟨hocc, hc⟩ | ⟨hs, hq⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hc
    rw [cold5, k1] at a1; rw [cold5, k3] at a2; rw [cold5, k4] at a3
    rw [cold5, k2, k1, cong5, una5, max5] at a4 a5
    obtain ⟨k7a, k7b⟩ := Prod.mk.inj k7
    rw [cold5, k5, k7a, k7b, cong5] at a6
    rw [cold5, k5, k6, k7, cong5] at a7
    refine ⟨a1, a2, a3, fun c => ?_, fun c => a5 ?_, fun c => a6 ⟨c.1, c.2⟩, fun c => a7 ?_⟩
    · rw [a4 ⟨c.1, c.2.1, c.2.2.1, by rw [hmax]; exact c.2.2.2.1⟩, hmax]
    · rintro ⟨c1, c2, c3, c4⟩
      exact c ⟨c1, c2, c3, by rw [← hmax]; exact c4, hocc⟩
    · rintro ⟨c1, -⟩; exact c ⟨c1, hocc⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs
    rw [cold5] at a1 a2 a3 a4 a5 a6 a7
    have hC : ¬ (old.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
          old.incarnation.congestion.recovery ≠ .Fast ∧
          old.incarnation.send.una = old.incarnation.send_cold.prev_loss_start ∧
          old.incarnation.send_cold.prev_loss_end.val < max end1.val old.incarnation.send.max.val ∧
          built.plan.seq.val < end1.val) := by
      rintro ⟨c1, -, -, -, c5⟩
      rcases hq with ⟨q1, -⟩ | q
      · exact c1 q1
      · exact q c5
    have hF : ¬ (old.incarnation.congestion.recovery = .Fast ∧ built.plan.seq.val < end1.val) := by
      rintro ⟨c1, c2⟩
      rcases hq with ⟨-, q2⟩ | q
      · exact q2 c1
      · exact q c2
    exact ⟨a1.trans k1, a2.trans k3, a3.trans k4, fun c => absurd c hC, fun _ => a4.trans k2,
      fun c => absurd c hF, fun _ => ⟨a5.trans k5, a6.trans k6, a7.trans k7⟩⟩

end Native
end TcpLayerTopTimersRowEmitResidual
