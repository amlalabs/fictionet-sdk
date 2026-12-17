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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

/-! # `Conn::sent` on the zero-window probe clock, exactly

`sent_probe_since`: the probe clock after `Conn::sent` is `now` exactly when `sent_zwp` starts it
(zero send window, no SYN, the segment's sequence space covers SND.UNA, the clock off), and the
clock before otherwise. `sent_zwp` runs inside `Conn::sent_cold`, which `Conn::sent` reaches from
two places: after a segment with text when a cold bit is set, and after a SYN or FIN without text
when `COLD_TX` is set. Both reach it whenever `COLD_TX` is set, which `ColdMaskSound` gives for a
zero send window past SYN-SENT. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false

namespace TcpLayerTopEmitSentProbeNative

/-- The end of a plan's sequence space: its first position, its text, then one each for SYN and
FIN (`Conn::sent`'s `end`). -/
def sentEnd (plan : output.Plan) : Nat :=
  plan.seq.val + plan.text.val +
    (if ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
    (if ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0)

theorem cold_tx_of_val {m : U8} (h : (m.val &&& conn.COLD_TX.val) ≠ 0) :
    (m &&& conn.COLD_TX) ≠ 0#u8 := by
  intro e
  apply h
  rw [← UScalar.val_and, e]
  rfl

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The retry block of a send with text: the cold call there (`COLD_TX` set whenever the window
is zero) starts the probe clock as `sent_zwp` does. -/
private theorem tup_probe_since_text (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup)
    (text : 0 < plan.text.val)
    (cold : self5.incarnation.send.window = 0#u64 →
      TcpLayerTopTimersBurstSent.textColdTail self5.incarnation.cold_mask) :
    (tupToConn tup).incarnation.retrans.probe_since =
      (if self5.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
          plan.seq.val < end1.val ∧ plan.seq.val ≤ self5.incarnation.send.una.val ∧
          self5.incarnation.send.una.val < end1.val ∧
          self5.incarnation.retrans.probe_since = seq.FAR
        then now else self5.incarnation.retrans.probe_since) := by
  have textP : plan.text > 0#u64 := by
    simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using text
  unfold sentTupStep at run
  split at run
  · obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have since1 : (tupToConn t1).incarnation.retrans.probe_since =
        (if self5.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
            plan.seq.val < end1.val ∧ plan.seq.val ≤ self5.incarnation.send.una.val ∧
            self5.incarnation.send.una.val < end1.val ∧
            self5.incarnation.retrans.probe_since = seq.FAR
          then now else self5.incarnation.retrans.probe_since) := by
      obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
      simp only [lift, bind_ok] at ht1
      obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
      have m6 : self6.incarnation.retrans.probe_since =
          (if self5.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
              plan.seq.val < end1.val ∧ plan.seq.val ≤ self5.incarnation.send.una.val ∧
              self5.incarnation.send.una.val < end1.val ∧
              self5.incarnation.retrans.probe_since = seq.FAR
            then now else self5.incarnation.retrans.probe_since) := by
        split at hs6
        · exact TcpLayerTopTimersEmitSent.sent_cold_probe_since iR iM eR eM
            { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
            prev_max end1 now (fun hw => (cold hw).2) hs6
        · rename_i gate
          by_cases hw : self5.incarnation.send.window = 0#u64
          · exact absurd (cold hw).1 gate
          · obtain rfl := ok_inj hs6
            simp [hw]
      obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
      simp only [uncurry_apply_pair] at ht1
      obtain rfl := ok_inj ht1
      exact m6
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
      x19, x20, x21, x22, x23, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35,
      x36, _, x36b, rl1, x38, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51,
      x52, x53, x54, x55, x56, x57, x58, x59⟩
    dsimp only [tupToConn] at since1
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨i49, s7, rl2, es2, b15⟩, hquad, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    dsimp only [tupToConn]
    split at hquad
    · obtain ⟨⟨fh, fd⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨_, _, hquad⟩ := bind_ok_inv hquad
      obtain ⟨⟨i50, i51, fh1, b16, es3⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨es4, at1⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨i52, b17⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      exact since1
    · obtain ⟨⟨i50, b16⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      exact since1
  · rename_i noStep
    exact absurd (by simp [textP]) noStep

/-- The retry block of a send without text keeps the probe clock, the cold mask and the send
variables: its cold call is for text only, and the rearm writes the stall clocks and the
retransmission deadline. -/
private theorem tup_probe_since_noText (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup)
    (noText : plan.text = 0#u64) :
    (tupToConn tup).incarnation.retrans.probe_since = self5.incarnation.retrans.probe_since ∧
      (tupToConn tup).incarnation.cold_mask = self5.incarnation.cold_mask ∧
      (tupToConn tup).incarnation.send = self5.incarnation.send := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  simp only [noText, noMore, decide_false, Bool.false_or, ↓reduceIte] at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    simp only [bind_ok, uncurry_apply_pair, lift] at run
    obtain ⟨⟨deadline, sendT, retrans, ecn, changed⟩, selected, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    cases marker : self5.retrans.first_handoff
    all_goals
      simp only [marker, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at selected
      repeat' (split at selected <;> (try simp only [bind_ok, uncurry_apply_pair] at selected))
      all_goals
        have eqS := (Prod.mk.inj (Prod.mk.inj (ok_inj selected)).2).1
        have eqR := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj selected)).2).2).1
        rw [← eqR, ← eqS]
        exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := ok_inj run
    exact ⟨rfl, rfl, rfl⟩

/-- The steps of `Conn::sent` after the retry block: a SYN or FIN without text goes through
`Conn::sent_cold` when `COLD_TX` is set, where `sent_zwp` may start the probe clock; nothing else
there moves it. -/
private theorem after_tuple_probe_since (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    (synFin ≠ 0#u8 → plan.text = 0#u64 → (before.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 →
      sent.incarnation.retrans.probe_since =
        (if before.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
            plan.seq.val < endSeq.val ∧ plan.seq.val ≤ before.incarnation.send.una.val ∧
            before.incarnation.send.una.val < endSeq.val ∧
            before.incarnation.retrans.probe_since = seq.FAR
          then now else before.incarnation.retrans.probe_since)) ∧
    (¬ (synFin ≠ 0#u8 ∧ plan.text = 0#u64 ∧ (before.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8) →
      sent.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since) := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.retrans = coldRow.incarnation.retrans := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentRetrans : sent.incarnation.retrans = coldRow.incarnation.retrans := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentRetrans]
  refine ⟨fun hsf hnt htx => ?_, fun hnot => ?_⟩
  · have hsf' : (synFin != 0#u8) = true := bne_iff_ne.mpr hsf
    have htx' : (before.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true := bne_iff_ne.mpr htx
    rw [ite_eq_left hsf', ite_eq_left hnt, ite_eq_left htx'] at coldRun
    exact TcpLayerTopTimersEmitSent.sent_cold_probe_since iR iM eR eM before coldRow plan prevMax
      endSeq now (fun _ h => htx h.2) coldRun
  · split at coldRun
    · rename_i hsf
      split at coldRun
      · rename_i hnt
        split at coldRun
        · rename_i htx
          exact absurd ⟨bne_iff_ne.mp hsf, hnt, bne_iff_ne.mp htx⟩ hnot
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; rfl

/-- **`Conn::sent` on the zero-window probe clock.** With `COLD_TX` set whenever the send window
is zero and the segment has no SYN, and no SYN with text, the probe clock after the send is
`now` exactly when `sent_zwp` starts it: zero send window, no SYN, sequence space covering
SND.UNA (SEG.SEQ <= SND.UNA < end), the clock off. Otherwise it is the clock before. -/
theorem sent_probe_since (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (cold : old.incarnation.send.window = 0#u64 → (built.plan.flags &&& arrive.SYN) = 0#u8 →
      (old.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (textNoSyn : 0 < built.plan.text.val → (built.plan.flags &&& arrive.SYN) = 0#u8) :
    sent.incarnation.retrans.probe_since =
      (if old.incarnation.send.window = 0#u64 ∧ (built.plan.flags &&& arrive.SYN) = 0#u8 ∧
          built.plan.seq.val < sentEnd built.plan ∧
          built.plan.seq.val ≤ old.incarnation.send.una.val ∧
          old.incarnation.send.una.val < sentEnd built.plan ∧
          old.incarnation.retrans.probe_since = seq.FAR
        then now else old.incarnation.retrans.probe_since) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState endVal endNe _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have win5 : self5.incarnation.send.window = old.incarnation.send.window := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have probe5 : self5.incarnation.retrans.probe_since = old.incarnation.retrans.probe_since := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have hend : sentEnd built.plan = end1.val := endVal.symm
  rw [hend]
  by_cases ht : 0 < built.plan.text.val
  · have tupSince := tup_probe_since_text iR iM eR eM self5 built.plan end1 old.incarnation.send.max
      now tc1 tuple tupleRun ht (fun hw => by
        rw [mask5]
        exact TcpLayerTopTimersBurstSent.textColdTail_of_tx _
          (cold (by rw [← win5]; exact hw) (textNoSyn ht)))
    have hz : built.plan.text ≠ 0#u64 := by
      intro e; rw [e] at ht; exact absurd ht (by decide)
    have kept := (after_tuple_probe_since iR iM eR eM (tupToConn tuple) sent built.plan _ _ _ _ _ _
      remainder).2 (fun h => hz h.2.1)
    rw [kept, tupSince, win5, una5, probe5]
  · have hz : built.plan.text = 0#u64 := by
      apply UScalar.eq_of_val_eq
      have h0 : (0#u64 : U64).val = 0 := rfl
      omega
    obtain ⟨tProbe, tMask, tSend⟩ := tup_probe_since_noText iR iM eR eM self5 built.plan end1
      old.incarnation.send.max now tc1 tuple tupleRun hz
    have hwT : (tupToConn tuple).incarnation.send.window = old.incarnation.send.window := by
      rw [tSend]; exact win5
    have huT : (tupToConn tuple).incarnation.send.una = old.incarnation.send.una := by
      rw [tSend]; exact una5
    have hpT : (tupToConn tuple).incarnation.retrans.probe_since =
        old.incarnation.retrans.probe_since := tProbe.trans probe5
    have hmT : (tupToConn tuple).incarnation.cold_mask = old.incarnation.cold_mask :=
      tMask.trans mask5
    obtain ⟨viaCold, kept⟩ := after_tuple_probe_since iR iM eR eM (tupToConn tuple) sent built.plan
      _ _ _ _ _ _ remainder
    by_cases hgo : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 ∧
        ((tupToConn tuple).incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8
    · rw [viaCold hgo.1 hz hgo.2, hwT, huT, hpT]
    · rw [kept (fun h => hgo ⟨h.1, h.2.2⟩), hpT]
      symm
      apply ite_eq_right
      rintro ⟨hw, hsyn, hlt, -, -, -⟩
      by_cases hsf : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · rw [hmT] at hgo
        exact hgo ⟨hsf, cold_tx_of_val (cold hw hsyn)⟩
      · have heq : end1 = built.plan.seq := by
          by_contra hne
          rcases endNe.mp hne with p | p
          · exact ht p
          · exact hsf p
        rw [heq] at hlt
        exact Nat.lt_irrefl _ hlt

end Native

end TcpLayerTopEmitSentProbeNative
