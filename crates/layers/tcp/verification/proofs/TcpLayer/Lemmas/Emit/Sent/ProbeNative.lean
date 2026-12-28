import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits

/-! # `Conn::sent` on the marks of a segment sent into a closed window, exactly

`sent_zwp` starts the clock of text sent again and marks a segment that asks for the window
(RFC 9293 section 3.8.6.1). It runs inside `Conn::sent_cold`, which `Conn::sent` reaches from two
places: after a segment with text when a cold bit is set, and after a SYN or FIN without text when
`COLD_TX` is set. Both reach it whenever `COLD_TX` is set, which `ColdMaskSound` gives for a zero
send window past SYN-SENT.

* `sent_probe_seen`: the mark after the send.
* `sent_probe_since`: the clock after the send, with sequence space outstanding. With nothing
  outstanding the empty probe of a closed window starts the clock too (`Conn::sent_probe`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurstSent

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

variable {B E : Type}

/-- The clock of text sent again and the mark of a segment that asked for the window. -/
private def marks (row : conn.Conn B E) : U64 × Bool :=
  (row.incarnation.retrans.probe_since, row.incarnation.retrans.probe_seen)

/-- The marks after `sent_zwp` ran for a segment that ends at `last`. -/
private def zwpMarks (row : conn.Conn B E) (plan : output.Plan) (last : Nat) (now : U64) :
    U64 × Bool :=
  (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
      plan.seq.val < last ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
      row.incarnation.send.una.val < last ∧ TcpEffect.NoResendClock row
    then now else row.incarnation.retrans.probe_since,
   if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
      TcpEffect.AsksWindow row.incarnation.send plan
    then true else row.incarnation.retrans.probe_seen)

/-- `sent_zwp` changes nothing for an open window, for a SYN, or for a segment that takes no
sequence space. -/
private theorem zwpMarks_kept {row : conn.Conn B E} {plan : output.Plan} {last : Nat} {now : U64}
    (kept : row.incarnation.send.window = 0#u64 → (plan.flags &&& arrive.SYN) = 0#u8 →
      ¬ plan.seq.val < last ∧ ¬ TcpEffect.AsksWindow row.incarnation.send plan) :
    zwpMarks row plan last now = marks row :=
  Prod.ext (ite_eq_right fun ⟨closed, noSyn, space, _⟩ => (kept closed noSyn).1 space)
    (ite_eq_right fun ⟨closed, noSyn, asks⟩ => (kept closed noSyn).2 asks)

private theorem zwpMarks_congr {mid row : conn.Conn B E} {plan : output.Plan} {last : Nat} {now : U64}
    (window : mid.incarnation.send.window = row.incarnation.send.window)
    (una : mid.incarnation.send.una = row.incarnation.send.una) (kept : marks mid = marks row)
    (wait : mid.incarnation.retrans.probe_ms = row.incarnation.retrans.probe_ms) :
    zwpMarks mid plan last now = zwpMarks row plan last now := by
  obtain ⟨since, seen⟩ := Prod.mk.inj kept
  have clock : TcpEffect.NoResendClock mid ↔ TcpEffect.NoResendClock row := by
    unfold TcpEffect.NoResendClock; rw [since, wait]
  have asks : TcpEffect.AsksWindow mid.incarnation.send plan ↔ TcpEffect.AsksWindow row.incarnation.send plan := by
    unfold TcpEffect.AsksWindow; rw [una]
  exact Prod.ext (ite_congr (by rw [window, una, propext clock]) (fun _ => rfl) fun _ => since)
    (ite_congr (by rw [window, propext asks]) (fun _ => rfl) fun _ => seen)

section Steps

variable {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {self row mid sent : conn.Conn B E} {plan : output.Plan} {prevMax end1 now : U64}
  {changed changed' : Bool}

private theorem sent_cold_marks
    (cold : row.incarnation.send.window = 0#u64 →
      ¬ (row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
        row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8))
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax end1 now = ok sent) :
    marks sent = zwpMarks row plan end1.val now :=
  Prod.ext (TcpLayerTopTimersEmitSent.sent_cold_probe_since iR iM eR eM _ _ _ _ _ _ cold run)
    (TcpLayerTopTimersEmitSent.sent_cold_probe_seen iR iM eR eM _ _ _ _ _ _ cold run)

/-- With text the text and timer step runs `sent_zwp` for a zero window. -/
private theorem retrans_marks_text (text : 0 < plan.text.val)
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan end1 now changed mid changed')
    (cold : row.incarnation.send.window = 0#u64 → textColdTail row.incarnation.cold_mask) :
    marks mid = zwpMarks row plan end1.val now := by
  have probe (last : conn.Conn B E) (rto : U64) (changed : Bool) :
      marks (TcpEffect.sentArmRow self row last plan end1 now rto changed) = marks last :=
    have kept := TcpEffect.sentArmFields_probe self row last plan end1 now rto changed
    Prod.ext kept.1 kept.2.1
  cases run with
  | skip none =>
    exact Bool.noConfusion (none.symm.trans ((TcpEffect.sentNeedsRetrans_iff _ _ _ _).mpr (.inl text)))
  | empty _ noText _ => exact absurd text noText
  | text_hot _ _ _ hot =>
    exact (probe _ _ _).trans
      (zwpMarks_kept fun closed => absurd hot (bne_iff_ne.mp (cold closed).1)).symm
  | @text_cold _ largest _ _ _ _ _ ran =>
    have marked := sent_cold_marks (row := TcpEffect.sentWithLargest row largest) (fun closed => (cold closed).2) ran
    exact (probe _ _ _).trans marked

/-- Without text the text and timer step keeps the probe fields and the cold mask. -/
private theorem retrans_noText (noText : plan.text = 0#u64)
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan end1 now changed mid changed') :
    marks mid = marks row ∧
      mid.incarnation.retrans.probe_ms = row.incarnation.retrans.probe_ms ∧
      mid.incarnation.cold_mask = row.incarnation.cold_mask := by
  have none : ¬ plan.text > 0#u64 := by rw [noText]; decide
  cases run with
  | skip _ => exact ⟨rfl, rfl, rfl⟩
  | @empty rto _ _ _ =>
    have kept := TcpEffect.sentArmFields_probe self row row plan end1 now rto changed
    exact ⟨Prod.ext kept.1 kept.2.1, kept.2.2.1, rfl⟩
  | text_hot text _ _ _ | text_cold text _ _ _ _ => exact absurd text none

/-- After the two cold steps the marks are those of `sent_zwp`. -/
private theorem steps_marks
    (retrans : TcpEffect.SentRetransRun iR iM eR eM self row plan end1 now changed mid changed')
    (control : TcpEffect.SentSynFinColdRun iR iM eR eM mid plan prevMax end1 now sent)
    (space : end1 ≠ plan.seq ↔ 0 < plan.text.val ∨ TcpEffect.sentSynFin plan ≠ 0#u8)
    (cold : row.incarnation.send.window = 0#u64 → (plan.flags &&& arrive.SYN) = 0#u8 →
      (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (textNoSyn : 0 < plan.text.val → (plan.flags &&& arrive.SYN) = 0#u8) :
    marks sent = zwpMarks row plan end1.val now := by
  by_cases text : 0 < plan.text.val
  · have marked := retrans_marks_text text retrans fun closed =>
      textColdTail_of_tx _ (cold closed (textNoSyn text))
    cases control with
    | skip _ => exact marked
    | cold _ noText _ _ => rw [noText] at text; exact absurd text (by decide)
  · have noText : plan.text = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos text)
    obtain ⟨kept, wait, mask⟩ := retrans_noText noText retrans
    have send : mid.incarnation.send = row.incarnation.send :=
      congrArg (·.incarnation.send) (sent_retrans_frame retrans)
    have same : zwpMarks mid plan end1.val now = zwpMarks row plan end1.val now :=
      zwpMarks_congr (congrArg (·.window) send) (congrArg (·.una) send) kept wait
    cases control with
    | cold _ _ set ran => exact (sent_cold_marks (fun _ clear => set clear.2) ran).trans same
    | skip skipped =>
      refine kept.trans (zwpMarks_kept fun closed noSyn => ?_).symm
      have none : TcpEffect.sentSynFin plan = 0#u8 := by
        rcases skipped with none | some | clear
        · exact none
        · exact absurd noText some
        · rw [mask] at clear; exact absurd clear (cold_tx_of_val (cold closed noSyn))
      refine ⟨fun below => ?_, TcpEffect.not_asksWindow_of_empty noText
        (TcpLayerTopTimersRowEmitResidual.and_fin_of_no_syn_fin none)⟩
      have some : end1 ≠ plan.seq := fun same => Nat.lt_irrefl _ (same ▸ below)
      exact (space.mp some).elim text (· none)

end Steps

variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sent_marks (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (cold : old.incarnation.send.window = 0#u64 → (built.plan.flags &&& arrive.SYN) = 0#u8 →
      (old.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (textNoSyn : 0 < built.plan.text.val → (built.plan.flags &&& arrive.SYN) = 0#u8) :
    sent.incarnation.retrans.probe_seen = (zwpMarks old built.plan (sentEnd built.plan) now).2 ∧
    (old.incarnation.send.una.val < sent.incarnation.send.max.val →
      sent.incarnation.retrans.probe_since =
        (zwpMarks old built.plan (sentEnd built.plan) now).1) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ _ _ _ _ _ _ _ _ _ _ endVal endNe _ _ _ _
    retransRun controlRun tailRun _
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have window5 : self5.incarnation.send.window = old.incarnation.send.window := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have limits5 : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una7 : self7.incarnation.send.una = old.incarnation.send.una := by
    rw [sent_control_frame controlRun, sent_retrans_frame retransRun]
    exact una5
  have marks7 : marks self7 = zwpMarks old built.plan (sentEnd built.plan) now := by
    rw [show sentEnd built.plan = end1.val from endVal.symm]
    exact (steps_marks retransRun controlRun endNe (by rw [window5, mask5]; exact cold) textNoSyn).trans
      (zwpMarks_congr window5 una5 (congrArg (fun r => (r.probe_since, r.probe_seen)) limits5)
        (congrArg (·.probe_ms) limits5))
  rw [← marks7]
  rcases sent_tail_clocks tailRun with limits | ⟨atUna, _, _, probed⟩
  · rw [limits]; exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨(congrArg conn.RetransLimits.probe_seen probed).trans rfl, fun left => ?_⟩
    rw [congrArg (·.incarnation.send) (sent_tail_frame tailRun), atUna, una7] at left
    exact absurd left (Nat.lt_irrefl _)

/-- **`Conn::sent` on the mark of a segment that asked for the window**: set by text or a FIN
at SND.UNA, without a SYN, into a zero send window, and kept otherwise. -/
theorem sent_probe_seen (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (cold : old.incarnation.send.window = 0#u64 → (built.plan.flags &&& arrive.SYN) = 0#u8 →
      (old.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (textNoSyn : 0 < built.plan.text.val → (built.plan.flags &&& arrive.SYN) = 0#u8) :
    sent.incarnation.retrans.probe_seen =
      (if old.incarnation.send.window = 0#u64 ∧ (built.plan.flags &&& arrive.SYN) = 0#u8 ∧
          TcpEffect.AsksWindow old.incarnation.send built.plan
        then true else old.incarnation.retrans.probe_seen) :=
  (sent_marks iR iM eR eM now old sent built run cold textNoSyn).1

/-- **`Conn::sent` on the zero-window probe clock.** With sequence space outstanding after the
send, `COLD_TX` set whenever the send window is zero and the segment has no SYN, and no SYN with
text, the probe clock after the send is `now` exactly when `sent_zwp` starts it: zero send window,
no SYN, sequence space covering SND.UNA (SEG.SEQ <= SND.UNA < end), no clock of text sent again.
Otherwise it is the clock before. -/
theorem sent_probe_since (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (left : old.incarnation.send.una.val < sent.incarnation.send.max.val)
    (cold : old.incarnation.send.window = 0#u64 → (built.plan.flags &&& arrive.SYN) = 0#u8 →
      (old.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (textNoSyn : 0 < built.plan.text.val → (built.plan.flags &&& arrive.SYN) = 0#u8) :
    sent.incarnation.retrans.probe_since =
      (if old.incarnation.send.window = 0#u64 ∧ (built.plan.flags &&& arrive.SYN) = 0#u8 ∧
          built.plan.seq.val < sentEnd built.plan ∧
          built.plan.seq.val ≤ old.incarnation.send.una.val ∧
          old.incarnation.send.una.val < sentEnd built.plan ∧
          TcpEffect.NoResendClock old
        then now else old.incarnation.retrans.probe_since) :=
  (sent_marks iR iM eR eM now old sent built run cold textNoSyn).2 left

end TcpLayerTopEmitSentProbeNative
