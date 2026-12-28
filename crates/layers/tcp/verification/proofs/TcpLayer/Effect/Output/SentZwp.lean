import FictionetLayerTcp.Groups.output_Conn_sent_zwp

/-! # `Conn::sent_zwp`, the one place proofs read it

`sent_zwp` updates a closed window's accounting after a segment is sent:
- When `SYN` is set in `plan.flags`, `self` is returned unchanged.
- Otherwise, `probe_since` is set to `now` when the segment covers `send.una`
  (`endSeq > plan.seq`, `plan.seq ≤ send.una`, `endSeq > send.una`) and no clock runs
  (`probe_since = seq.FAR`) or the clock is that of empty probes (`probe_ms ≠ 0`).
- When the segment has text or a FIN at `send.una` (`AsksWindow`),
  `probe_answered` becomes `.No` and `probe_seen` becomes `true`.

`sent_zwp_eq` states this equation directly as `sentZwpRow`. This is the only
file that unfolds `output.Conn.sent_zwp`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The segment asks for the window as a probe does: text or a FIN at SND.UNA. -/
def AsksWindow (send : conn.Sending) (plan : output.Plan) : Prop :=
  plan.seq = send.una ∧ (plan.text > 0#u64 ∨ (plan.flags &&& arrive.FIN) ≠ 0#u8)

instance (send : conn.Sending) (plan : output.Plan) : Decidable (AsksWindow send plan) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- An empty segment without a FIN does not ask. -/
theorem not_asksWindow_of_empty {send : conn.Sending} {plan : output.Plan}
    (noText : plan.text = 0#u64) (noFin : (plan.flags &&& arrive.FIN) = 0#u8) :
    ¬ AsksWindow send plan := by
  rintro ⟨-, text | fin⟩
  · rw [noText] at text
    exact absurd text (by decide)
  · exact fin noFin

/-- No clock of text sent again runs: it is off, or it is the clock of the empty probes. -/
def NoResendClock (self : conn.Conn B E) : Prop :=
  self.incarnation.retrans.probe_since = seq.FAR ∨ self.incarnation.retrans.probe_ms ≠ 0#u64

instance (self : conn.Conn B E) : Decidable (NoResendClock self) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Updated `probe_since` after `sent_zwp` on a non-SYN segment. -/
def sentZwpProbeSince (self : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) : U64 :=
  if endSeq > plan.seq ∧ plan.seq ≤ self.incarnation.send.una ∧
      endSeq > self.incarnation.send.una ∧
      NoResendClock self
  then now
  else self.incarnation.retrans.probe_since

/-- Updated `probe_answered` after `sent_zwp` on a non-SYN segment. -/
def sentZwpProbeAnswered (self : conn.Conn B E) (plan : output.Plan) : conn.Answered :=
  if AsksWindow self.incarnation.send plan then .No else self.incarnation.probe_answered

/-- Updated `probe_seen` after `sent_zwp` on a non-SYN segment. -/
def sentZwpProbeSeen (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  if AsksWindow self.incarnation.send plan then true else self.incarnation.retrans.probe_seen

/-- The row returned by `sent_zwp`. -/
def sentZwpRow (self : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) :
    conn.Conn B E :=
  if (plan.flags &&& arrive.SYN) ≠ 0#u8 then self
  else
    { self with
      incarnation :=
        { self.incarnation with
          probe_answered := sentZwpProbeAnswered self plan,
          retrans :=
            { self.incarnation.retrans with
              probe_since := sentZwpProbeSince self plan endSeq now,
              probe_seen := sentZwpProbeSeen self plan } } }

/-- The effect lemma of `sent_zwp`, the only proof that unfolds it. -/
theorem sent_zwp_eq (self : conn.Conn B E) (plan : output.Plan)
    (endSeq now : U64) :
    output.Conn.sent_zwp iR iM eR eM self plan endSeq now =
      ok (sentZwpRow self plan endSeq now) := by
  unfold output.Conn.sent_zwp sentZwpRow
  simp only [lift, bind_ok]
  by_cases hsyn : (plan.flags &&& arrive.SYN) = 0#u8
  · simp only [hsyn, bne_self_eq_false, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hps_iff :
        ((((decide (endSeq > plan.seq) && decide (plan.seq ≤ self.incarnation.send.una)) &&
            decide (endSeq > self.incarnation.send.una)) &&
            (decide (self.incarnation.retrans.probe_since = seq.FAR) ||
              (self.incarnation.retrans.probe_ms != 0#u64))) = true) ↔
          (endSeq > plan.seq ∧ plan.seq ≤ self.incarnation.send.una ∧
            endSeq > self.incarnation.send.una ∧
            NoResendClock self) := by
      simp only [NoResendClock, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]
    have hps :
        (if (((decide (endSeq > plan.seq) && decide (plan.seq ≤ self.incarnation.send.una)) &&
              decide (endSeq > self.incarnation.send.una)) &&
              (decide (self.incarnation.retrans.probe_since = seq.FAR) ||
                (self.incarnation.retrans.probe_ms != 0#u64))) = true
          then ok now else ok self.incarnation.retrans.probe_since) =
        ok (sentZwpProbeSince self plan endSeq now) := by
      unfold sentZwpProbeSince
      by_cases h :
          endSeq > plan.seq ∧ plan.seq ≤ self.incarnation.send.una ∧
          endSeq > self.incarnation.send.una ∧ NoResendClock self
      · rw [ite_eq_left (hps_iff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun ht => h (hps_iff.mp ht)), ite_eq_right h]
    have asks_iff : ((decide (plan.seq = self.incarnation.send.una) && (decide (plan.text > 0#u64) ||
        ((plan.flags &&& arrive.FIN) != 0#u8))) = true) ↔
          AsksWindow self.incarnation.send plan := by
      simp only [AsksWindow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    simp only [hps, asks_iff, sentZwpProbeAnswered, sentZwpProbeSeen, bind_ok]
    split <;> rfl
  · simp only [hsyn, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]

/-- `sent_zwp` leaves `self` unchanged when `SYN` is set in `plan.flags`. -/
theorem sent_zwp_syn_eq (self : conn.Conn B E) (plan : output.Plan)
    (endSeq now : U64) (hsyn : (plan.flags &&& arrive.SYN) ≠ 0#u8) :
    output.Conn.sent_zwp iR iM eR eM self plan endSeq now = ok self := by
  rw [sent_zwp_eq, sentZwpRow, ite_eq_left hsyn]

end TcpEffect
