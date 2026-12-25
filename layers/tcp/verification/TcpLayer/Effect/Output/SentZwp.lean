import FictionetLayerTcp.Groups.output_Conn_sent_zwp

/-! # `Conn::sent_zwp`, the one place proofs read it

`sent_zwp` updates zero-window probe accounting after a segment is sent:
- When `SYN` is set in `plan.flags`, `self` is returned unchanged.
- Otherwise, `probe_since` is set to `now` when the segment covers `send.una`
  (`endSeq > plan.seq`, `plan.seq ≤ send.una`, `endSeq > send.una`) and
  `probe_since = seq.FAR`.
- When `plan.text = 1` at `send.una`, `probe_answered` becomes `.No` and `probe_seen` becomes
  `true`.
- When `prevMax = send.una`, `plan.seq = prevMax`, `plan.text = 1`, and `FIN`
  is clear in `plan.flags`, `probe_at` becomes `prevMax`.

`sent_zwp_eq` states this equation directly as `sentZwpRow`. This is the only
file that unfolds `output.Conn.sent_zwp`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The text of a zero-window probe (RFC 9293 section 3.8.6.1): one octet at SND.UNA. -/
def ProbeText (send : conn.Sending) (plan : output.Plan) : Prop :=
  plan.text = 1#u64 ∧ plan.seq = send.una

instance (send : conn.Sending) (plan : output.Plan) : Decidable (ProbeText send plan) :=
  inferInstanceAs (Decidable (plan.text = 1#u64 ∧ plan.seq = send.una))

theorem not_probeText_of_no_text {send : conn.Sending} {plan : output.Plan}
    (noText : plan.text = 0#u64) : ¬ ProbeText send plan := fun probe => by
  have one := noText.symm.trans probe.1
  cases one

/-- Updated `probe_since` after `sent_zwp` on a non-SYN segment. -/
def sentZwpProbeSince (self : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) : U64 :=
  if endSeq > plan.seq ∧ plan.seq ≤ self.incarnation.send.una ∧
      endSeq > self.incarnation.send.una ∧ self.incarnation.retrans.probe_since = seq.FAR
  then now
  else self.incarnation.retrans.probe_since

/-- Updated `probe_answered` after `sent_zwp` on a non-SYN segment. -/
def sentZwpProbeAnswered (self : conn.Conn B E) (plan : output.Plan) : conn.Answered :=
  if ProbeText self.incarnation.send plan then .No else self.incarnation.probe_answered

/-- Updated `probe_seen` after `sent_zwp` on a non-SYN segment. -/
def sentZwpProbeSeen (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  if ProbeText self.incarnation.send plan then true else self.incarnation.retrans.probe_seen

/-- Updated `probe_at` after `sent_zwp` on a non-SYN segment. -/
def sentZwpProbeAt (self : conn.Conn B E) (plan : output.Plan) (prevMax : U64) : U64 :=
  if prevMax = self.incarnation.send.una ∧ plan.seq = prevMax ∧ plan.text = 1#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8
  then prevMax
  else self.incarnation.retrans.probe_at

/-- The row returned by `sent_zwp`. -/
def sentZwpRow (self : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64) :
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
              probe_seen := sentZwpProbeSeen self plan,
              probe_at := sentZwpProbeAt self plan prevMax } } }

/-- The effect lemma of `sent_zwp`, the only proof that unfolds it. -/
theorem sent_zwp_eq (self : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) :
    output.Conn.sent_zwp iR iM eR eM self plan prevMax endSeq now =
      ok (sentZwpRow self plan prevMax endSeq now) := by
  unfold output.Conn.sent_zwp sentZwpRow
  simp only [lift, bind_ok]
  by_cases hsyn : (plan.flags &&& arrive.SYN) = 0#u8
  · simp only [hsyn, bne_self_eq_false, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hps_iff :
        ((((decide (endSeq > plan.seq) && decide (plan.seq ≤ self.incarnation.send.una)) &&
            decide (endSeq > self.incarnation.send.una)) &&
            decide (self.incarnation.retrans.probe_since = seq.FAR)) = true) ↔
          (endSeq > plan.seq ∧ plan.seq ≤ self.incarnation.send.una ∧
            endSeq > self.incarnation.send.una ∧
            self.incarnation.retrans.probe_since = seq.FAR) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    have hps :
        (if (((decide (endSeq > plan.seq) && decide (plan.seq ≤ self.incarnation.send.una)) &&
              decide (endSeq > self.incarnation.send.una)) &&
              decide (self.incarnation.retrans.probe_since = seq.FAR)) = true
          then ok now else ok self.incarnation.retrans.probe_since) =
        ok (sentZwpProbeSince self plan endSeq now) := by
      unfold sentZwpProbeSince
      by_cases h :
          endSeq > plan.seq ∧ plan.seq ≤ self.incarnation.send.una ∧
          endSeq > self.incarnation.send.una ∧ self.incarnation.retrans.probe_since = seq.FAR
      · rw [ite_eq_left (hps_iff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun ht => h (hps_iff.mp ht)), ite_eq_right h]
    have hflags :
        (if (decide (plan.text = 1#u64) && decide (plan.seq = self.incarnation.send.una)) = true then
          ok (conn.Answered.No, true)
          else ok (self.incarnation.probe_answered, self.incarnation.retrans.probe_seen)) =
        ok (sentZwpProbeAnswered self plan, sentZwpProbeSeen self plan) := by
      unfold sentZwpProbeAnswered sentZwpProbeSeen ProbeText
      by_cases one : plan.text = 1#u64 <;> by_cases first : plan.seq = self.incarnation.send.una <;>
        simp only [one, first, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_eq_true,
          and_true, and_false, ↓reduceIte]
    simp only [hps, hflags, bind_ok, uncurry_apply_pair]
    have hpat_iff :
        ((((decide (prevMax = self.incarnation.send.una) && decide (plan.seq = prevMax)) &&
            decide (plan.text = 1#u64)) &&
            decide ((plan.flags &&& arrive.FIN) = 0#u8)) = true) ↔
          (prevMax = self.incarnation.send.una ∧ plan.seq = prevMax ∧
            plan.text = 1#u64 ∧ (plan.flags &&& arrive.FIN) = 0#u8) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    unfold sentZwpProbeAt
    by_cases hpat :
        prevMax = self.incarnation.send.una ∧ plan.seq = prevMax ∧
        plan.text = 1#u64 ∧ (plan.flags &&& arrive.FIN) = 0#u8
    · rw [ite_eq_left (hpat_iff.mpr hpat), ite_eq_left hpat]
    · rw [ite_eq_right (fun ht => hpat (hpat_iff.mp ht)), ite_eq_right hpat]
  · simp only [hsyn, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]

/-- `sent_zwp` leaves `self` unchanged when `SYN` is set in `plan.flags`. -/
theorem sent_zwp_syn_eq (self : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) (hsyn : (plan.flags &&& arrive.SYN) ≠ 0#u8) :
    output.Conn.sent_zwp iR iM eR eM self plan prevMax endSeq now = ok self := by
  rw [sent_zwp_eq, sentZwpRow, ite_eq_left hsyn]

end TcpEffect
