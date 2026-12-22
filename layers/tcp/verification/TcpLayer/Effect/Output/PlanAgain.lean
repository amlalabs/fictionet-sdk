module

public import FictionetLayerTcp.Groups.output_Conn_plan_again
public import Library
public import TcpLayer.Effect.Output.FinFits
public import TcpLayer.Effect.Seq.Max64
import all FictionetLayerTcp.Groups.output_Conn_plan_again

@[expose] public section

/-! # `Conn::plan_again`, the one place proofs read it

`plan_again` builds a retransmission `output.Plan` at `start` with `text`
octets: sets `PSH` alongside `ACK` when `text > 0` and `start + text` reaches
the end of queued text (`planAgainEnd`), and adds `FIN` only when `send.fin` is
`.Sent finAt`, `start + text = ok finAt`, and the window has a place for the FIN
there (`finFits`).

`plan_again_effect` states both outcomes as `PlanAgainRun`. This is the only
file that unfolds `output.Conn.plan_again`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Sequence position past the last queued octet (accounting for SYN before data). -/
abbrev planAgainEnd (self : conn.Conn B E) : U64 :=
  core.num.U64.saturating_add
    (greater self.incarnation.send.una (core.num.U64.saturating_add self.incarnation.send.iss 1#u64))
    (UScalar.cast .U64 self.send_buffer.len)

/-- Base TCP flags for a retransmitted segment: `ACK | PSH` when `text > 0`
reaches the end of queued text, else `ACK`. -/
def planAgainBaseFlags (self : conn.Conn B E) (start text : U64) : U8 :=
  if text > 0#u64 ∧ (planAgainEnd self).val ≤ start.val + text.val
  then arrive.ACK ||| arrive.PSH else arrive.ACK

/-- TCP flags for a retransmitted segment, adding `FIN` when `fin` is `true`. -/
def planAgainFlags (self : conn.Conn B E) (start text : U64) (fin : Bool) : U8 :=
  match fin with
  | false => planAgainBaseFlags self start text
  | true => planAgainBaseFlags self start text ||| arrive.FIN

/-- What a run of `plan_again` answers. -/
inductive PlanAgainRun (self : conn.Conn B E) (start text : U64) : output.Plan → Prop
  | not_sent {endSeq : U64}
      (not_sent : ∀ finAt : U64, self.incarnation.send.fin ≠ .Sent finAt)
      (end_ok : start + text = ok endSeq) :
      PlanAgainRun self start text
        { seq := start, text := text, flags := planAgainBaseFlags self start text }
  | sent {finAt endSeq : U64}
      (is_sent : self.incarnation.send.fin = .Sent finAt)
      (end_ok : start + text = ok endSeq) :
      PlanAgainRun self start text
        { seq := start, text := text,
          flags := planAgainFlags self start text (decide (endSeq = finAt) && finFits self finAt) }

/-- `PlanAgainRun` is deterministic. -/
theorem PlanAgainRun.det {self : conn.Conn B E} {start text : U64} {r1 r2 : output.Plan}
    (h1 : PlanAgainRun self start text r1) (h2 : PlanAgainRun self start text r2) : r1 = r2 := by
  match h1, h2 with
  | .not_sent .., .not_sent .. => rfl
  | .not_sent (not_sent := hns) .., .sent (is_sent := hs) ..
  | .sent (is_sent := hs) .., .not_sent (not_sent := hns) .. =>
    exact absurd hs (hns _)
  | .sent (is_sent := hs1) (end_ok := he1) ..,
    .sent (is_sent := hs2) (end_ok := he2) .. =>
    rw [hs1] at hs2
    cases hs2
    rw [he1, Result.ok.injEq] at he2
    subst he2
    rfl

private theorem again_flags_eq (self : conn.Conn B E) {start text finish : U64}
    (sum : start + text = ok finish) :
    (if (text > 0#u64) && (finish >= planAgainEnd self)
     then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) =
    ok (planAgainBaseFlags self start text) := by
  have edge : finish ≥ planAgainEnd self ↔ (planAgainEnd self).val ≤ finish.val := Iff.rfl
  simp only [planAgainBaseFlags, Bool.and_eq_true, decide_eq_true_eq, ← Library.add_val sum, edge]
  split <;> rfl

theorem plan_again_to_run {self : conn.Conn B E} {start text : U64} {out : output.Plan}
    (h : output.Conn.plan_again iR iM eR eM self start text = ok out) :
    PlanAgainRun self start text out := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, hfin, h1⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok, max64_eq] at h1
  obtain ⟨finish, sum, h2⟩ := Library.bind_ok_inv h1
  rw [again_flags_eq self sum, bind_ok] at h2
  have hout : out = { seq := start, text := text, flags := planAgainFlags self start text fin } := by
    cases fin with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
      exact h2.symm
    | true =>
      simp only [↓reduceIte, Result.ok.injEq] at h2
      exact h2.symm
  subst hout
  cases hsf : self.incarnation.send.fin with
  | None | Queued =>
    rw [hsf] at hfin
    have hfin_eq := (Library.ok_inj hfin).symm
    subst hfin_eq
    exact .not_sent (fun finAt hf => by rw [hsf] at hf; cases hf) sum
  | Sent finAt =>
    rw [hsf] at hfin
    obtain ⟨endSeq, hend, hcmp⟩ := Library.bind_ok_inv hfin
    rw [fin_fits_eq, bind_ok, Result.ok.injEq] at hcmp
    subst hcmp
    exact .sent hsf hend

theorem plan_again_of_run {self : conn.Conn B E} {start text : U64} {out : output.Plan}
    (run : PlanAgainRun self start text out) :
    output.Conn.plan_again iR iM eR eM self start text = ok out := by
  unfold output.Conn.plan_again
  simp only [lift, bind_ok, max64_eq]
  match run with
  | .not_sent (not_sent := hns) (end_ok := sum) =>
    cases hsf : self.incarnation.send.fin with
    | None | Queued =>
      simp only [bind_ok, sum, again_flags_eq self sum, Bool.false_eq_true, ↓reduceIte]
    | Sent finAt =>
      exact absurd hsf (hns finAt)
  | .sent (finAt := finAt) (endSeq := endSeq) (is_sent := hsf) (end_ok := hend) =>
    rw [hsf]
    simp only [bind_ok, hend, fin_fits_eq, again_flags_eq self hend]
    cases decide (endSeq = finAt) && finFits self finAt
    · simp only [Bool.false_eq_true, ↓reduceIte, planAgainFlags]
    · simp only [↓reduceIte, planAgainFlags]

/-- The effect lemma of `plan_again`, the only proof that unfolds it. -/
theorem plan_again_effect (self : conn.Conn B E) (start text : U64) (out : output.Plan) :
    output.Conn.plan_again iR iM eR eM self start text = ok out ↔
      PlanAgainRun self start text out :=
  ⟨plan_again_to_run iR iM eR eM, plan_again_of_run iR iM eR eM⟩

/-- `plan_again` always sets `seq := start` and `text := text`. -/
theorem plan_again_fields {self : conn.Conn B E} {start text : U64} {out : output.Plan}
    (h : output.Conn.plan_again iR iM eR eM self start text = ok out) :
    out.seq = start ∧ out.text = text := by
  match (plan_again_effect iR iM eR eM self start text out).mp h with
  | .not_sent .. => exact ⟨rfl, rfl⟩
  | .sent .. => exact ⟨rfl, rfl⟩

end TcpEffect
