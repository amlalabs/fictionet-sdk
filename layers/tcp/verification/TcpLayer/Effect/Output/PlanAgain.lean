module

public import FictionetLayerTcp.Groups.output_Conn_plan_again
public import Library
public import TcpLayer.Effect.Output.FinFits

@[expose] public section

/-! # `Conn::plan_again`, the one place proofs read it

`plan_again` builds a retransmission `output.Plan` at `start` with `text`
octets: sets `PSH` alongside `ACK` when `text > 0`, and adds `FIN` only when
`send.fin` is `.Sent finAt`, `start + text = ok finAt`, and the window has a
place for the FIN there (`finFits`).

`plan_again_effect` states both outcomes as `PlanAgainRun`. This is the only
file that unfolds `output.Conn.plan_again`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Base TCP flags for a retransmitted segment: `ACK | PSH` when `text > 0`, else `ACK`. -/
def planAgainBaseFlags (text : U64) : U8 :=
  if text > 0#u64 then arrive.ACK ||| arrive.PSH else arrive.ACK

/-- TCP flags for a retransmitted segment, adding `FIN` when `fin` is `true`. -/
def planAgainFlags (fin : Bool) (text : U64) : U8 :=
  match fin with
  | false => planAgainBaseFlags text
  | true => planAgainBaseFlags text ||| arrive.FIN

/-- What a run of `plan_again` answers. -/
inductive PlanAgainRun (self : conn.Conn B E) (start text : U64) : output.Plan → Prop
  | not_sent
      (not_sent : ∀ finAt : U64, self.incarnation.send.fin ≠ .Sent finAt) :
      PlanAgainRun self start text
        { seq := start, text := text, flags := planAgainBaseFlags text }
  | sent {finAt endSeq : U64}
      (is_sent : self.incarnation.send.fin = .Sent finAt)
      (end_ok : start + text = ok endSeq) :
      PlanAgainRun self start text
        { seq := start, text := text, flags := planAgainFlags (decide (endSeq = finAt) && finFits self finAt) text }

/-- `PlanAgainRun` is deterministic. -/
theorem PlanAgainRun.det {self : conn.Conn B E} {start text : U64} {r1 r2 : output.Plan}
    (h1 : PlanAgainRun self start text r1) (h2 : PlanAgainRun self start text r2) : r1 = r2 := by
  match h1, h2 with
  | .not_sent .., .not_sent .. => rfl
  | .not_sent (not_sent := hns), .sent (is_sent := hs) ..
  | .sent (is_sent := hs) .., .not_sent (not_sent := hns) =>
    exact absurd hs (hns _)
  | .sent (is_sent := hs1) (end_ok := he1) ..,
    .sent (is_sent := hs2) (end_ok := he2) .. =>
    rw [hs1] at hs2
    cases hs2
    rw [he1, Result.ok.injEq] at he2
    subst he2
    rfl

theorem plan_again_to_run {self : conn.Conn B E} {start text : U64} {out : output.Plan}
    (h : output.Conn.plan_again iR iM eR eM self start text = ok out) :
    PlanAgainRun self start text out := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, hfin, h1⟩ := Library.bind_ok_inv h
  obtain ⟨flags, hflags, h2⟩ := Library.bind_ok_inv h1
  have hbase : flags = planAgainBaseFlags text := by
    have hstep : (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) =
        ok (planAgainBaseFlags text) := by
      by_cases htxt : text > 0#u64 <;> simp [planAgainBaseFlags, htxt]
    rw [hstep, Result.ok.injEq] at hflags
    exact hflags.symm
  subst hbase
  have hout : out = { seq := start, text := text, flags := planAgainFlags fin text } := by
    cases fin with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
      exact h2.symm
    | true =>
      simp only [↓reduceIte, lift, bind_ok, Result.ok.injEq] at h2
      exact h2.symm
  subst hout
  cases hsf : self.incarnation.send.fin with
  | None =>
    rw [hsf] at hfin
    have hfin_eq := (Library.ok_inj hfin).symm
    subst hfin_eq
    exact .not_sent (fun finAt hf => by rw [hsf] at hf; cases hf)
  | Queued =>
    rw [hsf] at hfin
    have hfin_eq := (Library.ok_inj hfin).symm
    subst hfin_eq
    exact .not_sent (fun finAt hf => by rw [hsf] at hf; cases hf)
  | Sent finAt =>
    rw [hsf] at hfin
    obtain ⟨endSeq, hend, hcmp⟩ := Library.bind_ok_inv hfin
    rw [fin_fits_eq, bind_ok] at hcmp
    have hfin_eq := (Library.ok_inj hcmp).symm
    subst hfin_eq
    exact .sent hsf hend

theorem plan_again_of_run {self : conn.Conn B E} {start text : U64} {out : output.Plan}
    (run : PlanAgainRun self start text out) :
    output.Conn.plan_again iR iM eR eM self start text = ok out := by
  unfold output.Conn.plan_again
  have hflags : (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) =
      ok (planAgainBaseFlags text) := by
    by_cases htxt : text > 0#u64 <;> simp [planAgainBaseFlags, htxt]
  match run with
  | .not_sent (not_sent := hns) =>
    cases hsf : self.incarnation.send.fin with
    | None | Queued =>
      simp only [bind_ok, hflags, Bool.false_eq_true, ↓reduceIte]
    | Sent finAt =>
      exact absurd hsf (hns finAt)
  | .sent (finAt := finAt) (endSeq := endSeq) (is_sent := hsf) (end_ok := hend) =>
    rw [hsf]
    simp only [bind_ok, hend, fin_fits_eq, hflags]
    cases decide (endSeq = finAt) && finFits self finAt
    · simp only [Bool.false_eq_true, ↓reduceIte, planAgainFlags]
    · simp only [↓reduceIte, lift, bind_ok, planAgainFlags]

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
