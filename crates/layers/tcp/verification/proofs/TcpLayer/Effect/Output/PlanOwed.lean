module

public import FictionetLayerTcp.Groups.output_Conn_data_mss
public import Library
public import FictionetLayerTcp.Groups.output_Conn_plan_owed
public import FictionetLayerTcp.Groups.output_Conn_plan_resend
import all FictionetLayerTcp.Groups.output_Conn_plan_owed

@[expose] public section

/-! # `Conn::plan_owed`, the one place proofs read it

`plan_owed` runs `plan_resend`: if it plans nothing, it falls back to
`plan_no_resend`; if it plans `some p` and `stamp_held` holds, it calls `plan_ack`
and returns `.Segment a` (or `.Held` if `plan_ack` returns nothing); if
`stamp_held` is false, it emits `.Segment p`.

`plan_owed_effect` states all outcomes as `PlanOwedRun`. This is the only file
that unfolds `output.Conn.plan_owed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `plan_owed` answers. -/
inductive PlanOwedRun (self : conn.Conn B E) : output.Planned → Prop
  /-- `plan_resend` returned `none`: fall back to `plan_no_resend`. -/
  | none {out : output.Planned}
      (resend_none : output.Conn.plan_resend iR iM eR eM self = ok none)
      (new_ok : output.Conn.plan_no_resend iR iM eR eM self = ok out) :
      PlanOwedRun self out
  /-- `plan_resend` returned `some p` and timestamps do not hold it: emit `p`. -/
  | direct {p : output.Plan}
      (resend_some : output.Conn.plan_resend iR iM eR eM self = ok (some p))
      (held_false : output.Conn.stamp_held iR iM eR eM self p = ok false) :
      PlanOwedRun self (.Segment p)
  /-- `plan_resend` returned `some p`, held by timestamps, and no ACK is owed: `Held`. -/
  | held {p : output.Plan}
      (resend_some : output.Conn.plan_resend iR iM eR eM self = ok (some p))
      (held_true : output.Conn.stamp_held iR iM eR eM self p = ok true)
      (ack_none : output.Conn.plan_ack iR iM eR eM self = ok none) :
      PlanOwedRun self .Held
  /-- `plan_resend` returned `some p`, held by timestamps, and an ACK `a` is owed: emit `a`. -/
  | held_ack {p a : output.Plan}
      (resend_some : output.Conn.plan_resend iR iM eR eM self = ok (some p))
      (held_true : output.Conn.stamp_held iR iM eR eM self p = ok true)
      (ack_some : output.Conn.plan_ack iR iM eR eM self = ok (some a)) :
      PlanOwedRun self (.Segment a)

/-- `PlanOwedRun` is deterministic. -/
theorem PlanOwedRun.det {self : conn.Conn B E} {r1 r2 : output.Planned}
    (h1 : PlanOwedRun iR iM eR eM self r1)
    (h2 : PlanOwedRun iR iM eR eM self r2) : r1 = r2 := by
  match h1, h2 with
  | .none (new_ok := hn1) .., .none (new_ok := hn2) .. =>
    rw [hn1, Result.ok.injEq] at hn2
    exact hn2
  | .none (resend_none := hr1) .., .direct (resend_some := hr2) ..
  | .none (resend_none := hr1) .., .held (resend_some := hr2) ..
  | .none (resend_none := hr1) .., .held_ack (resend_some := hr2) ..
  | .direct (resend_some := hr2) .., .none (resend_none := hr1) ..
  | .held (resend_some := hr2) .., .none (resend_none := hr1) ..
  | .held_ack (resend_some := hr2) .., .none (resend_none := hr1) .. =>
    rw [hr1, Result.ok.injEq] at hr2
    cases hr2
  | .direct (resend_some := hr1) .., .direct (resend_some := hr2) .. =>
    rw [hr1, Result.ok.injEq, Option.some.injEq] at hr2
    subst hr2
    rfl
  | .direct (resend_some := hr1) (held_false := hf) ..,
    .held (resend_some := hr2) (held_true := ht) ..
  | .direct (resend_some := hr1) (held_false := hf) ..,
    .held_ack (resend_some := hr2) (held_true := ht) ..
  | .held (resend_some := hr2) (held_true := ht) ..,
    .direct (resend_some := hr1) (held_false := hf) ..
  | .held_ack (resend_some := hr2) (held_true := ht) ..,
    .direct (resend_some := hr1) (held_false := hf) .. =>
    rw [hr1, Result.ok.injEq, Option.some.injEq] at hr2
    subst hr2
    rw [hf, Result.ok.injEq] at ht
    cases ht
  | .held .., .held .. => rfl
  | .held (ack_none := ha1) .., .held_ack (ack_some := ha2) ..
  | .held_ack (ack_some := ha2) .., .held (ack_none := ha1) .. =>
    rw [ha1, Result.ok.injEq] at ha2
    cases ha2
  | .held_ack (ack_some := ha1) .., .held_ack (ack_some := ha2) .. =>
    rw [ha1, Result.ok.injEq, Option.some.injEq] at ha2
    subst ha2
    rfl

theorem plan_owed_to_run {self : conn.Conn B E} {out : output.Planned}
    (h : output.Conn.plan_owed iR iM eR eM self = ok out) :
    PlanOwedRun iR iM eR eM self out := by
  unfold output.Conn.plan_owed at h
  obtain ⟨o, ho, h1⟩ := bind_ok_inv h
  cases o with
  | none => exact .none ho h1
  | some p =>
    obtain ⟨b, hb, h2⟩ := bind_ok_inv h1
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      have hout := ok_inj h2
      subst hout
      exact .direct ho hb
    | true =>
      simp only [↓reduceIte] at h2
      obtain ⟨o1, ho1, h3⟩ := bind_ok_inv h2
      cases o1 with
      | none =>
        have hout := ok_inj h3
        subst hout
        exact .held ho hb ho1
      | some a =>
        have hout := ok_inj h3
        subst hout
        exact .held_ack ho hb ho1

theorem plan_owed_of_run {self : conn.Conn B E} {out : output.Planned}
    (run : PlanOwedRun iR iM eR eM self out) :
    output.Conn.plan_owed iR iM eR eM self = ok out := by
  unfold output.Conn.plan_owed
  match run with
  | .none (resend_none := ho) (new_ok := hn) =>
    rw [ho, bind_ok]
    exact hn
  | .direct (resend_some := ho) (held_false := hf) =>
    rw [ho, bind_ok]
    split
    · rename_i heq; cases heq
    · rename_i p' heq; cases heq
      rw [hf, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
  | .held (resend_some := ho) (held_true := ht) (ack_none := ha) =>
    rw [ho, bind_ok]
    split
    · rename_i heq; cases heq
    · rename_i p' heq; cases heq
      rw [ht, bind_ok]
      simp only [↓reduceIte, ha, bind_ok]
  | .held_ack (resend_some := ho) (held_true := ht) (ack_some := ha) =>
    rw [ho, bind_ok]
    split
    · rename_i heq; cases heq
    · rename_i p' heq; cases heq
      rw [ht, bind_ok]
      simp only [↓reduceIte, ha, bind_ok]

/-- When `plan_resend` plans nothing, `plan_owed` delegates directly to `plan_no_resend`. -/
theorem plan_owed_of_resend_none {self : conn.Conn B E}
    (hres : output.Conn.plan_resend iR iM eR eM self = ok none) :
    output.Conn.plan_owed iR iM eR eM self = output.Conn.plan_no_resend iR iM eR eM self := by
  unfold output.Conn.plan_owed
  rw [hres, bind_ok]

/-- The effect lemma of `plan_owed`, the only proof that unfolds it. -/
theorem plan_owed_effect (self : conn.Conn B E) (out : output.Planned) :
    output.Conn.plan_owed iR iM eR eM self = ok out ↔ PlanOwedRun iR iM eR eM self out :=
  ⟨plan_owed_to_run iR iM eR eM, plan_owed_of_run iR iM eR eM⟩

end TcpEffect
