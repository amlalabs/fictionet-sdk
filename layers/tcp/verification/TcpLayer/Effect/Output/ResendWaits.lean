import FictionetLayerTcp.Groups.output_Conn_resend_waits
import Library
import TcpLayer.Effect.Output.EmptySeq

/-! # `Conn::resend_waits`, the one place proofs read it

`resend_waits` decides whether a bare ACK at `emptySeqOf` leaves a pending
retransmission untouched: `false` unless `plan.flags = ACK`, `plan.seq =
emptySeqOf send`, `ack_owed`, and the row is in an open/closing state; then `true`
when in fast recovery with `resend = .First`, `false` when timestamps are off,
and `resend.text > 0` for the segment returned by `plan_resend` when timestamps
are on.

`resend_waits_effect` states all outcomes as `ResendWaitsRun`. This is the only
file that unfolds `output.Conn.resend_waits`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- States where `resend_waits` can answer `true` (synchronized, before TIME-WAIT). -/
def resendWaitsState (st : conn.State) : Bool :=
  match st with
  | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck => true
  | _ => false

/-- Header and state precondition of `resend_waits`. -/
def resendWaitsEligible (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  decide (plan.flags = arrive.ACK) &&
    decide (plan.seq = emptySeqOf self.incarnation.send) &&
    self.incarnation.ack_owed &&
    resendWaitsState self.incarnation.state

/-- Fast-recovery first-resend shortcut in `resend_waits`. -/
def resendWaitsFastFirst (self : conn.Conn B E) : Bool :=
  (match self.incarnation.congestion.recovery with | .Fast => true | _ => false) &&
    (match self.incarnation.resend with | .First => true | _ => false)

/-- Answer of `resend_waits` from the segment planned by `plan_resend`. -/
def resendWaitsPlanned (o : Option output.Plan) : Bool :=
  match o with
  | none => false
  | some r => decide (r.text > 0#u64)

/-- What a run of `resend_waits` answers. -/
inductive ResendWaitsRun (self : conn.Conn B E) (plan : output.Plan) : Bool → Prop
  | ineligible
      (not_elig : resendWaitsEligible self plan = false) :
      ResendWaitsRun self plan false
  | fast_first
      (elig : resendWaitsEligible self plan = true)
      (fast_first : resendWaitsFastFirst self = true) :
      ResendWaitsRun self plan true
  | stamps_off
      (elig : resendWaitsEligible self plan = true)
      (not_ff : resendWaitsFastFirst self = false)
      (off : self.incarnation.agreed.stamps = .Off) :
      ResendWaitsRun self plan false
  | stamps_on {o : Option output.Plan}
      (elig : resendWaitsEligible self plan = true)
      (not_ff : resendWaitsFastFirst self = false)
      (on : self.incarnation.agreed.stamps = .On)
      (plan_ok : output.Conn.plan_resend iR iM eR eM self = ok o) :
      ResendWaitsRun self plan (resendWaitsPlanned o)

/-- `ResendWaitsRun` is deterministic. -/
theorem ResendWaitsRun.det {self : conn.Conn B E} {plan : output.Plan} {r1 r2 : Bool}
    (h1 : ResendWaitsRun iR iM eR eM self plan r1)
    (h2 : ResendWaitsRun iR iM eR eM self plan r2) : r1 = r2 := by
  match h1, h2 with
  | .ineligible .., .ineligible ..
  | .ineligible .., .stamps_off ..
  | .stamps_off .., .ineligible .. => rfl
  | .ineligible (not_elig := hn), .fast_first (elig := he) ..
  | .ineligible (not_elig := hn), .stamps_on (elig := he) ..
  | .fast_first (elig := he) .., .ineligible (not_elig := hn)
  | .stamps_on (elig := he) .., .ineligible (not_elig := hn) =>
    rw [he] at hn; cases hn
  | .fast_first .., .fast_first .. => rfl
  | .fast_first (fast_first := hf) .., .stamps_off (not_ff := hnf) ..
  | .fast_first (fast_first := hf) .., .stamps_on (not_ff := hnf) ..
  | .stamps_off (not_ff := hnf) .., .fast_first (fast_first := hf) ..
  | .stamps_on (not_ff := hnf) .., .fast_first (fast_first := hf) .. =>
    rw [hf] at hnf; cases hnf
  | .stamps_off .., .stamps_off .. => rfl
  | .stamps_off (off := ho) .., .stamps_on (on := hn) ..
  | .stamps_on (on := hn) .., .stamps_off (off := ho) .. =>
    rw [ho] at hn; cases hn
  | .stamps_on (plan_ok := hp1) .., .stamps_on (plan_ok := hp2) .. =>
    rw [hp1, Result.ok.injEq] at hp2; subst hp2; rfl

private def isFastRecovery (r : congestion.Recovery) : Bool :=
  match r with | .Fast => true | _ => false

private def isFirstResend (r : conn.Resend) : Bool :=
  match r with | .First => true | _ => false

private def isStampsOn (s : conn.Stamps) : Bool :=
  match s with | .Off => false | .On => true

private theorem self_eq_four (c : conn.Conn B E) :
    { c with incarnation := { c.incarnation with
      state := c.incarnation.state, resend := c.incarnation.resend,
      agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps },
      congestion := { c.incarnation.congestion with
        recovery := c.incarnation.congestion.recovery } } } = c := rfl

private theorem self_eq_three (c : conn.Conn B E) :
    { c with incarnation := { c.incarnation with
      state := c.incarnation.state,
      agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps },
      congestion := { c.incarnation.congestion with
        recovery := c.incarnation.congestion.recovery } } } = c := rfl

private theorem resend_waits_unfold (self : conn.Conn B E) (plan : output.Plan) :
    output.Conn.resend_waits iR iM eR eM self plan =
      if !resendWaitsEligible self plan then ok false
      else if resendWaitsFastFirst self then ok true
      else match self.incarnation.agreed.stamps with
        | .Off => ok false
        | .On => (do
          let o ← output.Conn.plan_resend iR iM eR eM self
          ok (resendWaitsPlanned o)) := by
  have hff_eq : resendWaitsFastFirst self =
      (isFastRecovery self.incarnation.congestion.recovery &&
        isFirstResend self.incarnation.resend) := by
    unfold resendWaitsFastFirst isFastRecovery isFirstResend
    cases self.incarnation.congestion.recovery <;> cases self.incarnation.resend <;> rfl
  rw [hff_eq]
  unfold output.Conn.resend_waits resendWaitsEligible
  rw [empty_seq_eq, bind_ok]
  by_cases hfl : plan.flags = arrive.ACK
  · by_cases hsq : plan.seq = emptySeqOf self.incarnation.send
    · cases self.incarnation.ack_owed with
      | false => simp [hfl, hsq]
      | true =>
        simp only [bne_eq_false_iff_eq.mpr hfl, bne_eq_false_iff_eq.mpr hsq,
          decide_eq_true hfl, decide_eq_true hsq, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        refine (congrArg (fun r => Aeneas.Std.bind r _)
          (?_ : _ = ok (self.incarnation.state, !resendWaitsState self.incarnation.state))).trans ?_
        · cases self.incarnation.state <;> rfl
        rw [bind_ok]; simp only [uncurry_apply_pair]
        cases resendWaitsState self.incarnation.state with
        | false => simp only [Bool.not_false, ↓reduceIte]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine (congrArg (fun r => Aeneas.Std.bind r _)
            (?_ : _ = ok (self.incarnation.congestion.recovery,
              isFastRecovery self.incarnation.congestion.recovery))).trans ?_
          · cases self.incarnation.congestion.recovery <;> rfl
          rw [bind_ok]; simp only [uncurry_apply_pair]
          cases isFastRecovery self.incarnation.congestion.recovery with
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            refine (congrArg (fun r => Aeneas.Std.bind r _)
              (?_ : _ = ok (self.incarnation.agreed.stamps,
                isStampsOn self.incarnation.agreed.stamps))).trans ?_
            · cases self.incarnation.agreed.stamps <;> rfl
            rw [bind_ok]; simp only [uncurry_apply_pair]; rw [self_eq_three self]
            cases self.incarnation.agreed.stamps with
            | Off => simp only [isStampsOn, Bool.false_eq_true, ↓reduceIte]
            | On =>
              simp only [isStampsOn, ↓reduceIte]
              congr 1
              funext o
              cases o with
              | none => rfl
              | some r => by_cases hgt : r.text > 0#u64 <;> simp [resendWaitsPlanned, hgt]
          | true =>
            simp only [Bool.true_and, ↓reduceIte]
            refine (congrArg (fun r => Aeneas.Std.bind r _)
              (?_ : _ = ok (self.incarnation.resend,
                isFirstResend self.incarnation.resend))).trans ?_
            · cases self.incarnation.resend <;> rfl
            rw [bind_ok]; simp only [uncurry_apply_pair]
            cases isFirstResend self.incarnation.resend with
            | true => simp only [↓reduceIte]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine (congrArg (fun r => Aeneas.Std.bind r _)
                (?_ : _ = ok (self.incarnation.agreed.stamps,
                  isStampsOn self.incarnation.agreed.stamps))).trans ?_
              · cases self.incarnation.agreed.stamps <;> rfl
              rw [bind_ok]; simp only [uncurry_apply_pair]; rw [self_eq_four self]
              cases self.incarnation.agreed.stamps with
              | Off => simp only [isStampsOn, Bool.false_eq_true, ↓reduceIte]
              | On =>
                simp only [isStampsOn, ↓reduceIte]
                congr 1
                funext o
                cases o with
                | none => rfl
                | some r => by_cases hgt : r.text > 0#u64 <;> simp [resendWaitsPlanned, hgt]
    · simp [bne_iff_ne, hfl, hsq]
  · simp [bne_iff_ne, hfl]

theorem resend_waits_to_run {self : conn.Conn B E} {plan : output.Plan} {out : Bool}
    (h : output.Conn.resend_waits iR iM eR eM self plan = ok out) :
    ResendWaitsRun iR iM eR eM self plan out := by
  rw [resend_waits_unfold] at h
  cases helig : resendWaitsEligible self plan with
  | false =>
    rw [helig] at h
    simp only [Bool.not_false, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .ineligible helig
  | true =>
    rw [helig] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hff : resendWaitsFastFirst self with
    | true =>
      rw [hff] at h
      simp only [↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .fast_first helig hff
    | false =>
      rw [hff] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hstmp : self.incarnation.agreed.stamps with
      | Off =>
        rw [hstmp] at h
        dsimp only at h
        have hout := Library.ok_inj h
        subst hout
        exact .stamps_off helig hff hstmp
      | On =>
        rw [hstmp] at h
        dsimp only at h
        obtain ⟨o, ho, hret⟩ := Library.bind_ok_inv h
        have hout := Library.ok_inj hret
        subst hout
        exact .stamps_on helig hff hstmp ho

theorem resend_waits_of_run {self : conn.Conn B E} {plan : output.Plan} {out : Bool}
    (run : ResendWaitsRun iR iM eR eM self plan out) :
    output.Conn.resend_waits iR iM eR eM self plan = ok out := by
  rw [resend_waits_unfold]
  match run with
  | .ineligible (not_elig := hne) =>
    simp only [hne, Bool.not_false, ↓reduceIte]
  | .fast_first (elig := he) (fast_first := hff) =>
    simp only [he, hff, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | .stamps_off (elig := he) (not_ff := hnf) (off := hoff) =>
    simp only [he, hnf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hoff]
  | .stamps_on (elig := he) (not_ff := hnf) (on := hon) (plan_ok := hp) =>
    simp only [he, hnf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hon]
    dsimp only
    rw [hp, bind_ok]

/-- The effect lemma of `resend_waits`, the only proof that unfolds it. -/
theorem resend_waits_effect (self : conn.Conn B E) (plan : output.Plan) (out : Bool) :
    output.Conn.resend_waits iR iM eR eM self plan = ok out ↔
      ResendWaitsRun iR iM eR eM self plan out :=
  ⟨resend_waits_to_run iR iM eR eM, resend_waits_of_run iR iM eR eM⟩

end TcpEffect
