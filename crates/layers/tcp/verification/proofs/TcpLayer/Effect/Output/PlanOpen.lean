import Library
import FictionetLayerTcp
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.SegmentOrNothing

/-! # `Conn::plan_open`, the one place proofs read it

The planner of the synchronized states before TIME-WAIT: the SYN,ACK while
SND.NXT is ISS (through `plan_syn`); else, with a resend owed, what
`plan_owed` plans; else what `plan_no_resend` plans.

`plan_open_effect` states a run as `PlanOpenRun`, one constructor per outcome. It is
the only proof that unfolds `output.Conn.plan_open`. Build a run with
`(plan_open_effect …).mpr (.fresh past noResend run)`; read one with
`cases (plan_open_effect …).mp h with | syn … | owed … | fresh …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `plan_open` answered. -/
inductive PlanOpenRun (self : conn.Conn B E) : output.Planned → Prop
  | syn {o : Option output.Plan} {r : output.Planned}
      (atIss : self.incarnation.send.next = self.incarnation.send.iss)
      (syn : output.Conn.plan_syn iR iM eR eM self (arrive.SYN ||| arrive.ACK) = ok o)
      (seg : output.segment_or_nothing o = ok r) :
      PlanOpenRun self r
  | owed {r : output.Planned} (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (resend : self.incarnation.resend ≠ .No)
      (run : output.Conn.plan_owed iR iM eR eM self = ok r) :
      PlanOpenRun self r
  | pathRetry {plan : output.Plan}
      (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (noResend : self.incarnation.resend = .No)
      (hasRetry : flight.Flight.has_retry self.flight = ok true)
      (retry : output.Conn.plan_path_retry iR iM eR eM self = ok (some plan))
      (notHeld : output.Conn.stamp_held iR iM eR eM self plan = ok false) :
      PlanOpenRun self (.Segment plan)
  | pathRetryAck {plan ack : output.Plan}
      (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (noResend : self.incarnation.resend = .No)
      (hasRetry : flight.Flight.has_retry self.flight = ok true)
      (retry : output.Conn.plan_path_retry iR iM eR eM self = ok (some plan))
      (held : output.Conn.stamp_held iR iM eR eM self plan = ok true)
      (ackOk : output.Conn.plan_ack iR iM eR eM self = ok (some ack)) :
      PlanOpenRun self (.Segment ack)
  | pathRetryHeld {plan : output.Plan}
      (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (noResend : self.incarnation.resend = .No)
      (hasRetry : flight.Flight.has_retry self.flight = ok true)
      (retry : output.Conn.plan_path_retry iR iM eR eM self = ok (some plan))
      (held : output.Conn.stamp_held iR iM eR eM self plan = ok true)
      (ackNone : output.Conn.plan_ack iR iM eR eM self = ok none) :
      PlanOpenRun self .Held
  | fresh {r : output.Planned} (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (noResend : self.incarnation.resend = .No)
      (noPathRetry : flight.Flight.has_retry self.flight = ok false ∨
        (flight.Flight.has_retry self.flight = ok true ∧
          output.Conn.plan_path_retry iR iM eR eM self = ok none))
      (run : output.Conn.plan_no_resend iR iM eR eM self = ok r) :
      PlanOpenRun self r

theorem plan_open_to_run {self : conn.Conn B E} {r : output.Planned}
    (h : output.Conn.plan_open iR iM eR eM self = ok r) : PlanOpenRun iR iM eR eM self r := by
  unfold output.Conn.plan_open at h
  split at h
  · rename_i atIss
    obtain ⟨i, lifted, h⟩ := bind_ok_inv h
    cases Result.ok_injective lifted
    obtain ⟨o, syn, seg⟩ := bind_ok_inv h
    exact .syn atIss syn seg
  · rename_i past
    split at h
    all_goals rename_i read
    · simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      have hself : { self with incarnation := { self.incarnation with resend := conn.Resend.No } } =
          self := by
        cases self with | mk inc => cases inc; simp_all
      rw [hself] at h
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact .fresh past read (Or.inl hb1) h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => exact .fresh past read (Or.inr ⟨hb1, ho⟩) h
        | some plan =>
          obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases Result.ok_injective h
            exact .pathRetry past read hb1 ho hb2
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none =>
              cases Result.ok_injective h
              exact .pathRetryHeld past read hb1 ho hb2 ho1
            | some ack =>
              cases Result.ok_injective h
              exact .pathRetryAck past read hb1 ho hb2 ho1
    · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      have hself : { self with incarnation := { self.incarnation with resend := conn.Resend.First } } =
          self := by
        cases self with | mk inc => cases inc; simp_all
      rw [hself] at h
      exact .owed past (by rw [read]; intro e; cases e) h
    · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      have hself : { self with incarnation := { self.incarnation with resend := conn.Resend.Lost } } =
          self := by
        cases self with | mk inc => cases inc; simp_all
      rw [hself] at h
      exact .owed past (by rw [read]; intro e; cases e) h

theorem plan_open_of_run {self : conn.Conn B E} {r : output.Planned}
    (run : PlanOpenRun iR iM eR eM self r) : output.Conn.plan_open iR iM eR eM self = ok r := by
  unfold output.Conn.plan_open
  have hself : ∀ (rs : conn.Resend), self.incarnation.resend = rs →
      { self with incarnation := { self.incarnation with resend := rs } } = self := by
    intro rs hrs; cases self with | mk inc => cases inc; simp_all
  match run with
  | .syn (atIss := atIss) (syn := syn) (seg := seg) =>
    simp only [atIss, ↓reduceIte, lift, bind_ok, syn, seg]
  | .owed (past := past) (resend := resend) (run := run) =>
    simp only [past, ↓reduceIte]
    split
    all_goals rename_i read
    · exact absurd read resend
    · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hself _ read]; exact run
    · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hself _ read]; exact run
  | .pathRetry (past := past) (noResend := noResend) (hasRetry := hb1)
      (retry := ho) (notHeld := hb2) =>
    simp only [past, ↓reduceIte, noResend, bind_ok, uncurry_apply_pair, hself _ noResend,
      hb1, ho, hb2, Bool.false_eq_true]
  | .pathRetryAck (past := past) (noResend := noResend) (hasRetry := hb1)
      (retry := ho) (held := hb2) (ackOk := ho1) =>
    simp only [past, ↓reduceIte, noResend, bind_ok, uncurry_apply_pair, hself _ noResend,
      hb1, ho, hb2, ho1]
  | .pathRetryHeld (past := past) (noResend := noResend) (hasRetry := hb1)
      (retry := ho) (held := hb2) (ackNone := ho1) =>
    simp only [past, ↓reduceIte, noResend, bind_ok, uncurry_apply_pair, hself _ noResend,
      hb1, ho, hb2, ho1]
  | .fresh (past := past) (noResend := noResend) (noPathRetry := hnp) (run := run) =>
    simp only [past, ↓reduceIte, noResend, bind_ok, uncurry_apply_pair, hself _ noResend]
    rcases hnp with hb1 | ⟨hb1, ho⟩
    · simp only [hb1, bind_ok, Bool.false_eq_true, ↓reduceIte]; exact run
    · simp only [hb1, bind_ok, ↓reduceIte, ho]; exact run

/-- `plan_open`, stated once: a run answers `r` exactly when `PlanOpenRun` says so. -/
theorem plan_open_effect (self : conn.Conn B E) (r : output.Planned) :
    output.Conn.plan_open iR iM eR eM self = ok r ↔ PlanOpenRun iR iM eR eM self r :=
  ⟨plan_open_to_run iR iM eR eM, plan_open_of_run iR iM eR eM⟩

/-- While SND.NXT is ISS, `plan_open` plans the SYN,ACK at ISS. -/
theorem plan_open_at_iss {self : conn.Conn B E}
    (atIss : self.incarnation.send.next = self.incarnation.send.iss) :
    output.Conn.plan_open iR iM eR eM self =
      ok (.Segment { seq := self.incarnation.send.iss, text := 0#u64, flags := arrive.SYN ||| arrive.ACK }) :=
  (plan_open_effect iR iM eR eM self _).mpr
    (.syn atIss (plan_syn_at_iss iR iM eR eM _ atIss)
      (segment_or_nothing_eq _))

end TcpEffect
