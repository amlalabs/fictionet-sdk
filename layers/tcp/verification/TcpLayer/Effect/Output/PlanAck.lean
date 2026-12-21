import Library
import TcpLayer.Effect.Output.EmptySeq
import FictionetLayerTcp

/-! # `Conn::plan_ack`, the one place proofs read it

`plan_ack` plans an owed acknowledgment alone (RFC 9293 section 3.10.7.4):
the bare ACK at `emptySeqOf` (`ackPlan`) when an ACK is owed and the row is past
CLOSED, LISTEN and SYN-SENT; otherwise nothing.

`plan_ack_effect` states a run as `PlanAckRun`. It is the only proof that
unfolds `output.Conn.plan_ack`. Build a run with
`(plan_ack_effect …).mpr (.owed owed state)`; read one with
`cases (plan_ack_effect …).mp h with | owed owed state => … | quiet quiet => …`.
`plan_ack_some` reads a planned segment as `ackPlan`, and
`plan_ack_before_sync` states that nothing is planned before synchronization.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The states in which `plan_ack` sends no ACK: CLOSED, LISTEN and SYN-SENT. -/
def BeforeSync (st : conn.State) : Prop := st = .Closed ∨ st = .Listen ∨ st = .SynSent

/-- The bare ACK `plan_ack` plans: at `emptySeqOf`, with no text and the ACK flag alone. Its
fields reduce for `rw` and `simp`, so a reader reads them as the values they are. -/
abbrev ackPlan (self : conn.Conn B E) : output.Plan :=
  { seq := emptySeqOf self.incarnation.send, text := 0#u64, flags := arrive.ACK }

/-- What a run of `plan_ack` answered. -/
inductive PlanAckRun (self : conn.Conn B E) : Option output.Plan → Prop
  /-- An ACK is owed and the row is synchronized: the bare ACK. -/
  | owed (owed : self.incarnation.ack_owed = true) (state : ¬ BeforeSync self.incarnation.state) :
      PlanAckRun self (some (ackPlan self))
  /-- No ACK is owed, or the row is not synchronized yet: nothing. -/
  | quiet (quiet : self.incarnation.ack_owed = true → BeforeSync self.incarnation.state) :
      PlanAckRun self none

theorem plan_ack_to_run {self : conn.Conn B E} {o : Option output.Plan}
    (h : output.Conn.plan_ack iR iM eR eM self = ok o) : PlanAckRun self o := by
  unfold output.Conn.plan_ack at h
  cases state : self.incarnation.state <;> cases owed : self.incarnation.ack_owed <;>
    simp [state, owed, empty_seq_eq] at h <;> subst h <;>
    first
      | exact .owed owed (by simp [BeforeSync, state])
      | exact .quiet (by simp [BeforeSync, state, owed])

theorem plan_ack_of_run {self : conn.Conn B E} {o : Option output.Plan}
    (run : PlanAckRun self o) : output.Conn.plan_ack iR iM eR eM self = ok o := by
  unfold output.Conn.plan_ack
  cases run with
  | owed owed state =>
    cases st : self.incarnation.state <;> simp_all [BeforeSync, ackPlan, empty_seq_eq]
  | quiet quiet =>
    cases st : self.incarnation.state <;> cases owed : self.incarnation.ack_owed <;>
      simp_all [BeforeSync]

/-- `plan_ack`, stated once: a run answers `o` exactly when `PlanAckRun` says so. -/
theorem plan_ack_effect (self : conn.Conn B E) (o : Option output.Plan) :
    output.Conn.plan_ack iR iM eR eM self = ok o ↔ PlanAckRun self o :=
  ⟨plan_ack_to_run iR iM eR eM, plan_ack_of_run iR iM eR eM⟩

/-- A segment `plan_ack` plans is the bare ACK. -/
theorem plan_ack_some {self : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_ack iR iM eR eM self = ok (some p)) : p = ackPlan self := by
  cases (plan_ack_effect iR iM eR eM self _).mp h with
  | owed _ _ => rfl

/-- Before synchronization (CLOSED, LISTEN, SYN-SENT) `plan_ack` plans nothing. -/
theorem plan_ack_before_sync {self : conn.Conn B E} (before : BeforeSync self.incarnation.state) :
    output.Conn.plan_ack iR iM eR eM self = ok none :=
  (plan_ack_effect iR iM eR eM self _).mpr (.quiet fun _ => before)

end TcpEffect
