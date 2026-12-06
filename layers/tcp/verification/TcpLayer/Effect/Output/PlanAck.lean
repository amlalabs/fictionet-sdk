import FictionetLayerTcp
import ReceiveBufferProofs

/-! # `Conn::plan_ack`, the one place proofs read it

`plan_ack` plans an owed acknowledgment alone (RFC 9293 section 3.10.7.4):
the bare ACK at SND.MAX (`ackPlan`) when an ACK is owed and the row is past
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
open ReceiveBufferProofs (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The states in which `plan_ack` sends no ACK: CLOSED, LISTEN and SYN-SENT. -/
def BeforeSync (st : conn.State) : Prop := st = .Closed ∨ st = .Listen ∨ st = .SynSent

/-- The bare ACK `plan_ack` plans: at SND.MAX, with no text and the ACK flag alone. Its
fields reduce for `rw` and `simp`, so a reader reads them as the values they are. -/
abbrev ackPlan (self : conn.Conn B E) : output.Plan :=
  { seq := self.incarnation.send.max, text := 0#u64, flags := arrive.ACK }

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
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  -- the state read answers whether the row is before synchronization
  have before : b = true ↔ BeforeSync self.incarnation.state := by
    revert hb; split <;> intro hb <;> cases Result.ok_injective hb <;> simp_all [BeforeSync]
  split at h
  · rename_i go
    cases Result.ok_injective h
    simp only [Bool.and_eq_true] at go
    exact .owed go.1 (fun bs => by have := before.mpr bs; simp_all)
  · rename_i stop
    cases Result.ok_injective h
    exact .quiet (fun owed => before.mp (by cases b <;> simp_all))

theorem plan_ack_of_run {self : conn.Conn B E} {o : Option output.Plan}
    (run : PlanAckRun self o) : output.Conn.plan_ack iR iM eR eM self = ok o := by
  unfold output.Conn.plan_ack
  cases run with
  | owed owed state => split <;> simp_all [BeforeSync, ackPlan]
  | quiet quiet => split <;> simp_all [BeforeSync]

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
