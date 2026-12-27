import FictionetLayerTcp

/-! # `Conn::plan_syn`, the one place proofs read it

`plan_syn` plans the SYN (or SYN,ACK) with the given flags at ISS while
SND.NXT is still ISS (not yet sent, or due again); past ISS it plans what
`plan_ack` plans.

`plan_syn_effect` states a run as `PlanSynRun`, one constructor per outcome. It is
the only proof that unfolds `output.Conn.plan_syn`. Build a run with
`(plan_syn_effect …).mpr (.syn atIss)` and read one with
`cases (plan_syn_effect …).mp h with | syn atIss => … | ack past ack => …`.
`plan_syn_at_iss` and `plan_syn_past` state the call for a row known to be
at ISS or past it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `plan_syn` with `flags` answered: the SYN at ISS while
SND.NXT is ISS, else the answer of `plan_ack`. -/
inductive PlanSynRun (self : conn.Conn B E) (flags : U8) : Option output.Plan → Prop
  | syn (atIss : self.incarnation.send.next = self.incarnation.send.iss) :
      PlanSynRun self flags (some { seq := self.incarnation.send.iss, text := 0#u64, flags })
  | ack {o : Option output.Plan} (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (ack : output.Conn.plan_ack iR iM eR eM self = ok o) :
      PlanSynRun self flags o

/-- `plan_syn`, stated once: a run answers `o` exactly when `PlanSynRun` says so. -/
theorem plan_syn_effect (self : conn.Conn B E) (flags : U8) (o : Option output.Plan) :
    output.Conn.plan_syn iR iM eR eM self flags = ok o ↔ PlanSynRun iR iM eR eM self flags o := by
  unfold output.Conn.plan_syn
  constructor
  · intro h
    split at h
    · rename_i atIss
      cases Result.ok_injective h
      exact .syn atIss
    · rename_i past
      exact .ack past h
  · intro run
    cases run with
    | syn atIss => simp only [atIss, ↓reduceIte]
    | ack past ack => simp only [past, ↓reduceIte]; exact ack

/-- At ISS, `plan_syn` plans the SYN. -/
theorem plan_syn_at_iss {self : conn.Conn B E} (flags : U8)
    (atIss : self.incarnation.send.next = self.incarnation.send.iss) :
    output.Conn.plan_syn iR iM eR eM self flags =
      ok (some { seq := self.incarnation.send.iss, text := 0#u64, flags }) :=
  (plan_syn_effect iR iM eR eM self flags _).mpr (.syn atIss)

/-- Past ISS, `plan_syn` plans what `plan_ack` plans, failures included. -/
theorem plan_syn_past {self : conn.Conn B E} (flags : U8)
    (past : self.incarnation.send.next ≠ self.incarnation.send.iss) :
    output.Conn.plan_syn iR iM eR eM self flags = output.Conn.plan_ack iR iM eR eM self := by
  unfold output.Conn.plan_syn
  simp only [past, ↓reduceIte]

end TcpEffect
