import FictionetLayerTcp
import ReceiveBufferProofs
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.SegmentOrNothing

/-! # `Conn::plan_open`, the one place proofs read it

The planner of the synchronized states before TIME-WAIT: the SYN,ACK while
SND.NXT is ISS (through `plan_syn`); else, with a resend owed, what
`plan_owed` plans; else what `plan_new` plans.

`plan_open_effect` states a run as `PlanOpenRun`, one constructor per outcome. It is
the only proof that unfolds `output.Conn.plan_open`. Build a run with
`(plan_open_effect …).mpr (.fresh past noResend run)`; read one with
`cases (plan_open_effect …).mp h with | syn … | owed … | fresh …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open ReceiveBufferProofs (bind_ok_inv)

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
  | fresh {r : output.Planned} (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (noResend : self.incarnation.resend = .No)
      (run : output.Conn.plan_new iR iM eR eM self = ok r) :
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
    -- the resend state read: the row is rebuilt with the state it read
    split at h
    all_goals rename_i read
    · rw [← read, bind_ok] at h; exact .fresh past read h
    · rw [← read, bind_ok] at h; exact .owed past (by rw [read]; intro e; cases e) h
    · rw [← read, bind_ok] at h; exact .owed past (by rw [read]; intro e; cases e) h

theorem plan_open_of_run {self : conn.Conn B E} {r : output.Planned}
    (run : PlanOpenRun iR iM eR eM self r) : output.Conn.plan_open iR iM eR eM self = ok r := by
  unfold output.Conn.plan_open
  cases run with
  | syn atIss syn seg => simp only [atIss, ↓reduceIte, lift, bind_ok, syn, seg]
  | owed past resend run =>
    simp only [past, ↓reduceIte]
    split
    all_goals rename_i read
    · exact absurd read resend
    · rw [← read, bind_ok]; exact run
    · rw [← read, bind_ok]; exact run
  | fresh past noResend run =>
    simp only [past, ↓reduceIte]
    split
    all_goals rename_i read
    · rw [← read, bind_ok]; exact run
    · rw [noResend] at read; cases read
    · rw [noResend] at read; cases read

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
