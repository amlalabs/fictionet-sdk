import Library
import FictionetLayerTcp

/-! # `Conn::plan`, the one place proofs read it

`plan` is what a pull sends now, chosen by the row's state: an owed ACK in
CLOSED, LISTEN and TIME-WAIT (`plan_ack`); the SYN in SYN-SENT
(`plan_syn`); the SYN-RECEIVED planner (`plan_syn_received`); and in every
other state the open planner (`plan_open`).

`plan_effect` states a run as `PlanRun`, one constructor per arm. It is the only
proof that unfolds `output.Conn.plan`. Build a run with
`(plan_effect …).mpr (.opened state run)`; read one with
`cases (plan_effect …).mp h with | ack … | syn … | synReceived … | opened …`.
For a row whose state is known, `plan_of_ackOnly`, `plan_of_synSent`,
`plan_of_synReceived` and `plan_of_opened` state the call that arm makes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The states `plan` answers with an owed ACK alone. -/
def AckOnly (st : conn.State) : Prop := st = .Closed ∨ st = .Listen ∨ st = .TimeWait

/-- The states `plan` hands to `plan_open`: the synchronized states before TIME-WAIT. -/
def Opened (st : conn.State) : Prop :=
  st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨ st = .CloseWait ∨ st = .Closing ∨
    st = .LastAck

/-- What a run of `plan` answered. -/
inductive PlanRun (self : conn.Conn B E) : output.Planned → Prop
  | ack {o : Option output.Plan} {r : output.Planned} (state : AckOnly self.incarnation.state)
      (ack : output.Conn.plan_ack iR iM eR eM self = ok o)
      (seg : output.segment_or_nothing o = ok r) :
      PlanRun self r
  | syn {o : Option output.Plan} {r : output.Planned} (state : self.incarnation.state = .SynSent)
      (syn : output.Conn.plan_syn iR iM eR eM self arrive.SYN = ok o)
      (seg : output.segment_or_nothing o = ok r) :
      PlanRun self r
  | synReceived {r : output.Planned} (state : self.incarnation.state = .SynReceived)
      (run : output.Conn.plan_syn_received iR iM eR eM self = ok r) :
      PlanRun self r
  | opened {r : output.Planned} (state : Opened self.incarnation.state)
      (run : output.Conn.plan_open iR iM eR eM self = ok r) :
      PlanRun self r

theorem plan_to_run {self : conn.Conn B E} {r : output.Planned}
    (h : output.Conn.plan iR iM eR eM self = ok r) : PlanRun iR iM eR eM self r := by
  unfold output.Conn.plan at h
  cases hst : self.incarnation.state <;> rw [hst] at h <;> simp only at h
  case Closed =>
    obtain ⟨o, ack, seg⟩ := bind_ok_inv h
    exact .ack (Or.inl hst) ack seg
  case Listen =>
    obtain ⟨o, ack, seg⟩ := bind_ok_inv h
    exact .ack (Or.inr (Or.inl hst)) ack seg
  case TimeWait =>
    obtain ⟨o, ack, seg⟩ := bind_ok_inv h
    exact .ack (Or.inr (Or.inr hst)) ack seg
  case SynSent =>
    obtain ⟨o, syn, seg⟩ := bind_ok_inv h
    exact .syn hst syn seg
  case SynReceived => exact .synReceived hst h
  case Established => exact .opened (Or.inl hst) h
  case FinWait1 => exact .opened (Or.inr (Or.inl hst)) h
  case FinWait2 => exact .opened (Or.inr (Or.inr (Or.inl hst))) h
  case CloseWait => exact .opened (Or.inr (Or.inr (Or.inr (Or.inl hst)))) h
  case Closing => exact .opened (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hst))))) h
  case LastAck => exact .opened (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hst))))) h

theorem plan_of_run {self : conn.Conn B E} {r : output.Planned}
    (run : PlanRun iR iM eR eM self r) : output.Conn.plan iR iM eR eM self = ok r := by
  unfold output.Conn.plan
  cases run with
  | ack state ack seg =>
    rcases state with st | st | st <;> simp only [st, ack, seg, bind_ok]
  | syn state syn seg => simp only [state, syn, seg, bind_ok]
  | synReceived state run => simp only [state, run]
  | opened state run =>
    rcases state with st | st | st | st | st | st <;> simp only [st, run]

/-- `plan`, stated once: a run answers `r` exactly when `PlanRun` says so. -/
theorem plan_effect (self : conn.Conn B E) (r : output.Planned) :
    output.Conn.plan iR iM eR eM self = ok r ↔ PlanRun iR iM eR eM self r :=
  ⟨plan_to_run iR iM eR eM, plan_of_run iR iM eR eM⟩

/-! For a row whose state is known, `plan` is the call its arm makes,
failures included. -/

theorem plan_of_ackOnly {self : conn.Conn B E} (state : AckOnly self.incarnation.state) :
    output.Conn.plan iR iM eR eM self =
      (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o) := by
  unfold output.Conn.plan
  rcases state with st | st | st <;> simp only [st]

theorem plan_of_synSent {self : conn.Conn B E} (state : self.incarnation.state = .SynSent) :
    output.Conn.plan iR iM eR eM self =
      (do let o ← output.Conn.plan_syn iR iM eR eM self arrive.SYN; output.segment_or_nothing o) := by
  unfold output.Conn.plan
  simp only [state]

theorem plan_of_synReceived {self : conn.Conn B E} (state : self.incarnation.state = .SynReceived) :
    output.Conn.plan iR iM eR eM self = output.Conn.plan_syn_received iR iM eR eM self := by
  unfold output.Conn.plan
  simp only [state]

theorem plan_of_opened {self : conn.Conn B E} (state : Opened self.incarnation.state) :
    output.Conn.plan iR iM eR eM self = output.Conn.plan_open iR iM eR eM self := by
  unfold output.Conn.plan
  rcases state with st | st | st | st | st | st <;> simp only [st]

/-- `plan` reads how many octets are held to send, and none of them. -/
theorem plan_send_storage (row : conn.Conn B E) (storage : B) :
    output.Conn.plan iR iM eR eM { row with send_buffer := { row.send_buffer with storage } } =
      output.Conn.plan iR iM eR eM row := rfl

end TcpEffect
