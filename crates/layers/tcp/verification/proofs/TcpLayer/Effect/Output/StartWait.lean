import FictionetLayerTcp.Groups.output_Conn_start_wait
import TcpLayer.Effect.Output.WaitFrom

/-! # `Conn::start_wait`, the one place proofs read it

An arrival that leaves text or the FIN to send, with nothing unacknowledged, starts the persist timer at the
row's clock (`wait_from`), unless the layer below has put the first segment off. `start_wait` always answers, so
its effect is an equation (`start_wait_eq`). This is the only file that unfolds `output.Conn.start_wait`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The timers `start_wait` leaves. -/
def waitTimers (self : conn.Conn B E) : conn.Timers :=
  match self.incarnation.retrans.first_handoff with
  | .None => waitTimersFrom self self.now
  | .Deferred => self.incarnation.timers

/-- The row `start_wait` leaves. It differs from `self` in its timers alone. -/
abbrev waitedRow (self : conn.Conn B E) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with timers := waitTimers self } }

theorem start_wait_eq (self : conn.Conn B E) :
    output.Conn.start_wait iR iM eR eM self = ok (waitedRow self) := by
  unfold output.Conn.start_wait waitedRow waitTimers
  cases handoff : self.incarnation.retrans.first_handoff with
  | None =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    rw [← handoff]
    exact wait_from_eq iR iM eR eM self self.now
  | Deferred =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← handoff]

/-- The effect lemma of `start_wait`. -/
theorem start_wait_effect (self out : conn.Conn B E) :
    output.Conn.start_wait iR iM eR eM self = ok out ↔ out = waitedRow self := by
  rw [start_wait_eq, Result.ok.injEq, eq_comm]

/-- What `start_wait` did to the timers. -/
theorem waitTimers_cases (self : conn.Conn B E) :
    waitTimers self = self.incarnation.timers ∨
      (self.incarnation.send.max = self.incarnation.send.una ∧
        self.incarnation.send.una > self.incarnation.send.iss ∧
        persistFrom self self.now < self.incarnation.timers.persist ∧
        waitTimers self = persistAt self.incarnation.timers (persistFrom self self.now)) := by
  unfold waitTimers
  split
  · exact (waitTimersFrom_cases self self.now).imp_right fun ⟨idle, _, _, synced, _, moved⟩ => ⟨idle, synced, moved⟩
  · exact .inl rfl

/-- After the first segment was put off, `start_wait` keeps the timers. -/
theorem waitTimers_deferred {self : conn.Conn B E} (deferred : self.incarnation.retrans.first_handoff = .Deferred) :
    waitTimers self = self.incarnation.timers := by
  unfold waitTimers
  rw [deferred]

/-- With no text and no FIN to send, `start_wait` leaves the row as it was. -/
theorem waitedRow_idle {self : conn.Conn B E} (text : self.send_buffer.len = 0#usize)
    (fin : finUnsent self = false) : waitedRow self = self := by
  have none_ : unsentOf self = 0#u64 := UScalar.eq_of_val_eq (by
    unfold unsentOf
    rw [text, Library.u64_saturating_sub_val, UScalar.cast_val_eq]
    exact Nat.zero_sub _)
  have still : waitTimersFrom self self.now = self.incarnation.timers := ite_eq_right fun started => by
    have waits := started.2.2.2.2.1
    rw [none_, waitsWith, fin] at waits
    exact absurd waits (by decide)
  unfold waitedRow waitTimers
  rw [still]
  split <;> rfl

end TcpEffect
