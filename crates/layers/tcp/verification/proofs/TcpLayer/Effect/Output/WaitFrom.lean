import FictionetLayerTcp.Groups.output_Conn_wait_from
import TcpLayer.Effect.Conn.Probe
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Output.Waits
import TcpLayer.Effect.Output.PersistMs

/-! # `Conn::wait_from`, the one place proofs read it

Text or the FIN that waits with nothing unacknowledged has done so from `since`: until a probe is owed or has gone
into the closed window, the persist timer becomes `since` plus `persist_ms` when that is earlier than what it was, and
the wake time is settled. Any other row stays as it was. `wait_from` always answers, so its effect is an equation (`wait_from_eq`). This is the only file
that unfolds `output.Conn.wait_from`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- When the persist timer that started at `since` runs out. -/
abbrev persistFrom (self : conn.Conn B E) (since : U64) : U64 :=
  core.num.U64.saturating_add since (persistMsOf self (rtoMs self))

theorem persistFrom_le (self : conn.Conn B E) (since : U64) :
    (persistFrom self since).val ≤ since.val + (persistMsOf self (rtoMs self)).val :=
  (Library.u64_saturating_add_val _ _).trans_le (Nat.min_le_right _ _)

theorem persistFrom_open {self : conn.Conn B E} (window : self.incarnation.send.window ≠ 0#u64) (since : U64) :
    (persistFrom self since).val ≤ since.val + output.SWS_OVERRIDE_MS.val :=
  (persistFrom_le self since).trans (Nat.add_le_add_left (persistMsOf_open window _) _)

/-- With the window closed that is one RTO after `since`. -/
theorem persistFrom_shut {self : conn.Conn B E} (window : self.incarnation.send.window = 0#u64) (since : U64) :
    persistFrom self since = core.num.U64.saturating_add since (rtoMs self) := by
  simp only [persistFrom, persistMsOf, window, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `timers` with the persist timer at `at_` and the wake time settled. -/
abbrev persistAt (timers : conn.Timers) (at_ : U64) : conn.Timers :=
  { timers with persist := at_, wake := wakeOf { timers with persist := at_ } }

/-- The timers `wait_from` leaves. -/
def waitTimersFrom (self : conn.Conn B E) (since : U64) : conn.Timers :=
  if self.incarnation.send.max = self.incarnation.send.una ∧ self.incarnation.retrans.probe_ms = 0#u64 ∧
      self.incarnation.retrans.probe_owed = .No ∧ self.incarnation.send.una > self.incarnation.send.iss ∧
      waitsWith self (unsentOf self) = true ∧
      persistFrom self since < self.incarnation.timers.persist then
    persistAt self.incarnation.timers (persistFrom self since)
  else self.incarnation.timers

/-- The row `wait_from` leaves. -/
abbrev waitedFrom (self : conn.Conn B E) (since : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with timers := waitTimersFrom self since } }

theorem wait_from_eq (self : conn.Conn B E) (since : U64) :
    output.Conn.wait_from iR iM eR eM self since = ok (waitedFrom self since) := by
  have delay := (persist_ms_effect iR iM eR eM self _).mpr (.mk (rto_ms_eq iR iM eR eM self))
  unfold output.Conn.wait_from waitedFrom waitTimersFrom
  cases owed : self.incarnation.retrans.probe_owed
  · have same : ({ self with incarnation := { self.incarnation with
        retrans := { self.incarnation.retrans with probe_owed := .No } } } : conn.Conn B E) = self := by rw [← owed]
    simp only [same, waits_eq, delay, lift, settle_eq, bind_ok, uncurry_apply_pair, ↓reduceIte, true_and]
    split_ifs <;> first | rfl | tauto | rw [← owed]
  all_goals
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, and_false]
    rw [← owed]
    split_ifs <;> rfl

/-- What `wait_from` did to the timers. -/
theorem waitTimersFrom_cases (self : conn.Conn B E) (since : U64) :
    waitTimersFrom self since = self.incarnation.timers ∨
      (self.incarnation.send.max = self.incarnation.send.una ∧ self.incarnation.retrans.probe_ms = 0#u64 ∧
        self.incarnation.retrans.probe_owed = .No ∧ self.incarnation.send.una > self.incarnation.send.iss ∧
        waitsWith self (unsentOf self) = true ∧
        persistFrom self since < self.incarnation.timers.persist ∧
        waitTimersFrom self since = persistAt self.incarnation.timers (persistFrom self since)) := by
  by_cases started : self.incarnation.send.max = self.incarnation.send.una ∧
      self.incarnation.retrans.probe_ms = 0#u64 ∧
      self.incarnation.retrans.probe_owed = .No ∧ self.incarnation.send.una > self.incarnation.send.iss ∧
      waitsWith self (unsentOf self) = true ∧ persistFrom self since < self.incarnation.timers.persist
  · exact .inr ⟨started.1, started.2.1, started.2.2.1, started.2.2.2.1, started.2.2.2.2.1,
      started.2.2.2.2.2, ite_eq_left started⟩
  · exact .inl (ite_eq_right started)

/-- From `self` to `out` nothing changes but, once our SYN is acknowledged, the persist timer, to an earlier time,
and the wake time, settled. -/
def PersistSooner (self out : conn.Conn B E) : Prop :=
  out = self ∨ ∃ at_, self.incarnation.send.una > self.incarnation.send.iss ∧
    at_ < self.incarnation.timers.persist ∧
    out = { self with incarnation := { self.incarnation with timers := persistAt self.incarnation.timers at_ } }

theorem persistSooner_waitedFrom {self : conn.Conn B E} {since : U64} :
    PersistSooner self (waitedFrom self since) := by
  unfold waitedFrom
  rcases waitTimersFrom_cases self since with same | ⟨-, -, -, past, -, sooner, moved⟩
  · rw [same]; exact .inl rfl
  · rw [moved]; exact .inr ⟨_, past, sooner, rfl⟩

/-- Any reading of the row that does not look at the persist timer or the wake time stays. -/
theorem PersistSooner.keeps {self out : conn.Conn B E} {α : Sort _} (sooner : PersistSooner self out)
    (read : conn.Conn B E → α)
    (blind : ∀ at_, read { self with incarnation := { self.incarnation with
      timers := persistAt self.incarnation.timers at_ } } = read self) : read out = read self := by
  rcases sooner with rfl | ⟨at_, -, -, rfl⟩
  · rfl
  · exact blind at_

end TcpEffect
