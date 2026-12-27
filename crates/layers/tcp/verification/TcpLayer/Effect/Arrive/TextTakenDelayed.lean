import FictionetLayerTcp.Groups.conn_Conn_set_ack
import TcpLayer.Effect.Seq.Constants
import Library
import FictionetLayerTcp.Groups.arrive_Conn_text_taken_delayed

/-! # `Conn::text_taken_delayed`, the one place proofs read it

`Conn::text_taken_delayed self` schedules a delayed ACK after in-order text is
taken when an immediate ACK is not yet owed:

- `near_far`: when `self.now ≥ seq.FAR - 1`, sets `incarnation.ack_owed := true`
  immediately instead of arming a timer past the clock horizon.
- `arm`: when `self.now < seq.FAR - 1` and `incarnation.timers.ack = seq.FAR`,
  computes `at_ ← seq.arm self.now self.settings.ack_delay_ms` and sets the ACK
  timer via `conn.Conn.set_ack self at_`.
- `already_armed`: when `self.now < seq.FAR - 1` and
  `incarnation.timers.ack ≠ seq.FAR`, leaves `self` unchanged.

`text_taken_delayed_effect` states a run as `TextTakenDelayedRun`. This is the
only file that unfolds `arrive.Conn.text_taken_delayed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

private theorem far_sub_one_val :
    (18446744073709551614#u64 : U64).val = seq.FAR.val - 1 := by
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have h1 : (18446744073709551614#u64 : U64).val = 18446744073709551614 := rfl
  omega

private theorem far_sub_one_eq :
    seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by
  rw [Library.sub_iff]
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have h1 : (18446744073709551614#u64 : U64).val = 18446744073709551614 := rfl
  have h2 : (1#u64 : U64).val = 1 := rfl
  omega

private theorem not_ge_far_sub_one {now : U64} (below : now.val < seq.FAR.val - 1) :
    ¬ (now >= 18446744073709551614#u64) := by
  have hlt : now.val < (18446744073709551614#u64 : U64).val := by
    rw [far_sub_one_val]
    exact below
  exact Nat.not_le_of_gt hlt

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.text_taken_delayed` produces. -/
inductive TextTakenDelayedRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Clock is at or past `FAR - 1`: owes an ACK immediately. -/
  | near_far
      (near_far : seq.FAR.val - 1 ≤ self.now.val) :
      TextTakenDelayedRun self
        { self with incarnation := { self.incarnation with ack_owed := true } }
  /-- Clock is below `FAR - 1` and the delayed-ACK timer is disarmed (`FAR`):
  arms the delayed-ACK timer for `self.now + ack_delay_ms`. -/
  | arm {at_ : U64} {out : conn.Conn B E}
      (below : self.now.val < seq.FAR.val - 1)
      (ack_far : self.incarnation.timers.ack = seq.FAR)
      (arm_ok : seq.arm self.now self.settings.ack_delay_ms = ok at_)
      (set_ack_ok : conn.Conn.set_ack iR iM eR eM self at_ = ok out) :
      TextTakenDelayedRun self out
  /-- Clock is below `FAR - 1` and the delayed-ACK timer is already armed:
  leaves `self` unchanged. -/
  | already_armed
      (below : self.now.val < seq.FAR.val - 1)
      (ack_armed : self.incarnation.timers.ack ≠ seq.FAR) :
      TextTakenDelayedRun self self

/-- Forward direction of `text_taken_delayed_effect`. -/
theorem text_taken_delayed_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.text_taken_delayed iR iM eR eM self = ok out) :
    TextTakenDelayedRun iR iM eR eM self out := by
  unfold arrive.Conn.text_taken_delayed at h
  rw [far_sub_one_eq, bind_ok] at h
  by_cases hge : self.now >= 18446744073709551614#u64
  · rw [ite_eq_left hge] at h
    cases Library.ok_inj h
    have hnear : seq.FAR.val - 1 ≤ self.now.val := by
      have hge' : (18446744073709551614#u64 : U64).val ≤ self.now.val := hge
      rw [far_sub_one_val] at hge'
      exact hge'
    exact .near_far hnear
  · rw [ite_eq_right hge] at h
    have hbelow : self.now.val < seq.FAR.val - 1 := by
      have hlt : self.now.val < (18446744073709551614#u64 : U64).val :=
        Nat.lt_of_not_le hge
      rw [far_sub_one_val] at hlt
      exact hlt
    by_cases hack : self.incarnation.timers.ack = seq.FAR
    · rw [ite_eq_left hack] at h
      obtain ⟨at_, harm, hset⟩ := Library.bind_ok_inv h
      exact .arm hbelow hack harm hset
    · rw [ite_eq_right hack] at h
      cases Library.ok_inj h
      exact .already_armed hbelow hack

/-- Backward direction of `text_taken_delayed_effect`. -/
theorem text_taken_delayed_of_run {self out : conn.Conn B E}
    (run : TextTakenDelayedRun iR iM eR eM self out) :
    arrive.Conn.text_taken_delayed iR iM eR eM self = ok out := by
  unfold arrive.Conn.text_taken_delayed
  rw [far_sub_one_eq, bind_ok]
  cases run with
  | near_far near_far =>
    have hge : self.now >= 18446744073709551614#u64 := by
      show (18446744073709551614#u64 : U64).val ≤ self.now.val
      rw [far_sub_one_val]
      exact near_far
    rw [ite_eq_left hge]
  | arm below ack_far arm_ok set_ack_ok =>
    rw [ite_eq_right (not_ge_far_sub_one below), ite_eq_left ack_far, arm_ok, bind_ok, set_ack_ok]
  | already_armed below ack_armed =>
    rw [ite_eq_right (not_ge_far_sub_one below), ite_eq_right ack_armed]

/-- `arrive.Conn.text_taken_delayed` succeeds with `out` iff `TextTakenDelayedRun` holds. -/
theorem text_taken_delayed_effect (self out : conn.Conn B E) :
    arrive.Conn.text_taken_delayed iR iM eR eM self = ok out ↔
      TextTakenDelayedRun iR iM eR eM self out :=
  ⟨text_taken_delayed_to_run iR iM eR eM, text_taken_delayed_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.text_taken_delayed` produces the same connection. -/
theorem TextTakenDelayedRun.det {self out1 out2 : conn.Conn B E}
    (h1 : TextTakenDelayedRun iR iM eR eM self out1)
    (h2 : TextTakenDelayedRun iR iM eR eM self out2) : out1 = out2 :=
  Library.ok_inj ((text_taken_delayed_of_run iR iM eR eM h1).symm.trans
    (text_taken_delayed_of_run iR iM eR eM h2))

/-- When `self.now` is at least `FAR - 1`, `arrive.Conn.text_taken_delayed` owes
an ACK immediately. -/
theorem text_taken_delayed_near_far_eq {self : conn.Conn B E}
    (near_far : seq.FAR.val - 1 ≤ self.now.val) :
    arrive.Conn.text_taken_delayed iR iM eR eM self =
      ok { self with incarnation := { self.incarnation with ack_owed := true } } :=
  text_taken_delayed_of_run iR iM eR eM (.near_far near_far)

/-- When `self.now` is below `FAR - 1` and the delayed-ACK timer is disarmed,
`arrive.Conn.text_taken_delayed` arms it for `self.now + ack_delay_ms`. -/
theorem text_taken_delayed_arm_eq {self out : conn.Conn B E} {at_ : U64}
    (below : self.now.val < seq.FAR.val - 1)
    (ack_far : self.incarnation.timers.ack = seq.FAR)
    (arm_ok : seq.arm self.now self.settings.ack_delay_ms = ok at_)
    (set_ack_ok : conn.Conn.set_ack iR iM eR eM self at_ = ok out) :
    arrive.Conn.text_taken_delayed iR iM eR eM self = ok out :=
  text_taken_delayed_of_run iR iM eR eM (.arm below ack_far arm_ok set_ack_ok)

/-- When `self.now` is below `FAR - 1` and the delayed-ACK timer is already
armed, `arrive.Conn.text_taken_delayed` leaves `self` unchanged. -/
theorem text_taken_delayed_already_armed_eq {self : conn.Conn B E}
    (below : self.now.val < seq.FAR.val - 1)
    (ack_armed : self.incarnation.timers.ack ≠ seq.FAR) :
    arrive.Conn.text_taken_delayed iR iM eR eM self = ok self :=
  text_taken_delayed_of_run iR iM eR eM (.already_armed below ack_armed)

end TcpEffect
