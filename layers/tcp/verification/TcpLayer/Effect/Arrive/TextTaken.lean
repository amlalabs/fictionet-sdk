import FictionetLayerTcp.Groups.conn_Conn_set_ack
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Seq.Arm
import TcpLayer.Effect.Seq.Constants
import Library
import FictionetLayerTcp.Groups.arrive_Conn_text_taken
import FictionetLayerTcp.Groups.arrive_Conn_text_taken_delayed

/-! # `Conn::text_taken`, the one place proofs read it

`Conn::text_taken self` increments `incarnation.recv.unacknowledged` with
saturating addition by `1`, then decides whether to owe an ACK immediately or
arm the delayed-ACK timer:

- When `settings.ack_delay_ms = 0`, the updated `recv.unacknowledged` reaches at
  least `2`, or `self.now` is at least `FAR - 1`, sets `ack_owed := true`.
- Otherwise, when `timers.ack = FAR`, arms `timers.ack` via `seq::arm` (clamped
  to at most `FAR - 1`) and settles `timers.wake` via `Conn::set_ack`.
- Otherwise, leaves `ack_owed` and `timers` unchanged.

`text_taken_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.text_taken`, `arrive.Conn.text_taken_delayed`, or
`conn.Conn.set_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Updated `recv.unacknowledged` after taking one segment of text: saturating
increment by `1`. -/
def textTakenUnacked (self : conn.Conn B E) : U8 :=
  core.num.U8.saturating_add self.incarnation.recv.unacknowledged 1#u8

/-- Deadline `seq::arm` picks for `base` and `delay`: `saturating_add base
delay`, clamped to `FAR - 1` when that saturates to `FAR`. -/
def textTakenArm (base delay : U64) : U64 :=
  armAt base delay

/-- `Timers` record after setting the delayed-ACK timer to `at` and settling
`wake`. -/
def textTakenTimers (timers : conn.Timers) («at» : U64) : conn.Timers :=
  let t := { timers with ack := «at» }
  { t with wake := wakeOf t }

/-- Connection produced by `arrive.Conn.text_taken`. -/
def textTaken (self : conn.Conn B E) : conn.Conn B E :=
  let unacked := textTakenUnacked self
  if ((self.settings.ack_delay_ms = 0#u64) || (unacked >= 2#u8)) ||
      (self.now >= 18446744073709551614#u64) then
    { self with
      incarnation :=
        { self.incarnation with
          ack_owed := true,
          recv := { self.incarnation.recv with unacknowledged := unacked } } }
  else if self.incarnation.timers.ack = seq.FAR then
    { self with
      incarnation :=
        { self.incarnation with
          timers := textTakenTimers self.incarnation.timers
            (textTakenArm self.now self.settings.ack_delay_ms),
          recv := { self.incarnation.recv with unacknowledged := unacked } } }
  else
    { self with
      incarnation :=
        { self.incarnation with
          recv := { self.incarnation.recv with unacknowledged := unacked } } }

private theorem far_sub_one_eq : seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by
  rw [Library.sub_iff, seq.FAR_val]
  rfl

private theorem set_ack_eq (self : conn.Conn B E) («at» : U64) :
    conn.Conn.set_ack iR iM eR eM self «at» =
      ok { self with
        incarnation :=
          { self.incarnation with
            timers :=
              let t := { self.incarnation.timers with ack := «at» }
              { t with wake := wakeOf t } } } := by
  unfold conn.Conn.set_ack
  rw [settle_eq, bind_ok]

/-- The effect lemma of `Conn::text_taken`, the only proof that unfolds
`arrive.Conn.text_taken`, `arrive.Conn.text_taken_delayed`, or
`conn.Conn.set_ack`. -/
theorem text_taken_eq (self : conn.Conn B E) :
    arrive.Conn.text_taken iR iM eR eM self = ok (textTaken self) := by
  unfold arrive.Conn.text_taken textTaken textTakenUnacked textTakenArm
  simp only [lift, bind_ok]
  set unacked := core.num.U8.saturating_add self.incarnation.recv.unacknowledged 1#u8
  by_cases himm : ((self.settings.ack_delay_ms = 0#u64) || (unacked >= 2#u8)) = true
  · simp only [himm, Bool.true_or, ↓reduceIte]
  · have himmF : ((self.settings.ack_delay_ms = 0#u64) || (unacked >= 2#u8)) = false :=
      Bool.eq_false_iff.mpr himm
    simp only [himmF, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
    unfold arrive.Conn.text_taken_delayed
    rw [far_sub_one_eq, bind_ok]
    dsimp only
    by_cases hnow : self.now >= 18446744073709551614#u64
    · simp only [hnow, ↓reduceIte]
      try rfl
    · simp only [hnow, ↓reduceIte]
      by_cases hack : self.incarnation.timers.ack = seq.FAR
      · simp only [hack, ↓reduceIte, arm_eq, bind_ok, set_ack_eq, textTakenTimers]
        try rfl
      · simp only [hack, ↓reduceIte]
        try rfl

private theorem textTaken_delayed_cond_false {self : conn.Conn B E}
    (delay_pos : self.settings.ack_delay_ms ≠ 0#u64)
    (first : (textTakenUnacked self).val < 2)
    (below_far : self.now.val < seq.FAR.val - 1) :
    (((self.settings.ack_delay_ms = 0#u64) || (textTakenUnacked self >= 2#u8)) ||
      (self.now >= 18446744073709551614#u64)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hm1 : (18446744073709551614#u64 : U64).val = 18446744073709551614 := rfl
  have h2 : (2#u8 : U8).val = 2 := rfl
  rcases h with (h0 | hge) | hnow
  · exact delay_pos h0
  · have : (2#u8 : U8).val ≤ (textTakenUnacked self).val := hge
    omega
  · have : (18446744073709551614#u64 : U64).val ≤ self.now.val := hnow
    omega

/-- When `ack_delay_ms = 0`, `unacknowledged` reaches at least `2`, or `now` is
at least `FAR - 1`, `Conn::text_taken` owes an ACK immediately and increments
`recv.unacknowledged`. -/
theorem text_taken_immediate_eq {self : conn.Conn B E}
    (imm : self.settings.ack_delay_ms = 0#u64 ∨
      2 ≤ (textTakenUnacked self).val ∨
      seq.FAR.val - 1 ≤ self.now.val) :
    arrive.Conn.text_taken iR iM eR eM self =
      ok { self with
        incarnation :=
          { self.incarnation with
            ack_owed := true,
            recv := { self.incarnation.recv with unacknowledged := textTakenUnacked self } } } := by
  rw [text_taken_eq]
  unfold textTaken
  dsimp only
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hm1 : (18446744073709551614#u64 : U64).val = 18446744073709551614 := rfl
  have h2 : (2#u8 : U8).val = 2 := rfl
  have hcond :
      (((self.settings.ack_delay_ms = 0#u64) || (textTakenUnacked self >= 2#u8)) ||
        (self.now >= 18446744073709551614#u64)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases imm with h0 | hge | hnow
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (show (2#u8 : U8).val ≤ (textTakenUnacked self).val by omega))
    · exact Or.inr (show (18446744073709551614#u64 : U64).val ≤ self.now.val by omega)
  simp only [hcond, ↓reduceIte]

/-- When delayed ACKs are active (`ack_delay_ms ≠ 0`, `unacknowledged < 2`,
`now < FAR - 1`) and no delayed-ACK timer is armed, `Conn::text_taken` arms
`timers.ack` via `seq::arm`, settles `timers.wake`, and increments
`recv.unacknowledged`. -/
theorem text_taken_arm_eq {self : conn.Conn B E}
    (delay_pos : self.settings.ack_delay_ms ≠ 0#u64)
    (first : (textTakenUnacked self).val < 2)
    (below_far : self.now.val < seq.FAR.val - 1)
    (disarmed : self.incarnation.timers.ack = seq.FAR) :
    arrive.Conn.text_taken iR iM eR eM self =
      ok { self with
        incarnation :=
          { self.incarnation with
            timers := textTakenTimers self.incarnation.timers
              (textTakenArm self.now self.settings.ack_delay_ms),
            recv := { self.incarnation.recv with unacknowledged := textTakenUnacked self } } } := by
  rw [text_taken_eq]
  unfold textTaken
  dsimp only
  simp only [textTaken_delayed_cond_false delay_pos first below_far,
    Bool.false_eq_true, ↓reduceIte, disarmed]

/-- When delayed ACKs are active (`ack_delay_ms ≠ 0`, `unacknowledged < 2`,
`now < FAR - 1`) and a delayed-ACK timer is already armed, `Conn::text_taken`
only increments `recv.unacknowledged`. -/
theorem text_taken_keep_timer_eq {self : conn.Conn B E}
    (delay_pos : self.settings.ack_delay_ms ≠ 0#u64)
    (first : (textTakenUnacked self).val < 2)
    (below_far : self.now.val < seq.FAR.val - 1)
    (armed : self.incarnation.timers.ack ≠ seq.FAR) :
    arrive.Conn.text_taken iR iM eR eM self =
      ok { self with
        incarnation :=
          { self.incarnation with
            recv := { self.incarnation.recv with unacknowledged := textTakenUnacked self } } } := by
  rw [text_taken_eq]
  unfold textTaken
  dsimp only
  simp only [textTaken_delayed_cond_false delay_pos first below_far,
    Bool.false_eq_true, ↓reduceIte, armed]

/-- `textTaken` changes only `incarnation.ack_owed`, `incarnation.timers`, and
`incarnation.recv.unacknowledged`. -/
theorem textTaken_frame (self : conn.Conn B E) :
    textTaken self =
      { self with
        incarnation :=
          { self.incarnation with
            ack_owed := (textTaken self).incarnation.ack_owed,
            timers := (textTaken self).incarnation.timers,
            recv := { self.incarnation.recv with unacknowledged := textTakenUnacked self } } } := by
  unfold textTaken
  dsimp only
  by_cases h1 :
      (((self.settings.ack_delay_ms = 0#u64) || (textTakenUnacked self >= 2#u8)) ||
        (self.now >= 18446744073709551614#u64)) = true
  · simp only [h1, ↓reduceIte]
  · have h1F :
        (((self.settings.ack_delay_ms = 0#u64) || (textTakenUnacked self >= 2#u8)) ||
          (self.now >= 18446744073709551614#u64)) = false :=
      Bool.eq_false_iff.mpr h1
    simp only [h1F, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : self.incarnation.timers.ack = seq.FAR
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]

end TcpEffect
