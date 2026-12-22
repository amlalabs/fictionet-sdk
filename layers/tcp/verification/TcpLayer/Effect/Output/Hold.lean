import FictionetLayerTcp.Groups.output_Conn_ts_byte_room
import Library
import FictionetLayerTcp.Groups.output_Conn_hold

/-! # `Conn::hold`, the one place proofs read it

`hold` runs `arm_persist`, checks `ts_byte_room`, pulls the persist timer in to
`now.saturating_add 1` when timestamps are on and the byte room is below
`send_mss` (or zero) and `next_ms < persist`, and settles the row's timers.

`hold_effect` states a run as `HoldRun`. This is the only file that unfolds
`output.Conn.hold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Timers before `Timers.settle` inside `hold`. -/
def holdTimers (self1 : conn.Conn B E) (room now : U64) : conn.Timers :=
  let stampsOn := match self1.incarnation.agreed.stamps with | .Off => false | .On => true
  if stampsOn && (decide (room = 0#u64) || decide (room < self1.incarnation.agreed.send_mss)) then
    let nextMs := core.num.U64.saturating_add now 1#u64
    { self1.incarnation.timers with
      persist := if nextMs < self1.incarnation.timers.persist then nextMs
        else self1.incarnation.timers.persist }
  else self1.incarnation.timers

/-- What a run of `hold` answers. -/
inductive HoldRun (self : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  | mk {self1 : conn.Conn B E} {room : U64} {settled : conn.Timers}
      (arm_ok : output.Conn.arm_persist iR iM eR eM self now = ok self1)
      (room_ok : output.Conn.ts_byte_room iR iM eR eM self1 = ok room)
      (settle_ok : conn.Timers.settle (holdTimers self1 room now) = ok settled) :
      HoldRun self now { self1 with incarnation := { self1.incarnation with timers := settled } }

private theorem with_stamps_eq (c : conn.Conn B E) (s : conn.Stamps)
    (hs : c.incarnation.agreed.stamps = s) :
    { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with stamps := s } } } = c := by
  rw [← hs]

private theorem with_stamps_timers_eq (c : conn.Conn B E) (s : conn.Stamps) (t : conn.Timers)
    (hs : c.incarnation.agreed.stamps = s) :
    { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with stamps := s }, timers := t } } =
    { c with incarnation := { c.incarnation with timers := t } } := by
  rw [← hs]

private theorem hold_timers_step_off (self1 : conn.Conn B E) (room now : U64)
    (hst : self1.incarnation.agreed.stamps = .Off) :
    (if false && (decide (room = 0#u64) || decide (room < self1.incarnation.agreed.send_mss))
      then do
        let next_ms ← lift (core.num.U64.saturating_add now 1#u64)
        let i1 ← if next_ms < self1.incarnation.timers.persist then ok next_ms
          else ok self1.incarnation.timers.persist
        ok { self1.incarnation.timers with persist := i1 }
      else ok self1.incarnation.timers) = ok (holdTimers self1 room now) := by
  unfold holdTimers
  rw [hst]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem hold_timers_step_on (self1 : conn.Conn B E) (room now : U64)
    (hst : self1.incarnation.agreed.stamps = .On) :
    (if true && (decide (room = 0#u64) || decide (room < self1.incarnation.agreed.send_mss))
      then do
        let next_ms ← lift (core.num.U64.saturating_add now 1#u64)
        let i1 ← if next_ms < self1.incarnation.timers.persist then ok next_ms
          else ok self1.incarnation.timers.persist
        ok { self1.incarnation.timers with persist := i1 }
      else ok self1.incarnation.timers) = ok (holdTimers self1 room now) := by
  unfold holdTimers
  rw [hst]
  by_cases hc : decide (room = 0#u64) || decide (room < self1.incarnation.agreed.send_mss)
  · simp only [Bool.true_and, hc, ↓reduceIte, lift, bind_ok]
    by_cases hp : core.num.U64.saturating_add now 1#u64 < self1.incarnation.timers.persist
    · simp only [hp, ↓reduceIte, bind_ok]
    · simp only [hp, ↓reduceIte, bind_ok]
  · simp only [Bool.true_and, hc, Bool.false_eq_true, ↓reduceIte]

theorem hold_to_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (h : output.Conn.hold iR iM eR eM self now = ok out) :
    HoldRun iR iM eR eM self now out := by
  unfold output.Conn.hold at h
  obtain ⟨self1, harm, h1⟩ := Library.bind_ok_inv h
  cases hst : self1.incarnation.agreed.stamps with
  | Off =>
    rw [hst] at h1
    simp only [bind_ok, uncurry_apply_pair] at h1
    rw [with_stamps_eq self1 .Off hst] at h1
    obtain ⟨room, hroom, h2⟩ := Library.bind_ok_inv h1
    rw [hold_timers_step_off self1 room now hst, bind_ok] at h2
    obtain ⟨settled, hset, hret⟩ := Library.bind_ok_inv h2
    have hout := Library.ok_inj hret
    subst hout
    rw [with_stamps_timers_eq self1 .Off settled hst]
    exact .mk harm hroom hset
  | On =>
    rw [hst] at h1
    simp only [bind_ok, uncurry_apply_pair] at h1
    rw [with_stamps_eq self1 .On hst] at h1
    obtain ⟨room, hroom, h2⟩ := Library.bind_ok_inv h1
    rw [hold_timers_step_on self1 room now hst, bind_ok] at h2
    obtain ⟨settled, hset, hret⟩ := Library.bind_ok_inv h2
    have hout := Library.ok_inj hret
    subst hout
    rw [with_stamps_timers_eq self1 .On settled hst]
    exact .mk harm hroom hset

theorem hold_of_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (run : HoldRun iR iM eR eM self now out) :
    output.Conn.hold iR iM eR eM self now = ok out := by
  unfold output.Conn.hold
  match run with
  | .mk (self1 := self1) (room := room) (settled := settled)
      (arm_ok := harm) (room_ok := hroom) (settle_ok := hset) =>
    rw [harm, bind_ok]
    cases hst : self1.incarnation.agreed.stamps with
    | Off =>
      simp only [bind_ok, uncurry_apply_pair]
      rw [with_stamps_eq self1 .Off hst, hroom, bind_ok,
        hold_timers_step_off self1 room now hst, bind_ok, hset, bind_ok,
        with_stamps_timers_eq self1 .Off settled hst]
    | On =>
      simp only [bind_ok, uncurry_apply_pair]
      rw [with_stamps_eq self1 .On hst, hroom, bind_ok,
        hold_timers_step_on self1 room now hst, bind_ok, hset, bind_ok,
        with_stamps_timers_eq self1 .On settled hst]

/-- `HoldRun` is deterministic. -/
theorem HoldRun.det {self : conn.Conn B E} {now : U64} {r1 r2 : conn.Conn B E}
    (h1 : HoldRun iR iM eR eM self now r1) (h2 : HoldRun iR iM eR eM self now r2) : r1 = r2 := by
  have e1 := hold_of_run iR iM eR eM h1
  have e2 := hold_of_run iR iM eR eM h2
  rw [e1, Result.ok.injEq] at e2
  exact e2

/-- The effect lemma of `hold`, the only proof that unfolds it. -/
theorem hold_effect (self : conn.Conn B E) (now : U64) (out : conn.Conn B E) :
    output.Conn.hold iR iM eR eM self now = ok out ↔ HoldRun iR iM eR eM self now out :=
  ⟨hold_to_run iR iM eR eM, hold_of_run iR iM eR eM⟩

end TcpEffect
