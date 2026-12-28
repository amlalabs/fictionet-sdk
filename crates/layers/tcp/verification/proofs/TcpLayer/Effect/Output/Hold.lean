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

/-- Timers before `Timers.settle` inside `hold`: the retry of the next millisecond. -/
def holdTimers (self1 : conn.Conn B E) (room now : U64) : conn.Timers :=
  let stampsOn := match self1.incarnation.agreed.stamps with | .Off => false | .On => true
  if stampsOn && (decide (room = 0#u64) || decide (room < self1.incarnation.agreed.send_mss)) then
    let nextMs := core.num.U64.saturating_add now 1#u64
    { self1.incarnation.timers with
      persist := if nextMs < self1.incarnation.timers.persist then nextMs
        else self1.incarnation.timers.persist }
  else self1.incarnation.timers

/-- `hold` keeps the timers `arm_persist` left, or brings the persist timer forward to the next millisecond. -/
theorem holdTimers_cases (self1 : conn.Conn B E) (room now : U64) :
    holdTimers self1 room now = self1.incarnation.timers ∨
      (holdTimers self1 room now =
          { self1.incarnation.timers with persist := core.num.U64.saturating_add now 1#u64 } ∧
        core.num.U64.saturating_add now 1#u64 < self1.incarnation.timers.persist) := by
  unfold holdTimers
  dsimp only
  repeat' split
  all_goals first
    | exact .inl rfl
    | exact .inr ⟨rfl, by assumption⟩

/-- What a run of `hold` answers. -/
inductive HoldRun (self : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  | mk {self1 : conn.Conn B E} {room : U64} {settled : conn.Timers}
      (arm_ok : output.Conn.arm_persist iR iM eR eM self now = ok self1)
      (room_ok : output.Conn.ts_byte_room iR iM eR eM self1 = ok room)
      (settle_ok : conn.Timers.settle (holdTimers self1 room now) = ok settled) :
      HoldRun self now { self1 with incarnation := { self1.incarnation with timers := settled } }

/-- `hold` as one run of its three calls. -/
private theorem hold_eq (self : conn.Conn B E) (now : U64) :
    output.Conn.hold iR iM eR eM self now = (do
      let self1 ← output.Conn.arm_persist iR iM eR eM self now
      let room ← output.Conn.ts_byte_room iR iM eR eM self1
      let settled ← conn.Timers.settle (holdTimers self1 room now)
      ok { self1 with incarnation := { self1.incarnation with timers := settled } }) := by
  unfold output.Conn.hold
  refine congrArg (Aeneas.Std.bind _) (funext fun self1 => ?_)
  have step (room : U64) (on : Bool) :
      (if on && ((room = 0#u64) || (room < self1.incarnation.agreed.send_mss)) then do
        let next_ms ← lift (core.num.U64.saturating_add now 1#u64)
        let i1 ← if next_ms < self1.incarnation.timers.persist then ok next_ms
          else ok self1.incarnation.timers.persist
        ok { self1.incarnation.timers with persist := i1 }
      else ok self1.incarnation.timers) =
      ok (if on && (decide (room = 0#u64) || decide (room < self1.incarnation.agreed.send_mss)) then
        { self1.incarnation.timers with
          persist := if core.num.U64.saturating_add now 1#u64 < self1.incarnation.timers.persist then
            core.num.U64.saturating_add now 1#u64 else self1.incarnation.timers.persist }
      else self1.incarnation.timers) := by
    simp only [lift, bind_ok]
    split
    · split <;> simp only [bind_ok]
    · rfl
  unfold holdTimers
  cases stamps : self1.incarnation.agreed.stamps <;>
    simp only [bind_ok, uncurry_apply_pair, step] <;> rw [← stamps]

/-- The effect lemma of `hold`, the only proof that unfolds it. -/
theorem hold_effect (self : conn.Conn B E) (now : U64) (out : conn.Conn B E) :
    output.Conn.hold iR iM eR eM self now = ok out ↔ HoldRun iR iM eR eM self now out := by
  rw [hold_eq]
  constructor
  · intro run
    obtain ⟨_, arm, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, room, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, settle, run⟩ := Library.bind_ok_inv run
    exact Library.ok_inj run ▸ .mk arm room settle
  · rintro ⟨arm, room, settle⟩
    rw [arm, bind_ok, room, bind_ok, settle, bind_ok]

end TcpEffect
