module

public import FictionetLayerTcp.Groups.conn_Conn_owe_challenge_ack
import Library

/-! # `Conn::owe_challenge_ack`, the one place proofs read it

Records a challenge ACK if within the RFC 5961 section 7 rate limit.

`owe_challenge_ack_eq` states what the translation computes, exactly. It is
the only proof that unfolds `conn.Conn.owe_challenge_ack`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::owe_challenge_ack`. -/
theorem conn.Conn.owe_challenge_ack_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.owe_challenge_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let i ← seq.sub0 self.now self.incarnation.challenge.window_ms
  let (i1, i2) ←
    if (self.incarnation.challenge.count = 0#u32) || (i >=
      self.settings.challenge_interval_ms)
    then ok (self.now, 0#u32)
    else
      ok (self.incarnation.challenge.window_ms,
        self.incarnation.challenge.count)
  if i2 < self.settings.challenge_limit
  then
    let i3 ← i2 + 1#u32
    ok
      {
        self
          with
          incarnation :=
            {
              self.incarnation
                with
                ack_owed := true, challenge := { window_ms := i1, count := i3 }
            }
      }
  else
    ok
      {
        self
          with
          incarnation :=
            {
              self.incarnation
                with
                challenge := { window_ms := i1, count := i2 }
            }
      }) := by
  unfold conn.Conn.owe_challenge_ack; rfl

/-- The challenge window is reset when empty or when its interval elapses. -/
def challengeWindow {B E : Type} (row : conn.Conn B E) (elapsed : U64) : conn.ChallengeLimit :=
  if (row.incarnation.challenge.count = 0#u32) || (elapsed >= row.settings.challenge_interval_ms)
  then { window_ms := row.now, count := 0#u32 }
  else row.incarnation.challenge

inductive OweChallengeAckRun {B E : Type} (row : conn.Conn B E) : conn.Conn B E → Prop
  | recorded {elapsed : U64} {count : U32}
      (clock : seq.sub0 row.now row.incarnation.challenge.window_ms = ok elapsed)
      (room : (challengeWindow row elapsed).count < row.settings.challenge_limit)
      (counted : (challengeWindow row elapsed).count + 1#u32 = ok count) :
      OweChallengeAckRun row
        { row with
          incarnation.ack_owed := true
          incarnation.challenge := { challengeWindow row elapsed with count := count } }
  | limited {elapsed : U64}
      (clock : seq.sub0 row.now row.incarnation.challenge.window_ms = ok elapsed)
      (full : ¬ (challengeWindow row elapsed).count < row.settings.challenge_limit) :
      OweChallengeAckRun row { row with incarnation.challenge := challengeWindow row elapsed }

private theorem owe_challenge_ack_plan_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    conn.Conn.owe_challenge_ack bR bM eR eM row = (do
      let elapsed ← seq.sub0 row.now row.incarnation.challenge.window_ms
      let window := challengeWindow row elapsed
      if window.count < row.settings.challenge_limit then
        let count ← window.count + 1#u32
        ok { row with incarnation.ack_owed := true, incarnation.challenge := { window with count } }
      else ok { row with incarnation.challenge := window }) := by
  rw [conn.Conn.owe_challenge_ack_eq]
  apply congrArg (fun tail => Aeneas.Std.bind (seq.sub0 row.now row.incarnation.challenge.window_ms) tail)
  funext elapsed
  by_cases replenish : (decide (row.incarnation.challenge.count = 0#u32) ||
      decide (elapsed >= row.settings.challenge_interval_ms)) = true <;>
    simp only [challengeWindow, replenish, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]

theorem conn.Conn.owe_challenge_ack_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) :
    conn.Conn.owe_challenge_ack bR bM eR eM row = ok after ↔ OweChallengeAckRun row after := by
  rw [owe_challenge_ack_plan_eq]
  constructor
  · intro run
    obtain ⟨elapsed, clock, result⟩ := Library.bind_ok_inv run
    by_cases room : (challengeWindow row elapsed).count < row.settings.challenge_limit
    · simp only [room, ↓reduceIte] at result
      obtain ⟨_, counted, answer⟩ := Library.bind_ok_inv result
      obtain rfl := Library.ok_inj answer
      exact .recorded (clock := clock) (room := room) (counted := counted)
    · simp only [room, ↓reduceIte] at result
      obtain rfl := Library.ok_inj result
      exact .limited (clock := clock) (full := room)
  · intro run
    match run with
    | .recorded (clock := clock) (room := room) (counted := counted) =>
      simp only [clock, bind_ok, room, ↓reduceIte, counted]
    | .limited (clock := clock) (full := full) =>
      simp only [clock, bind_ok, full, ↓reduceIte]

end fictionet_layer_tcp

end
