import FictionetLayerTcp
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Seq.Sub0
import Library

/-! # `Conn::owe_challenge_ack`, the one place proofs read it

`owe_challenge_ack` first checks the per-connection 500 ms invalid/challenge
ACK pacing window (`Conn::invalid_ack_paced(0)`). When paced, the row is left
unchanged. When unpaced, `invalid_ack_at` is refreshed to `now`, and then the
independent RFC 5961 §7 fixed-window challenge count limit is applied (rolling
the window on first use or after `challenge_interval_ms`, setting `ack_owed`
and incrementing `challenge.count` when strictly below `challenge_limit`).

`owe_challenge_ack_eq` is the only proof that unfolds
`conn.Conn.owe_challenge_ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the RFC 5961 §7 fixed challenge-ACK window rolls over at `row.now`. -/
def challengeWindowRolls (row : conn.Conn B E) : Bool :=
  decide (row.incarnation.challenge.count = 0#u32) ||
    decide (row.settings.challenge_interval_ms.val ≤
      row.now.val - row.incarnation.challenge.window_ms.val)

/-- The effective challenge-ACK window start after rollover. -/
def challengeEffWindow (row : conn.Conn B E) : U64 :=
  if challengeWindowRolls row then row.now else row.incarnation.challenge.window_ms

/-- The effective challenge-ACK count before this attempt (as `U32`). -/
def challengeEffCountU32 (row : conn.Conn B E) : U32 :=
  if challengeWindowRolls row then 0#u32 else row.incarnation.challenge.count

/-- Whether an unpaced challenge ACK is admitted by the count limit. -/
def challengeCountAdmits (row : conn.Conn B E) : Bool :=
  decide (challengeEffCountU32 row < row.settings.challenge_limit)

/-- Whether `Conn::owe_challenge_ack` admits (sets `ack_owed = true`) a
challenge ACK on `row`: both unpaced by the 500 ms interval and strictly below
the per-interval challenge count limit. -/
def oweChallengeAckAdmits (row : conn.Conn B E) : Bool :=
  !invalidAckWithinPace row && challengeCountAdmits row

/-- The row left by `Conn::owe_challenge_ack`. -/
def oweChallengeAckRow (row : conn.Conn B E) : conn.Conn B E :=
  if invalidAckWithinPace row then
    row
  else
    let row1 : conn.Conn B E := { row with incarnation.recv_cold.invalid_ack_at := row.now }
    let w : U64 := challengeEffWindow row
    let cnt : U32 := challengeEffCountU32 row
    if cnt < row.settings.challenge_limit then
      { row1 with
        incarnation.ack_owed := true,
        incarnation.challenge := { window_ms := w, count := core.num.U32.saturating_add cnt 1#u32 } }
    else
      { row1 with
        incarnation.challenge := { window_ms := w, count := cnt } }

/-- Challenge pacing changes only its clock, count, and the ACK flag. -/
theorem oweChallengeAckRow_frame (row : conn.Conn B E) :
    let out := oweChallengeAckRow row
    out = { row with
      incarnation.recv_cold.invalid_ack_at := out.incarnation.recv_cold.invalid_ack_at
      incarnation.challenge := out.incarnation.challenge
      incarnation.ack_owed := out.incarnation.ack_owed } := by
  dsimp only [oweChallengeAckRow]
  split
  · rfl
  · split <;> rfl

/-- The effect lemma of `Conn::owe_challenge_ack`. -/
theorem owe_challenge_ack_eq (row : conn.Conn B E) :
    conn.Conn.owe_challenge_ack iR iM eR eM row = ok (oweChallengeAckRow row) := by
  unfold conn.Conn.owe_challenge_ack oweChallengeAckRow
  rw [invalid_ack_paced_eq, bind_ok]
  cases hp : invalidAckWithinPace row
  · rw [invalidAckPacedRow_zero_unpaced row hp]
    set row1 : conn.Conn B E := { row with incarnation.recv_cold.invalid_ack_at := row.now }
    change (do
      let i ← seq.sub0 row1.now row1.incarnation.challenge.window_ms
      let (i1, i2) ←
        if (row1.incarnation.challenge.count = 0#u32) || (i >= row1.settings.challenge_interval_ms)
        then ok (row1.now, 0#u32)
        else ok (row1.incarnation.challenge.window_ms, row1.incarnation.challenge.count)
      if i2 < row1.settings.challenge_limit then
        let i3 ← i2 + 1#u32
        ok { row1 with incarnation.ack_owed := true, incarnation.challenge := conn.ChallengeLimit.mk i1 i3 }
      else
        ok { row1 with incarnation.challenge := conn.ChallengeLimit.mk i1 i2 }) =
      ok (if challengeEffCountU32 row < row.settings.challenge_limit then
        { row1 with
          incarnation.ack_owed := true,
          incarnation.challenge := conn.ChallengeLimit.mk (challengeEffWindow row)
            (core.num.U32.saturating_add (challengeEffCountU32 row) 1#u32) }
      else
        { row1 with
          incarnation.challenge := conn.ChallengeLimit.mk (challengeEffWindow row)
            (challengeEffCountU32 row) })
    rw [sub0_eq, bind_ok]
    have hroll :
        ((row1.incarnation.challenge.count = 0#u32) ||
          (core.num.U64.saturating_sub row1.now row1.incarnation.challenge.window_ms >= row1.settings.challenge_interval_ms)) =
        challengeWindowRolls row := by
      unfold challengeWindowRolls
      change (decide (row.incarnation.challenge.count = 0#u32) ||
        decide (row.settings.challenge_interval_ms.val ≤
          (core.num.U64.saturating_sub row.now row.incarnation.challenge.window_ms).val)) = _
      rw [Library.u64_saturating_sub_val]
    have hpair :
        (if (row1.incarnation.challenge.count = 0#u32) ||
            (core.num.U64.saturating_sub row1.now row1.incarnation.challenge.window_ms >= row1.settings.challenge_interval_ms)
         then ok (row1.now, 0#u32)
         else ok (row1.incarnation.challenge.window_ms, row1.incarnation.challenge.count)) =
        ok (challengeEffWindow row, challengeEffCountU32 row) := by
      rw [hroll]
      unfold challengeEffWindow challengeEffCountU32
      cases challengeWindowRolls row <;> rfl
    rw [hpair, bind_ok]
    change (if challengeEffCountU32 row < row.settings.challenge_limit then
        (do let i3 ← challengeEffCountU32 row + 1#u32
            ok { row1 with incarnation.ack_owed := true, incarnation.challenge := conn.ChallengeLimit.mk (challengeEffWindow row) i3 })
      else
        ok { row1 with incarnation.challenge := conn.ChallengeLimit.mk (challengeEffWindow row) (challengeEffCountU32 row) }) = _
    by_cases hlt : challengeEffCountU32 row < row.settings.challenge_limit
    · have hltV : (challengeEffCountU32 row).val < row.settings.challenge_limit.val := hlt
      have hmax : row.settings.challenge_limit.val ≤ UScalar.max UScalarTy.U32 := by
        have hb := row.settings.challenge_limit.hBounds
        rw [UScalar.max_def]; simp [UScalarTy.numBits] at hb ⊢; omega
      have h1 : (1#u32).val = 1 := rfl
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := challengeEffCountU32 row) (y := 1#u32) (by omega))
      rw [ite_eq_left hlt, ite_eq_left hlt, hi3, bind_ok]
      have hi3Eq : i3 = core.num.U32.saturating_add (challengeEffCountU32 row) 1#u32 := by
        apply UScalar.eq_of_val_eq
        rw [hi3v, h1]
        simp only [core.num.U32.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
        have hb : (challengeEffCountU32 row).val + 1 < 2 ^ 32 := by
          have := row.settings.challenge_limit.hBounds
          simp [UScalarTy.numBits] at this; omega
        have hm : UScalar.max UScalarTy.U32 = 4294967295 := by rw [UScalar.max_def]; simp [UScalarTy.numBits]
        rw [hm]
        change (challengeEffCountU32 row).val + 1 =
          min 4294967295 ((challengeEffCountU32 row).val + 1) % 2 ^ 32
        omega
      rw [hi3Eq]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  · rw [invalidAckPacedRow_zero_paced row hp]
    rfl

end TcpEffect
