import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith

/-! # The paced reply to a segment outside the window

A segment that is not acceptable and is processed under the zero-window
allowance (RFC 9293 section 3.10.7.4) is answered after its text
(`TcpEffect.answerOutside`), unless the pacing withholds the reply.
`replyPaced` says whether it does, `replyStamp` is the time of the last paced
reply after the answer, and `answer_outside_shape` states the row left with the
two. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerReplyPaced

variable {B E : Type}

/-- The pacing withholds the reply to a segment of `length`, acceptable when
`acc`: it is not acceptable, occupies no sequence space, and the last paced
reply is recent. -/
def replyPaced (acc : Bool) (length : U64) (row : conn.Conn B E) : Bool :=
  !acc && (TcpEffect.invalidAckPacedRow row length).1

/-- The time of the last paced reply once a segment of `length`, acceptable
when `acc`, was answered. -/
def replyStamp (acc : Bool) (length : U64) (row : conn.Conn B E) : U64 :=
  if acc then row.incarnation.recv_cold.invalid_ack_at
  else (TcpEffect.invalidAckPacedRow row length).2.incarnation.recv_cold.invalid_ack_at

@[simp] theorem replyPaced_accepted (length : U64) (row : conn.Conn B E) :
    replyPaced true length row = false := rfl

@[simp] theorem replyStamp_accepted (length : U64) (row : conn.Conn B E) :
    replyStamp true length row = row.incarnation.recv_cold.invalid_ack_at := rfl

/-- The pacing reads only whether the segment occupies sequence space and the
pacing window of the row. -/
theorem replyPaced_eq (acc : Bool) (length : U64) (row : conn.Conn B E) :
    replyPaced acc length row =
      (!acc && decide (length.val = 0) && TcpEffect.invalidAckWithinPace row) := by
  unfold replyPaced TcpEffect.invalidAckPacedRow
  by_cases positive : length > 0#u64
  · have nonzero : length.val ≠ 0 := by
      have : (0#u64).val < length.val := positive
      simp only [UScalar.ofNatCore_val_eq] at this
      omega
    simp [positive, nonzero]
  · have zero : length.val = 0 := by
      have : ¬ (0#u64).val < length.val := positive
      simp only [UScalar.ofNatCore_val_eq] at this
      omega
    cases within : TcpEffect.invalidAckWithinPace row <;> simp [positive, zero]

/-- The time moves to the row's clock exactly when an unpaced reply went out
for a segment that is not acceptable and occupies no sequence space. -/
theorem replyStamp_eq (acc : Bool) (length : U64) (row : conn.Conn B E) :
    replyStamp acc length row =
      if !acc && decide (length.val = 0) && !TcpEffect.invalidAckWithinPace row then row.now
      else row.incarnation.recv_cold.invalid_ack_at := by
  unfold replyStamp TcpEffect.invalidAckPacedRow
  by_cases positive : length > 0#u64
  · have nonzero : length.val ≠ 0 := by
      have : (0#u64).val < length.val := positive
      simp only [UScalar.ofNatCore_val_eq] at this
      omega
    cases acc <;> simp [positive, nonzero]
  · have zero : length.val = 0 := by
      have : ¬ (0#u64).val < length.val := positive
      simp only [UScalar.ofNatCore_val_eq] at this
      omega
    cases acc <;> cases within : TcpEffect.invalidAckWithinPace row <;>
      simp [positive, zero]

/-- After the text, the row differs from the text's row `row` only in
`ack_owed` and the time of the last paced reply: an unpaced reply outside the
window raises the first, and the second is `replyStamp`. A CLOSED row is
kept. -/
theorem answer_outside_shape (acc : Bool) (length : U64) (row : conn.Conn B E) :
    ∃ owed at_, TcpEffect.answerOutside acc length row =
        { row with
          incarnation.ack_owed := owed
          incarnation.recv_cold.invalid_ack_at := at_ } ∧
      (row.incarnation.ack_owed = true → owed = true) ∧
      (row.incarnation.state ≠ .Closed → at_ = replyStamp acc length row) ∧
      (acc = false → replyPaced acc length row = false → row.incarnation.state ≠ .Closed →
        owed = true) ∧
      (row.incarnation.state = .Closed → owed = row.incarnation.ack_owed ∧
        at_ = row.incarnation.recv_cold.invalid_ack_at) := by
  unfold TcpEffect.answerOutside TcpEffect.pacedAnswer replyPaced replyStamp
  cases acc
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    by_cases closed : row.incarnation.state = .Closed
    · refine ⟨row.incarnation.ack_owed, row.incarnation.recv_cold.invalid_ack_at, ?_, id,
        fun live => absurd closed live, fun _ _ live => absurd closed live, fun _ => ⟨rfl, rfl⟩⟩
      split
      · rfl
      · rename_i live
        exact absurd closed live
    · refine ⟨if (TcpEffect.invalidAckPacedRow row length).1 then row.incarnation.ack_owed else true,
        (TcpEffect.invalidAckPacedRow row length).2.incarnation.recv_cold.invalid_ack_at, ?_,
        fun owed => by rw [owed, ite_self], fun _ => rfl, fun _ unpaced _ => by rw [unpaced]; rfl,
        fun h => absurd h closed⟩
      split
      · rename_i now
        exact absurd now closed
      · unfold TcpEffect.invalidAckPacedRow
        by_cases positive : length > 0#u64
        · simp only [positive, ↓reduceIte, Bool.false_eq_true]
        · cases TcpEffect.invalidAckWithinPace row <;>
            simp only [positive, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨row.incarnation.ack_owed, row.incarnation.recv_cold.invalid_ack_at, rfl, id,
      fun _ => rfl, fun h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩

end TcpLayerReplyPaced
