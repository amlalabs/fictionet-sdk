import Library
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakePredictedStateAck

/-! # A declined `Tcp::take_predicted_state_ack` writes its row back as it was

`take_predicted_state_ack` declines a segment (`none`) before it reads a row when
the octets are shorter than the fixed header, and otherwise takes the row at
`at` out with `row_mut` and puts it back on every exit. When it declines, the
row it puts back is the row it took out: the state, the idle mark and the
agreed options it rebuilt on the way are the ones it read.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakePredictedStateAckDeclined

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A declined `take_predicted_state_ack` leaves the host as it was, or puts back
the row it took out. -/
theorem take_predicted_state_ack_declined (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8)
    (now : U64) (s2 : Tcp M Bf Rn Rw Ow)
    (h : Tcp.take_predicted_state_ack mem s at_ bytes now = ok (none, s2)) :
    s2 = s ∨ ∃ o back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (o, back) ∧ s2 = { s with rows := back o } := by
  have agreed : ∀ {row : conn.Conn Bf Rn} {d : Usize} {f : U8} {a : conn.Agreed} {b : Bool}
      {sum : U64} {st : Option (U32 × U32)},
      TcpEffect.PredictedOptions mem row bytes d f a b sum st → a = row.incarnation.agreed := by
    intro _ _ _ _ _ _ _ o; cases o <;> rfl
  cases (TcpEffect.Tcp.take_predicted_state_ack_effect mem s at_ bytes now _).mp h with
  | short _ => exact Or.inl rfl
  | no_row _ _ row_none => exact Or.inr ⟨_, _, row_none, rfl⟩
  | declined _ _ row_some => exact Or.inr ⟨_, _, row_some, rfl⟩
  | options_bad _ _ row_some _ _ _ options =>
    obtain rfl := agreed options; exact Or.inr ⟨_, _, row_some, rfl⟩
  | ack_outside _ _ row_some _ _ _ options =>
    obtain rfl := agreed options; exact Or.inr ⟨_, _, row_some, rfl⟩

end TcpLayerTakePredictedStateAckDeclined
