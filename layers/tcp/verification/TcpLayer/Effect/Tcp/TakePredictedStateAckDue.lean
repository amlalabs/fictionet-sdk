import Library
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Seq.Reached

/-! # `Tcp::take_predicted_state_ack` declines a row whose timer is due

`take_predicted_state_ack` (layers/tcp/src/lib.rs) takes a segment only when no
timer of the row is due at the call's clock. On a row whose wake is reached it
answers `none` and puts the row back as it took it out.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTakePredictedStateAckDeclined

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem take_predicted_state_ack_due (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (w1 w2 w3 w4 i3 i4 : U32) (hl : Usize)
    (hge : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN))
    (hw1 : be32 bytes 4#usize = ok w1) (hw2 : be32 bytes 8#usize = ok w2)
    (hw3 : be32 bytes 12#usize = ok w3) (hi3 : w3 >>> 28#i32 = ok i3) (hi4 : w3 >>> 16#i32 = ok i4)
    (hw4 : be32 bytes 16#usize = ok w4) (hhlen : UScalar.cast UScalarTy.Usize i3 * 4#usize = ok hl)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hdue : seq.reached row.incarnation.timers.wake now = ok true) :
    Tcp.take_predicted_state_ack mem s at_ bytes now = ok (none, { s with rows := back (some row) }) := by
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.incarnation.recv.next = ok w := ⟨_, TcpEffect.wire_eq _⟩
  rw [TcpEffect.Tcp.take_predicted_state_ack_eq]
  simp only [hge, ↓reduceIte, hw1, hw2, hw3, hi3, hi4, hw4, hhlen, hlift, bind_ok, hmut,
    uncurry_apply_pair, hwire, hdue]
  cases hst : row.incarnation.state <;> cases hidl : row.incarnation.idle <;>
    simp only [bind_ok, uncurry_apply_pair, eq_self_iff_true, not_true_eq_false, decide_false,
      decide_not, Bool.decide_eq_true, Bool.not_true, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] <;>
    rw [← hst, ← hidl]

end TcpLayerTakePredictedStateAckDeclined
