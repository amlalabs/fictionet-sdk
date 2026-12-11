import TcpLayer.Lemmas.NoHangs.Prepare.Core

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerNoHangs.Scratch
open TcpLayerNoHangs

theorem t1 {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hr : reachedAt row'.incarnation.timers.retransmit e = 0) :
    cursorRto e false row' ≤ cursorRto e false row := by
  unfold cursorRto
  rw [hsend, hr]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
  exact Nat.le_add_right _ _

theorem t2 {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hr : reachedAt row'.incarnation.timers.retransmit e = 0) :
    cursorRto e false row' ≤ cursorRto e false row := by
  have hu : row'.incarnation.send.una = row.incarnation.send.una := by rw [hsend]
  have hn : row'.incarnation.send.next = row.incarnation.send.next := by rw [hsend]
  unfold cursorRto
  simp only [Bool.false_eq_true, ↓reduceIte, hr, hu, hn, Nat.zero_mul, Nat.add_zero]
  exact Nat.le_add_right _ _

theorem t3 {Bf Rn : Type} {e : Nat} {row : conn.Conn Bf Rn}
    (hn : row.incarnation.send.next = row.incarnation.send.una)
    (hr : reachedAt row.incarnation.timers.retransmit e = 0) :
    cursorRto e false row = FLIGHT := by
  unfold cursorRto
  simp only [Bool.false_eq_true, ↓reduceIte, hr, hn, Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel_left,
    Nat.min_self]

theorem t4 (a b : Nat) : min (a + FLIGHT - b) FLIGHT ≤ min (a + FLIGHT - b) FLIGHT + b := by
  omega

end TcpLayerNoHangs.Scratch
