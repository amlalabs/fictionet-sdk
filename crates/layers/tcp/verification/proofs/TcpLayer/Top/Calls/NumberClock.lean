import TcpLayer.Effect.Tcp.SeatSynIss

/-! # What the clock of the initial numbers shows

A call gives TCP its time in milliseconds, and the host keeps the reading of the clock in microseconds, `micros`. A number is chosen
at the call's millisecond with the part below it from `micros` (RFC 9293 3.4.1). -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpTop

/-- The microsecond at which a number is chosen in the millisecond `ms`. -/
def numberClock (ms : Nat) (micros : U64) : Nat := (ms * 1000 + micros.val % 1000) % 2 ^ 64

/-- In the millisecond of the reading it is the reading. -/
theorem numberClock_at (micros : U64) : numberClock (micros.val / 1000) micros = micros.val := by
  unfold numberClock
  rw [Nat.div_add_mod', Nat.mod_eq_of_lt (by scalar_tac)]

theorem isnTime_val (now micros : U64) : (TcpEffect.isnTime now micros).val = numberClock now.val micros := by
  have part : (⟨micros.bv % 1000#64⟩ : U64).val = micros.val % 1000 := rfl
  have size : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
  rw [TcpEffect.isnTime, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, part, size, Nat.mod_add_mod]
  rfl

end TcpTop
