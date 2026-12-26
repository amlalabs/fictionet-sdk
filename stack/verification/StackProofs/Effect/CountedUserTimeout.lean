import FictionetStack.Groups.sockets_tcp_counted_user_timeout
import Library
import TcpLayer.Effect.Seq.FullLimit

/-! # The user timeout that `set_options` gives TCP -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- Every user timeout has a number of milliseconds for TCP to count. -/
theorem counted_user_timeout_returns (us : U64) : ∃ ms, sockets.tcp.counted_user_timeout us = ok ms := by
  unfold sockets.tcp.counted_user_timeout
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨_, whole, _⟩ := Library.ok_of_spec (core.num.U64.div_ceil.spec_bounds us 1000#u64 (by decide))
    exact ⟨_, by rw [whole, Std.bind_ok, TcpEffect.full_limit_eq]⟩

/-- The milliseconds of a user timeout: rounded up, and one more. None stays none. -/
def countedTimeout (us : Nat) : Nat := if us = U64.max then U64.max else (us + 999) / 1000 + 1

theorem counted_user_timeout_val {us ms : U64} (run : sockets.tcp.counted_user_timeout us = ok ms) :
    ms.val = countedTimeout us.val := by
  have far : sockets.tcp.FAR.val = U64.max := by
    simp [sockets.tcp.FAR, core.num.U64.MAX, U64.max, U64.rMax, U64.numBits]
  unfold sockets.tcp.counted_user_timeout at run
  unfold countedTimeout
  split at run
  next is => cases Library.ok_inj run; rw [is, far, ite_eq_left rfl]
  next limited =>
    obtain ⟨whole, divided, least, most⟩ :=
      Library.ok_of_spec (core.num.U64.div_ceil.spec_bounds us 1000#u64 (by decide))
    rw [divided, Std.bind_ok, TcpEffect.full_limit_eq] at run
    cases Library.ok_inj run
    have thousand : (1000#u64 : U64).val = 1000 := rfl
    have below : us.val ≠ U64.max := fun is => limited (UScalar.eq_of_val_eq (is.trans far.symm))
    rw [ite_eq_right below, TcpEffect.fullLimit_val, TcpEffect.fullMs, fictionet_layer_tcp.seq.FAR_val_max]
    rw [thousand] at least most
    scalar_tac

end StackEffect
