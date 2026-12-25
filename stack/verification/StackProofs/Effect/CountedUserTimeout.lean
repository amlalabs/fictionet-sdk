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

end StackEffect
