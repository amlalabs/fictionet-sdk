import StackProofs.Acceptance.TcpMisfit

/-! # Whether a socket can have the buffers, as `listen` and `connect` ask it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

theorem tcp_fits_spec (buffers : sockets.layout.TcpBuffers) :
    ∃ fits, sockets.layout.tcp_fits buffers = ok fits ∧ (fits = true ↔ ¬ TcpMisfit buffers) := by
  obtain ⟨half, run, is⟩ := Library.ok_of_spec (Usize.div_spec core.num.Usize.MAX (show (2#usize : Usize).val ≠ 0 by simp))
  refine ⟨_, by rw [sockets.layout.tcp_fits, fictionet_layer_tcp.memory.MAX_HALF, run, Std.bind_ok], ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, TcpMisfit]
  scalar_tac

end StackAccept
