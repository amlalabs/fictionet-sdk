import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets

/-! # Every UDP row of a network fits a handle -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The constructor refuses more rows than a `u32` counts, and no call adds one that a `u32` can't number. -/
theorem public_net_udp_rows_fit {p : PublicProfile} {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) :
    ∃ m, PublicReached p final m ∧ m.udpRows.val ≤ 2 ^ 32 := by
  obtain ⟨first, last, _, _, _, fresh, _, replay, reached, _⟩ := public_net_trace_correspondence p start calls
  refine ⟨last, reached, ?_⟩
  obtain ⟨_, _, _, udp, _, _, rows, top, _, _, _, _, _, _, count, width, _, _, _, _, made⟩ :=
    StackEffect.socketSet_new_ok_iff.mp start.socketsNew
  have count : (udpRowsOf p.udp).count initial.sockets.udp.udp.rows = ok rows := by rw [made]; exact count
  have most := replay.follows.udpRows.2
  rw [Library.ok_inj (fresh.udpRows.symm.trans count), ← row_u32_cast width, U32.cast_Usize_val_eq] at most
  exact most.trans (Nat.max_le.mpr ⟨Nat.le_of_lt top.hBounds, le_rfl⟩)

#print axioms public_net_udp_rows_fit

end StackGlue.Poll
