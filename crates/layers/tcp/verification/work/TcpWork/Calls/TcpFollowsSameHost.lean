import TcpLayer.Effect.Tcp.OwedWithin
import TcpWork.Loops.TcpFollowsSameHostLoop

/-! # Work of `Tcp.follows_same_host`

The reply read and one round for each one before it. A run that answers read one within the ring's `O` places
(`TcpEffect.Tcp.follows_same_host_within`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem Tcp.follows_same_host.work (self : Tcp M Bf Rn Rw Ow) (nth : Std.Usize) {O : Nat}
    (hO : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok places → places.length ≤ O) :
    Bounded (Tcp.follows_same_host mem self nth) (4 + 10 * O) := by
  unfold Counted.Bounded
  intro follows cost run
  have within := TcpEffect.Tcp.follows_same_host_within hO ((Tcp.follows_same_host.erase mem self nth _).mpr ⟨_, run⟩)
  have rounds : cost ≤ 4 + 5 * nth.val := Bounded.run_le
    (by unfold Tcp.follows_same_host; have := Tcp.follows_same_host_loop_rounds_le mem self nth; bound_done) run
  omega

end fictionet_layer_tcp.Counted
