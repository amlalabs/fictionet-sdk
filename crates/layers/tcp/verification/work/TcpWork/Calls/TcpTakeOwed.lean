import FictionetLayerTcpCounted.Tcp_take_owed
import TcpWork.Calls.BringToFront

/-! # Work of `Tcp.take_owed`

The chosen reply brought to the front of the ring's `O` places and taken from there. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem Tcp.take_owed.work (self : Tcp M Bf Rn Rw Ow) {O : Nat}
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O) :
    Bounded (Tcp.take_owed mem self) (5 + 6 * O) := by
  unfold Tcp.take_owed
  bound_done

end fictionet_layer_tcp.Counted
