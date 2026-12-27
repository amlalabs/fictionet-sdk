import FictionetLayerTcp.Groups.Tcp_take_owed

/-! # `Tcp::take_owed`, the one place proofs read it

The first reset owed, taken off the queue.

`Tcp.take_owed_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.take_owed`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::take_owed` as the translation writes it. -/
theorem Tcp.take_owed_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.take_owed memoryMemoryInst self =
      ((do
      let places ←
        memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed
      let owed ← Slice.index_usize places self.owed_start
      let i := Slice.len places
      let i1 ← after self.owed_start i
      let i2 ← self.owed_len - 1#usize
      let i3 ← lift (~~~ DEFERRED_OWED)
      let i4 ← lift (self.deferred_mask &&& i3)
      if i4 = 0#u8
      then
        ok (owed,
          {
            self
              with
              owed_start := i1,
              owed_len := i2,
              deferred_mask := i4,
              deferred_at := seq.FAR
          })
      else
        ok (owed,
          { self with owed_start := i1, owed_len := i2, deferred_mask := i4 })
      ) : Result (Owed × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
