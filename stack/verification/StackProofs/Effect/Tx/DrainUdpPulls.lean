import FictionetStack.Groups.tx_drain_udp_pulls_loop

/-! The translated transport operation `drain_udp_pulls` has the exact result
characterized by `drain_udp_pulls_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

theorem drain_udp_pulls_eq
  {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
  : Type _} {Clause0_Addresses : Type _} (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses)
  (udp : fictionet_layer_udp.Udp M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (now : Std.U64) :
    tx.drain_udp_pulls fictionet_layer_udpmemoryMemoryInst udp now =
  (do
      tx.drain_udp_pulls_loop fictionet_layer_udpmemoryMemoryInst udp now true) := by
  rfl

end StackEffect.Tx
