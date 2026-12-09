module

public import FictionetStack.Groups.tx_drain_udp_pulls_loop

@[expose] public section

/-! The exact result equation for `drain_udp_pulls_loop`. This is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

theorem drain_udp_pulls_loop_eq
  {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
  : Type _} {Clause0_Addresses : Type _} (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses)
  (udp : fictionet_layer_udp.Udp M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (now : Std.U64) (active : Bool) :
    tx.drain_udp_pulls_loop fictionet_layer_udpmemoryMemoryInst udp now active =
  (do
      if active
      then
        match udp.send_error with
        | none =>
          tx.drain_udp_pulls_loop fictionet_layer_udpmemoryMemoryInst udp now false
        | some _ =>
          let (_, udp1) ←
            fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
              fictionet_layer_udpmemoryMemoryInst udp now
          tx.drain_udp_pulls_loop fictionet_layer_udpmemoryMemoryInst udp1 now
            active
      else ok udp) := by
  exact tx.drain_udp_pulls_loop.eq_def fictionet_layer_udpmemoryMemoryInst udp now active

end StackEffect.Tx
