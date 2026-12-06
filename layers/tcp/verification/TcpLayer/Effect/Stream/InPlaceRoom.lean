import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_interface_streamsInPlaceTcpNameStatus_room

/-! A live name exposes its send ring room. An absent name has no room.
`in_place_room_eq` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

theorem in_place_room_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.room mem s slot = (do
      let found ← stream.Tcp.named mem s slot
      found.elim (ok 0#usize) fun row =>
        ring.Ring.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer) := by
  unfold Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.room
  congr 1
  funext found
  cases found <;> rfl

end TcpEffect
