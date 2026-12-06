import FictionetLayerTcp.Groups.stream_status_of

/-! A live name has a status snapshot. A name without a live row has none.
`in_place_status_eq` is the only proof that unfolds this status method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem in_place_status_eq {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.status mem s slot = (do
      let found ← stream.Tcp.named mem s slot
      found.elim (ok none) fun row => some <$> stream.status_of row) := by
  unfold Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.status
  congr 1
  funext found
  cases found with
  | none => rfl
  | some row => rfl

end TcpEffect
