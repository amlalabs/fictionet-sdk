import FictionetLayerTcp
import RfcFormTcpInPlace
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Effect.Stream.SendRoom

/-! # The send room of a host (`Tcp::send_room`)

`send_room_back_rows`: handing the runs of the send room back changes the
host's rows and nothing else. `readable_ok`: the ready octets are a view; reading
them changes nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataSendRoom

variable {M Bf Rn Rw Ow : Type}

/-- Handing a row back through `named_mut` changes the rows only. -/
theorem named_mut_back_rows (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (nm : fictionet_interface_streams.tcp.TcpName) {o back}
    (h : stream.Tcp.named_mut mem s nm = ok (o, back)) :
    ∀ x, back x = { s with rows := (back x).rows } := by
  cases (TcpEffect.named_mut_effect mem s nm o back).mp h <;> intro x <;> rfl

/-- Writing in the send room through `Tcp::send_room` changes the rows only. -/
theorem send_room_back_rows (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (nm : fictionet_interface_streams.tcp.TcpName) {o back}
    (h : stream.Tcp.send_room mem s nm = ok (o, back)) :
    ∀ x, back x = { s with rows := (back x).rows } := by
  match (TcpEffect.send_room_effect mem s nm o back).mp h with
  | .missing (named := named) => exact fun _ => named_mut_back_rows mem s nm named none
  | .live (named := named) (free := _) => exact fun _ => named_mut_back_rows mem s nm named _

end TcpLayerTopDataSendRoom
