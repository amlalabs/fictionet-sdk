import FictionetLayerTcp.Groups.Tcp_rests
import TcpLayer.Effect.Conn.Rests

/-! # `Tcp::rests`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A place is found to rest when it has a row that does. -/
theorem Tcp.rests_eq {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {found : Option (conn.Conn Bf Rn)}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok found) :
    fictionet_layer_tcp.Tcp.rests mem s at_ = ok (found.any fun row => decide (Rests row)) := by
  unfold fictionet_layer_tcp.Tcp.rests
  rw [slot, bind_ok]
  cases found with
  | none => rfl
  | some row => exact TcpEffect.rests_eq _ _ _ _ row

end TcpEffect
