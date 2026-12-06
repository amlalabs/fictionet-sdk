import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError_status

/-! STATUS returns the live stream snapshot or a missing-connection error
and preserves the host. `calls_status_eq` is the only proof that unfolds
the translated call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem calls_status_eq {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : fictionet_core.Time) (slot : fictionet_interface_streams.tcp.TcpName) :
    Tcp.Insts.Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError.status mem s now slot = (do
      let found ← stream.Tcp.named mem s slot
      found.elim (ok (.Err user.CallError.ConnectionDoesNotExist, s)) fun row =>
        (fun status => (.Ok status, s)) <$> stream.status_of row) := by
  unfold Tcp.Insts.Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError.status
  congr 1
  funext found
  cases found <;> rfl

end TcpEffect
