import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError_takes

/-! Calls are carried out or refused immediately.
`calls_takes_eq` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

theorem calls_takes_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName)
    (call : fictionet_interface_streams.Call Unit) :
    Tcp.Insts.Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError.takes mem s slot call = ok true := by
  unfold Tcp.Insts.Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError.takes
  rfl

end TcpEffect
