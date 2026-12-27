import TcpLayer.Effect.Tcp.New
import TcpLayer.Lemmas.Start.KeyedStart

/-! # The buffer sizes a TCP host tells

`Tcp::buffer_sizes` of a new host tells the configured sizes, and neither the key for cookies nor the
device MTU changes the answer. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem new_buffer_sizes {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} (made : Tcp.new mem config arenas key = ok (some s)) :
    Tcp.buffer_sizes mem s = ok { receive_bytes := config.receive_bytes, send_bytes := config.send_bytes } := by
  obtain ⟨-, -, -, -, -, ⟨_, -, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  rfl

theorem installs_buffer_sizes {s t : Tcp M Bf Rn Rw Ow} {cookieKey : Option TcpCookieKey}
    (installed : TcpLayerTopStart.InstallsCookieKey mem s t cookieKey) :
    Tcp.buffer_sizes mem t = Tcp.buffer_sizes mem s := by
  cases cookieKey with
  | none => exact congrArg _ installed
  | some _ =>
    cases Library.ok_inj ((TcpEffect.set_cookie_key_eq _ _ _).symm.trans installed)
    rfl

theorem set_device_mtu_buffer_sizes (s : Tcp M Bf Rn Rw Ow) (mtu : U32) :
    Tcp.buffer_sizes mem { s with device_mtu := mtu } = Tcp.buffer_sizes mem s := rfl

end TcpTop
