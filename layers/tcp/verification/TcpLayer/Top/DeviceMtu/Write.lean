import Library
import TcpLayer.Effect.Tcp.SetDeviceMtu

/-! # What `Tcp::set_device_mtu` does -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpDeviceMtu

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `Tcp.set_device_mtu` always succeeds and updates only `device_mtu`. -/
theorem tcp_set_device_mtu_eq {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} :
    Tcp.set_device_mtu mem s newMtu = ok s' ↔ s' = { s with device_mtu := newMtu } := by
  rw [TcpEffect.Tcp.set_device_mtu_eq]
  exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩

#print axioms tcp_set_device_mtu_eq

end TcpDeviceMtu
