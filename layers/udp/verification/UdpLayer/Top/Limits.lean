import FictionetLayerUdp

/-! # The settings UDP starts from when the user gives none

The one place proofs read `MIN_RECEIVE_BUFFER` and `HostConfig::ZERO`. -/

open Aeneas Aeneas.Std
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

/-- The data of the longest datagram that comes whole in an Ethernet frame, over IPv6. -/
theorem min_receive_buffer_val : MIN_RECEIVE_BUFFER.val = 1452 := by
  unfold MIN_RECEIVE_BUFFER
  rfl

/-- A host with no address, and no room for a datagram before it has one. -/
theorem zero_host (key : Std.Array U8 32#usize) :
    { memory.HostConfig.ZERO with ephemeral_key := key } =
      (⟨0#u32, 0#u128, 0#usize, 0#usize, key⟩ : memory.HostConfig) := by
  unfold memory.HostConfig.ZERO
  rfl

end UdpLayerTop
