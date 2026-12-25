import FictionetLayerUdp

/-! # The public constants of UDP

The settings UDP starts from when the user gives none (`MIN_RECEIVE_BUFFER` and `HostConfig::ZERO`),
and the longest UDP datagrams over IPv4 and IPv6 (`LENGTH4_MAX` and `LENGTH6_MAX`). -/

open Aeneas Aeneas.Std
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

/-- The data of the longest datagram that comes whole in an Ethernet frame, over IPv6. -/
theorem min_receive_buffer_val : MIN_RECEIVE_BUFFER.val = 1452 := by
  unfold MIN_RECEIVE_BUFFER
  rfl

/-- The longest UDP datagram, header included, over IPv4. -/
theorem length4_max_val : LENGTH4_MAX.val = 65515 := by
  unfold LENGTH4_MAX
  rfl

/-- The longest UDP datagram, header included, over IPv6. -/
theorem length6_max_val : LENGTH6_MAX.val = 65535 := by
  unfold LENGTH6_MAX
  rfl

/-- A host with no address, and no room for a datagram before it has one. -/
theorem zero_host (key : Std.Array U8 32#usize) :
    { memory.HostConfig.ZERO with ephemeral_key := key } =
      (⟨0#u32, 0#u128, 0#usize, 0#usize, key⟩ : memory.HostConfig) := by
  unfold memory.HostConfig.ZERO
  rfl

#print axioms min_receive_buffer_val
#print axioms length4_max_val
#print axioms length6_max_val
#print axioms zero_host

end UdpLayerTop
