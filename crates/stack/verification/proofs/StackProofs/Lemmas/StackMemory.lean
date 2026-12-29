import RfcFormIpCalls.Memory

/-! # Stack storage aliases -/

open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackEffect

abbrev StackIp (im : IpMemory) := im.State

abbrev stackMem (im : IpMemory) := im.mem

end StackEffect
