import StackProofs.Top.Glue.PollCachedGuardsCore
import TcpLayer.Top.DeviceMtu.Write

/-! # A new device MTU leaves TCP's reasons for quiet and its cached due time -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open TcpDeviceMtu

set_option autoImplicit false

namespace StackGlue.Poll

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `Tcp.set_device_mtu` preserves `TcpQuietReason` verbatim. -/
theorem tcp_set_device_mtu_keeps_tcpQuietReason {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} {now : U64}
    (run : Tcp.set_device_mtu mem s newMtu = ok s') (quiet : TcpQuietReason mem s now) :
    TcpQuietReason mem s' now := by
  rw [tcp_set_device_mtu_eq] at run; subst run; exact quiet

/-- `Tcp.set_device_mtu` preserves `TcpDueCacheOk` verbatim. -/
theorem tcp_set_device_mtu_keeps_tcpDueCacheOk {TE : Type} {tcp : sockets.TcpMemory M TE Bf Rn Rw Ow}
    {ts : sockets.tcp.TcpSockets M TE Bf Rn Rw Ow} {s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} {now : U64}
    (run : Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst ts.host newMtu = ok s')
    (cache : TcpDueCacheOk tcp ts now) : TcpDueCacheOk tcp { ts with host := s' } now := by
  rw [tcp_set_device_mtu_eq] at run; subst run; exact cache

#print axioms tcp_set_device_mtu_keeps_tcpQuietReason
#print axioms tcp_set_device_mtu_keeps_tcpDueCacheOk

end StackGlue.Poll
