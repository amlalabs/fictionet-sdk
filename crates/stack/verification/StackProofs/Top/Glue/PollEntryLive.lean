import StackProofs.Top.Glue.PollEntryPrefix
import StackProofs.Top.Glue.PollCachedGuardsCore
import StackProofs.Effect.Stack.ConfigGen

/-! Entry facts carried across clock changes and IPv4 bootstrap refreshes.
The layer invariant may depend on all four joined layers. The socket
scheduler also reads the cached TCP deadline and the UDP table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P D A
local notation "Layers" => Joined R MB TM UM B G C O U P D A

/-- The deadline must justify any legal poll before it expires. Once
expired, the scheduler runs TCP. -/
structure PrefixLive
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)
    (layers : Layers → Prop) (s : iface.InterfaceOf R MB) (ss : Socks)
    (control : Control) (joined : Layers) : Prop where
  related : Related s ss control joined
  invariant : layers joined
  cache : ∀ tick : U64, s.stack.last_now.val ≤ tick.val → tick ≤ facade.MAX_INSTANT_MS →
    TcpDueCacheOk tcp ss.tcp tick
  udpCount : ∃ n, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
    ss.udp.udp.rows = ok n
  udpNoNamed : UdpNoNamedEmpty udp ss.udp

end StackGlue.Poll
