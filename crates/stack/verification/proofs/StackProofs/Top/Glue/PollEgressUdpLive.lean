import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollCachedGuardsCore
import UdpLayer.Top.UnsendableDropped
import FictionetStack
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_failed_v6_loop
import Library

/-! UDP report draining keeps the readable table and the scheduler's
empty-queue and reservation guards. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
variable {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

namespace PrefixUdp

end PrefixUdp

end StackGlue.Poll
