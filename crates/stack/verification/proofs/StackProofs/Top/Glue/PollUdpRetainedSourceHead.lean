import StackProofs.Top.Glue.PollUdpRetainedSourceNativeRow
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Effect.Unsendable
import StackProofs.Top.Glue.UdpStackHolds
import UdpLayer.Top.Pull

/-! Short names for UDP's `prepare`, `emit`, `unsent`, `deferred` and `waiting_for_v6`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceHead

variable {UM U P Rows Addr : Type}
abbrev udpPrepare (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem
abbrev udpEmit (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem
abbrev udpUnsent (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem
abbrev udpDeferred (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem
abbrev udpWaitingV6 (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem

end RetainedSourceHead

end StackGlue.Poll
