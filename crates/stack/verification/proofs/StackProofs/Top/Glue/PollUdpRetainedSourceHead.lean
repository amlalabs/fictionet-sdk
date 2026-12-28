import StackProofs.Top.Glue.PollUdpRetainedSourceNativeRow
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Effect.Unsendable
import StackProofs.Top.Glue.UdpStackHolds
import UdpLayer.Top.PullIdle

/-! Standalone head-selection primitive, native source/wait predicates,
downstream `emit`/`unsent`/`deferred` outcomes, and `RetainedCheckSourcesReceipt`
selection bridge for retained queued UDP sends after `Udp.check_sources`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceHead

variable {UM U P Rows Addr : Type}
abbrev udpPrepare (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem
abbrev udpEmit (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
abbrev udpUnsent (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem
abbrev udpDeferred (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem

end RetainedSourceHead

end StackGlue.Poll
