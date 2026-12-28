import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import UdpLayer.Step.Prepare
import UdpLayer.Top.NamedSource

/-! Native UDP `prepare` and prepared-datagram `SendableOut` bridge on
`RetainedUdpBundleState` over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedPrepare

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem

private abbrev uRowsPr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native prepared-datagram witness for `RetainedUdpBundleState`, pairing
`Ready` with the `Udp.sendable = ok true` witness on ordinary entries. -/
structure RetainedReady (mem : memory.Memory UM U P Rows Addr) (s1 : UdpState) (n : Usize)
    (hd : fictionet_core.layer.Header Rd) : Prop where
  ready : Ready mem s1 n hd
  sendable : ∀ at' sock met pay m rest,
    s1.chosen = at' → (uRowsPr mem).row s1.rows at' = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay →
    (unspecOf m.entry && acquiringOf s1.bootstrap.mode) = false →
    Udp.sendable mem s1 m = ok true

end RetainedPrepare

end StackGlue.Poll
