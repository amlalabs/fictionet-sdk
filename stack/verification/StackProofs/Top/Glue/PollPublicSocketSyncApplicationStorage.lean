import StackProofs.Top.Glue.PollPublicSocketSyncApplication

/-! # A public `sync_sockets` on owned and on borrowed storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D : Type} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem publicSync_owned_resolving (boot : Bootstrap) {before after : EgressState R MB D _ _ _ _ _ _ _ _ _ _ _ _}
    {history : ColdWildcardResolvingHistory} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall vecTcpSocketsMemory (vecUdpSocketsMemory boot) before after)
    (initial : history.At (vecUdpSocketsMemory boot) c₀ facts₀ n before.sockets) :
    ∃ final reports, PublicSyncResolving vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n history
        before after final reports ∧ final.At (vecUdpSocketsMemory boot) c₀ facts₀ n after.sockets :=
  call.resolving (vecUdpStorageLaws boot) vecTcpStorageLaws.rows (vecUdpSocketsMemory_addressesLawful boot)
    hSendFacts sources initial

theorem publicSync_borrowed_resolving (boot : Bootstrap) {before after : EgressState R MB D _ _ _ _ _ _ _ _ _ _ _ _}
    {history : ColdWildcardResolvingHistory} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) before after)
    (initial : history.At (borrowUdpSocketsMemory boot) c₀ facts₀ n before.sockets) :
    ∃ final reports, PublicSyncResolving borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n history
        before after final reports ∧ final.At (borrowUdpSocketsMemory boot) c₀ facts₀ n after.sockets :=
  call.resolving (borrowUdpStorageLaws boot) borrowTcpStorageLaws.rows (borrowUdpSocketsMemory_addressesLawful boot)
    hSendFacts sources initial

theorem publicSync_owned_ordinary (boot : Bootstrap) {before after : EgressState R MB D _ _ _ _ _ _ _ _ _ _ _ _}
    {history : ColdWildcardEgressHistory} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall vecTcpSocketsMemory (vecUdpSocketsMemory boot) before after)
    (initial : history.At (vecUdpSocketsMemory boot) c₀ facts₀ n before.sockets) :
    ∃ final reports, PublicSyncOrdinary vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n history
        before after final reports ∧ final.At (vecUdpSocketsMemory boot) c₀ facts₀ n after.sockets :=
  call.ordinary (vecUdpStorageLaws boot) vecTcpStorageLaws.rows (vecUdpSocketsMemory_addressesLawful boot)
    hSendFacts sources initial

theorem publicSync_borrowed_ordinary (boot : Bootstrap) {before after : EgressState R MB D _ _ _ _ _ _ _ _ _ _ _ _}
    {history : ColdWildcardEgressHistory} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) before after)
    (initial : history.At (borrowUdpSocketsMemory boot) c₀ facts₀ n before.sockets) :
    ∃ final reports, PublicSyncOrdinary borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n history
        before after final reports ∧ final.At (borrowUdpSocketsMemory boot) c₀ facts₀ n after.sockets :=
  call.ordinary (borrowUdpStorageLaws boot) borrowTcpStorageLaws.rows (borrowUdpSocketsMemory_addressesLawful boot)
    hSendFacts sources initial

#print axioms publicSync_owned_resolving
#print axioms publicSync_borrowed_resolving
#print axioms publicSync_owned_ordinary
#print axioms publicSync_borrowed_ordinary

end StackGlue.Poll
