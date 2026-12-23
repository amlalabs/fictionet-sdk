import StackProofs.Top.Glue.PollPublicSocketSyncApplication

/-! # A public `sync_sockets` on owned and on borrowed storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D : Type} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem publicSync_owned_resolving (boot : Bootstrap) {before after : EgressState R MB D _ _ _ _ _ _ _ _ _ _ _ _}
    {history : ColdWildcardResolvingHistory}
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall vecTcpSocketsMemory (vecUdpSocketsMemory boot) before after)
    (initial : history.At (vecUdpSocketsMemory boot) c₀ facts₀ n before.sockets) :
    ∃ final, PublicSyncResolving vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n history
        before after final ∧ final.At (vecUdpSocketsMemory boot) c₀ facts₀ n after.sockets :=
  call.resolving (vecUdpStorageLaws boot) vecTcpStorageLaws.rows (vecUdpSocketsMemory_addressesLawful boot)
    sources initial

theorem publicSync_borrowed_resolving (boot : Bootstrap) {before after : EgressState R MB D _ _ _ _ _ _ _ _ _ _ _ _}
    {history : ColdWildcardResolvingHistory}
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) before after)
    (initial : history.At (borrowUdpSocketsMemory boot) c₀ facts₀ n before.sockets) :
    ∃ final, PublicSyncResolving borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n history
        before after final ∧ final.At (borrowUdpSocketsMemory boot) c₀ facts₀ n after.sockets :=
  call.resolving (borrowUdpStorageLaws boot) borrowTcpStorageLaws.rows (borrowUdpSocketsMemory_addressesLawful boot)
    sources initial

theorem publicSync_owned_ordinary (boot : Bootstrap) {before after : EgressState R MB D _ _ _ _ _ _ _ _ _ _ _ _}
    {history : ColdWildcardEgressHistory}
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall vecTcpSocketsMemory (vecUdpSocketsMemory boot) before after)
    (initial : history.At (vecUdpSocketsMemory boot) c₀ facts₀ n before.sockets) :
    ∃ final, PublicSyncOrdinary vecTcpSocketsMemory (vecUdpSocketsMemory boot) history
        before after final ∧ final.At (vecUdpSocketsMemory boot) c₀ facts₀ n after.sockets :=
  call.ordinary (vecUdpStorageLaws boot) vecTcpStorageLaws.rows (vecUdpSocketsMemory_addressesLawful boot)
    sources initial

theorem publicSync_borrowed_ordinary (boot : Bootstrap) {before after : EgressState R MB D _ _ _ _ _ _ _ _ _ _ _ _}
    {history : ColdWildcardEgressHistory}
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) before after)
    (initial : history.At (borrowUdpSocketsMemory boot) c₀ facts₀ n before.sockets) :
    ∃ final, PublicSyncOrdinary borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) history
        before after final ∧ final.At (borrowUdpSocketsMemory boot) c₀ facts₀ n after.sockets :=
  call.ordinary (borrowUdpStorageLaws boot) borrowTcpStorageLaws.rows (borrowUdpSocketsMemory_addressesLawful boot)
    sources initial

#print axioms publicSync_owned_resolving
#print axioms publicSync_borrowed_resolving
#print axioms publicSync_owned_ordinary
#print axioms publicSync_borrowed_ordinary

end StackGlue.Poll
