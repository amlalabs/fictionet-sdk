import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookup

/-! # The slow sync on owned and on borrowed sockets

`publicSource_sync_sockets_slow_on_rows` at the two storages the library has. No storage
premise is left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem vec_publicSource_sync_sockets_slow {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    (boot : Bootstrap) {history : PublicSourceHistory} {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM _ TE B G C O _ _ _ _ _}
    (sources : StackUdpSourcesValid s.stack) (initial : history.OnRows (vecUdpSocketsMemory boot) c₀ facts₀ n ss)
    (run : iface.InterfaceOf.sync_sockets_slow tcp (vecUdpSocketsMemory boot) s ss = ok ss') :
    PublicSourceSynced tcp (vecUdpSocketsMemory boot) s ss ss' c₀ facts₀ n history :=
  publicSource_sync_sockets_slow_on_rows (vecUdpStorageLaws boot) (vecUdpSocketsMemory_addressesLawful boot)
    sources initial run

theorem borrow_publicSource_sync_sockets_slow {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    (boot : Bootstrap) {history : PublicSourceHistory} {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM _ TE B G C O _ _ _ _ _}
    (sources : StackUdpSourcesValid s.stack) (initial : history.OnRows (borrowUdpSocketsMemory boot) c₀ facts₀ n ss)
    (run : iface.InterfaceOf.sync_sockets_slow tcp (borrowUdpSocketsMemory boot) s ss = ok ss') :
    PublicSourceSynced tcp (borrowUdpSocketsMemory boot) s ss ss' c₀ facts₀ n history :=
  publicSource_sync_sockets_slow_on_rows (borrowUdpStorageLaws boot) (borrowUdpSocketsMemory_addressesLawful boot)
    sources initial run

#print axioms vec_publicSource_sync_sockets_slow
#print axioms borrow_publicSource_sync_sockets_slow

end StackGlue.Poll
