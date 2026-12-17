import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressFailed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookup
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllLaw

/-! # Standalone `poll_ingress_single` with every call at the sockets proved

The three inputs of `public_source_ingress_single` are the slow sync, the socket
layer's `failed_v6` and `pull_all`. Each is proved from its native call, so what is
left to the caller is `configured`, for the `routes_due` the call entered. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The receipt of one slow sync, with the history it left. -/
def PublicSourceSyncedTo (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s : iface.InterfaceOf R MB) (history : PublicSourceHistory)
    (before : Socks) (final : PublicSourceHistory) (after : Socks) : Prop :=
  ∃ pre post esPre esPost oldAddrs,
    PublicSourceSynced tcp udp s before after c₀ facts₀ n history pre post esPre esPost oldAddrs ∧
    final = history.next
      (esPre ++ [.configured (.configure
          { s4 := before.udp.udp.source4, s6 := before.udp.udp.source6, addrs := oldAddrs
            z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 })] ++
        esPost ++ [.refresh (udpSyncLive s.stack)])
      (publicSourceSyncLog (udpSyncLive s.stack) before.udp.udp history.refusal pre post history.entries)
      ((publicSourceAfterDrops (publicSourceGone (pre ++ post)) history.entries).map
        (·.rechecked (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6 (udpSyncLive s.stack).addrs))
      none (history.lookups.left (publicSourceGone (pre ++ post)))

/-- The receipts of the three calls. -/
def publicSourceReceipts (R MB : Usize) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) :
    PublicSourceLocalReceipts R MB TM UM TE UE B G C O U P Rows Addr where
  Synced := PublicSourceSyncedTo tcp udp c₀ facts₀ n
  Failed := PublicSourceLookupRefused udp c₀ facts₀ n
  Pulled := PublicSourcePulledAll udp c₀ facts₀ n

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {driver : device.Device D}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : Whole.Six} {ctor : Whole.State → Prop}

theorem publicSource_local_laws
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp) (layerFacts : LayerFactsOf c₀ facts₀) :
    PublicSourceLocalLaws tcp udp c₀ facts₀ n (publicSourceReceipts R MB tcp udp c₀ facts₀ n) :=
  publicSource_local_laws_of_pull_all storage layerFacts.send_facts
    (fun sources initial run => by
      obtain ⟨pre, post, esPre, esPost, oldAddrs, synced⟩ :=
        publicSource_sync_sockets_slow_on_rows storage addresses layerFacts.send_facts sources initial run
      exact ⟨_, ⟨pre, post, esPre, esPost, oldAddrs, synced, rfl⟩, synced.at_, _, _, rfl, rfl⟩)
    (publicSource_socket_failed_v6 tcp udp storage entries)

/-- One native public `poll_ingress_single` from any reached history, on owned
storage. -/
theorem public_source_ingress_single_vec (boot : Bootstrap) (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    PublicSourceIngressSingleReturns driver vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n
      (publicSourceReceipts R MB vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n)
      pack laws ipCfg e4 g4 g6 six ctor :=
  public_source_ingress_single (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot) layerFacts
    (publicSource_local_laws (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
      (vecUdpSocketsMemory_addressesLawful boot) layerFacts) pack laws hands ipMtu

/-- The same on borrowed storage. -/
theorem public_source_ingress_single_borrow (boot : Bootstrap) (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    PublicSourceIngressSingleReturns driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n
      (publicSourceReceipts R MB borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n)
      pack laws ipCfg e4 g4 g6 six ctor :=
  public_source_ingress_single (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot) layerFacts
    (publicSource_local_laws (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
      (borrowUdpSocketsMemory_addressesLawful boot) layerFacts) pack laws hands ipMtu

#print axioms publicSource_local_laws
#print axioms public_source_ingress_single_vec
#print axioms public_source_ingress_single_borrow

end StackGlue.Poll
