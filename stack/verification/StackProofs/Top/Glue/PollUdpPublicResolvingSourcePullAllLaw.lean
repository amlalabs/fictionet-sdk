import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAll
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressSingle

/-! # `pull_all` as the input `pulled` of the standalone ingress poll -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The three inputs of `public_source_ingress_single`, from the laws of the two
other calls. `pulled` is proved, with `PublicSourcePulledAll` as its receipt. -/
theorem publicSource_local_laws_of_pull_all {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {Synced : iface.InterfaceOf R MB → PublicSourceHistory → Socks → PublicSourceHistory → Socks → Prop}
    {Failed : U64 → U64 → PublicSourceHistory → Socks → PublicSourceHistory → Socks → Prop}
    (storage : UdpStorageLaws (udpMemOf udp)) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sync : ∀ {s : iface.InterfaceOf R MB} {history : PublicSourceHistory} {before after : Socks},
      StackUdpSourcesValid s.stack → history.OnRows udp c₀ facts₀ n before →
      iface.InterfaceOf.sync_sockets_slow tcp udp s before = ok after →
      ∃ final, Synced s history before final after ∧ final.OnRows udp c₀ facts₀ n after ∧ history.Grows final)
    (failed : PublicSourceFailedLaw tcp udp c₀ facts₀ n Failed) :
    PublicSourceLocalLaws tcp udp c₀ facts₀ n ⟨Synced, Failed, PublicSourcePulledAll udp c₀ facts₀ n⟩ where
  sync := sync
  failed := failed
  pulled initial _ run := publicSource_pull_all_on_rows storage sendFacts initial run

#print axioms publicSource_local_laws_of_pull_all

end StackGlue.Poll
