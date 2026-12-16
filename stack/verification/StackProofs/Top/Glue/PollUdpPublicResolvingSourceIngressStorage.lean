import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressRead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressSingle

/-! # Reads and arrivals of the public history on owned and on borrowed storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section Reads

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

variable (TM TE B G C O) in
/-- Both public reads, from any sockets a public history describes. -/
def PublicSourceReadsReturn (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop :=
  ∀ {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory} {set : Socks} {us' : UdpSocks}
    {handle : sockets.UdpHandle}, history.OnRows udp c₀ facts₀ n set →
    (∀ {answer}, sockets.udp_calls.UdpSockets.recv udp set.udp handle = ok (answer, us') →
      PublicSourceRecv udp c₀ facts₀ n history set handle us' answer) ∧
    ∀ {out out' answer}, sockets.udp_calls.UdpSockets.recv_slice udp set.udp handle out = ok (answer, us', out') →
      PublicSourceRecvSlice udp c₀ facts₀ n history set handle out us' out' answer

theorem publicSource_reads_owned (TM TE B G C O : Type) (boot : Bootstrap) :
    PublicSourceReadsReturn TM TE B G C O (vecUdpSocketsMemory boot) := by
  intro _ _ _ _ _ _ _ initial
  exact ⟨publicSource_recv_on_rows (vecUdpStorageLaws boot) initial,
    publicSource_recv_slice_on_rows (vecUdpStorageLaws boot) initial⟩

theorem publicSource_reads_borrowed (TM TE B G C O : Type) (boot : Bootstrap) :
    PublicSourceReadsReturn TM TE B G C O (borrowUdpSocketsMemory boot) := by
  intro _ _ _ _ _ _ _ initial
  exact ⟨publicSource_recv_on_rows (borrowUdpStorageLaws boot) initial,
    publicSource_recv_slice_on_rows (borrowUdpStorageLaws boot) initial⟩

end Reads

variable {R MB : Usize} {D E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {driver : device.Device D} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : Whole.Six} {ctor : Whole.State → Prop}

theorem public_source_ingress_single_owned (boot : Bootstrap) {receipts} (layerFacts : LayerFactsOf c₀ facts₀)
    (local_ : PublicSourceLocalLaws vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n receipts)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    PublicSourceIngressSingleReturns driver vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n receipts
      pack laws ipCfg e4 g4 g6 six ctor :=
  public_source_ingress_single (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot) layerFacts local_ pack laws hands
    ipMtu

theorem public_source_ingress_single_borrowed (boot : Bootstrap) {receipts} (layerFacts : LayerFactsOf c₀ facts₀)
    (local_ : PublicSourceLocalLaws borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n receipts)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    PublicSourceIngressSingleReturns driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n receipts
      pack laws ipCfg e4 g4 g6 six ctor :=
  public_source_ingress_single (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot) layerFacts local_ pack laws
    hands ipMtu

#print axioms publicSource_reads_owned
#print axioms publicSource_reads_borrowed
#print axioms public_source_ingress_single_owned
#print axioms public_source_ingress_single_borrowed

end StackGlue.Poll
