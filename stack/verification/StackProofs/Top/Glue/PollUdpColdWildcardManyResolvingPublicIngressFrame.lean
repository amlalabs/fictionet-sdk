import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressSocket
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressFrame

/-! # One native frame while cold wildcards wait -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
variable {tagged : List (Usize × Udp.Host.PendingSend)}
variable {R MB : Usize} {D : Type}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

/-- The literal `Stack.deliver_frame`. Link and IP cross as in
`coldWildcardMany_ingress_lower_of_run`, and the sockets it returned have the
same queues, lookups and wildcards. -/
theorem coldWildcardResolving_deliver_configured_frame
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {before after : Socks} {start final : Stack R MB} {frame : Slice U8}
    {linkLog : List E} {linkHistory : List PollLinkEv}
    (link : pack.Rel₁ start.link linkLog linkHistory)
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpEv}
    (ip : IpNativeUnifiedRel cfg e4 g4 g6 six ctor start.ip ipLog ipHistory)
    (clock : start.ip.host.now.val ≤ callTime start.last_now)
    (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (run : Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after)) :
    ∃ linkEvents linkCrossed ipEvents ipCrossed events pulls,
      IngressLowerReturn (socketUpper tcp udp) pack cfg e4 g4 g6 six ctor start final before frame
        linkLog linkHistory ipLog ipHistory linkEvents linkCrossed ipEvents ipCrossed ∧
      ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after events pulls := by
  obtain ⟨linkEvents, linkCrossed, ipEvents, ipCrossed, lower⟩ :=
    coldWildcardMany_ingress_lower_of_run tcp udp pack hands link ip ipMtu clock run
  obtain ⟨_, _, events, pulls, _, _, done⟩ := udp_ingress_deliver_configured_frame tcp udp
    (coldWildcardResolving_socketUdpIngress (history := history) (tagged := tagged) tcp udp storage entries
      layerFacts before) pack hands link ip ipMtu clock
    ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm,
      .refl storage entries initial rfl⟩ run
  exact ⟨linkEvents, linkCrossed, ipEvents, ipCrossed, events, pulls, lower, done⟩

#print axioms coldWildcardResolving_deliver_configured_frame

end StackGlue.Poll
