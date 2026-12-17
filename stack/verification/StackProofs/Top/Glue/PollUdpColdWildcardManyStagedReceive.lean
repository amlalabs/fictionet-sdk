import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedLink
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicReceive

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

private theorem staged_receive_frame
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {Rel : Socks → List RetainedUdpEvent → List UdpPullHistoryItem → Prop}
    (actions : SocketUdpIngress tcp udp Rel)
    {start final : Stack R MB} {before after : Socks} {frame : Slice U8} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start target ll lh il ih ∨
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start ll lh il ih)
    (udpLive : Rel before l h)
    (run : Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after)) :
    ∃ le lhe ie ihe es hs,
      (ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor final target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∨
        ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe)) ∧
      Rel after (l ++ es) (h ++ hs) := by
  rcases lower with staged | aligned
  · obtain ⟨le, lhe, ie, ihe, es, hs, link, ip, clock, udp'⟩ :=
      indexed_staged_deliver_frame laws hands ipMtu actions staged udpLive run
    exact ⟨le, lhe, ie, ihe, es, hs, Or.inr ⟨link, ip, clock⟩, udp'⟩
  · obtain ⟨le, lhe, ie, ihe, lower'⟩ := coldWildcardMany_ingress_lower_of_run tcp udp pack hands
      aligned.link aligned.ip ipMtu aligned.clock run
    obtain ⟨es, hs, udp'⟩ := udp_ingress_deliver_configured_frame tcp udp actions
      pack hands aligned.link aligned.ip ipMtu aligned.clock udpLive run
    exact ⟨le, lhe, ie, ihe, es, hs, Or.inr ⟨lower'.link, lower'.ip, lower'.clock⟩, udp'⟩

/-- Receive applies the real staged arrival bridge on the first delivered
frame. With no delivery the native loop can keep the staged Link clock. -/
theorem coldWildcardMany_staged_public_receive_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf cfg facts)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {history : ColdWildcardEgressHistory}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (udpLive : history.At udp cfg facts n before)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      (ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor final.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∨
        ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final.stack
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe)) ∧
      ({history with events := history.events.append ⟨es, hs, []⟩} : ColdWildcardEgressHistory).At
        udp cfg facts n after := by
  let Lower : Stack R MB → List E → List PollLinkEv → List IpNativeRoutedEv → List IpEv → Prop :=
    fun stack ll lh il ih =>
      ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor stack target ll lh il ih ∨
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor stack ll lh il ih
  obtain ⟨count, state⟩ := udpLive
  have named := (receive_frames_keeps_udp_count entries medium run).trans count
  rcases state with normal | owing
  · obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', socket'⟩ :=
      indexed_receive_frames_of_deliver (Lower := Lower)
        (Rel := fun ss l h => ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst
          cfg facts n ss.udp.udp l h history.tracked history.refusal history.events.wildcards)
        (staged_receive_frame (target := target) pack laws hands ipMtu
          (coldWildcardMany_socketUdpIngress tcp udp storage entries layerFacts))
        medium (Or.inl lower) normal run
    refine ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', named, Or.inl ?_⟩
    simpa only [ColdWildcardEgressEvents.append, List.append_nil] using socket'
  · obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', socket'⟩ :=
      indexed_receive_frames_of_deliver (Lower := Lower)
        (Rel := fun ss l h => ∃ q tagged, ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst
          cfg facts n ss.udp.udp l h q tagged history.tracked history.refusal)
        (staged_receive_frame (target := target) pack laws hands ipMtu
          (coldWildcardManyOwing_socketUdpIngress tcp udp storage entries layerFacts))
        medium (Or.inl lower) owing run
    exact ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', named, Or.inr socket'⟩

#print axioms coldWildcardMany_staged_public_receive_of_run

end StackGlue.Poll
