import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressSocket
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressReceive

/-! # `Stack.deliver_frame` and `receive_frames` on the public history -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory}
variable {R MB : Usize} {D : Type}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

/-- The literal `Stack.deliver_frame`, from the Link and IP states of the lower
histories. The receipt is of the sockets it returned. -/
theorem publicSource_deliver_configured_frame
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀) (pack : LinkBundlePack linkBase mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {before after : Socks} {start final : Stack R MB} {frame : Slice U8}
    {linkLog : List E} {linkHistory : List PollLinkEv} (link : pack.Rel₁ start.link linkLog linkHistory)
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpEv}
    (ip : IpNativeUnifiedRel cfg e4 g4 g6 six ctor start.ip ipLog ipHistory)
    (clock : start.ip.host.now.val ≤ callTime start.last_now)
    (initial : history.OnRows udp c₀ facts₀ n before)
    (run : Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after)) :
    ∃ linkEvents linkCrossed ipEvents ipCrossed events pulls gained,
      IngressLowerReturn (socketUpper tcp udp) pack cfg e4 g4 g6 six ctor start final before frame
        linkLog linkHistory ipLog ipHistory linkEvents linkCrossed ipEvents ipCrossed ∧
      PublicSourceIngress udp c₀ facts₀ n history before after events pulls gained := by
  obtain ⟨linkEvents, linkCrossed, ipEvents, ipCrossed, lower⟩ :=
    coldWildcardMany_ingress_lower_of_run tcp udp pack hands link ip ipMtu clock run
  obtain ⟨_, _, events, gained, _, done⟩ := udp_ingress_deliver_configured_frame tcp udp
    (publicSource_socketUdpIngress (history := history) tcp udp storage entries layerFacts before) pack hands link ip
    ipMtu clock (l := history.ordinary) (h := [])
    ⟨[], [], (List.append_nil _).symm, .refl storage entries initial rfl⟩ run
  exact ⟨linkEvents, linkCrossed, ipEvents, ipCrossed, events, _, gained, lower, done⟩

/-- The literal finite `receive_frames`, from a Link state at its clock or behind
it. `frames` are the frames the device gave. -/
theorem publicSource_receive_frames_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (initial : history.OnRows udp c₀ facts₀ n before)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe events pulls gained, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor final.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      PublicSourceIngress udp c₀ facts₀ n history before after events pulls gained := by
  have actions := publicSource_socketUdpIngress (c₀ := c₀) (facts₀ := facts₀) (n := n) (history := history)
    tcp udp storage entries layerFacts before
  obtain ⟨frames, le, lhe, ie, ihe, _, _, trace, flag, lower', events, gained, _, done⟩ :=
    indexed_receive_frames_of_deliver (l := history.ordinary) (h := [])
      (Rel := fun set l pulls => ∃ events gained, l = history.ordinary ++ events ∧
        PublicSourceIngress udp c₀ facts₀ n history before set events pulls gained)
      (Lower := fun stack ll lh il ih => ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor stack target ll lh il ih)
      (fun lower live delivered => by
        rcases lower with staged | aligned
        · obtain ⟨le, lhe, ie, ihe, es, hs, link, ip, clock, live'⟩ :=
            indexed_staged_deliver_frame laws hands ipMtu actions staged live delivered
          exact ⟨le, lhe, ie, ihe, es, hs, .inr ⟨link, ip, clock⟩, live'⟩
        · obtain ⟨le, lhe, ie, ihe, lower⟩ := coldWildcardMany_ingress_lower_of_run tcp udp pack hands
            aligned.link aligned.ip ipMtu aligned.clock delivered
          obtain ⟨es, hs, live'⟩ := udp_ingress_deliver_configured_frame tcp udp actions pack hands
            aligned.link aligned.ip ipMtu aligned.clock live delivered
          exact ⟨le, lhe, ie, ihe, es, hs, .inr ⟨lower.link, lower.ip, lower.clock⟩, live'⟩)
      medium lower ⟨[], [], (List.append_nil _).symm, .refl storage entries initial rfl⟩ run
  exact ⟨frames, le, lhe, ie, ihe, events, _, gained, trace, flag, lower', done⟩

#print axioms publicSource_deliver_configured_frame
#print axioms publicSource_receive_frames_of_run

end StackGlue.Poll
