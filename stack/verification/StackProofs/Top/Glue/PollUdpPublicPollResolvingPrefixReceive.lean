import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressSocket
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull

/-! # The native receive loop while cold wildcards wait, with its device frames -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `coldWildcardResolving_receive_frames_of_run` with the frames named in the Link
history too: they are the ones the device gave, in order, and IP sent none. -/
theorem coldWildcardResolving_receive_device_frames
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {tagged : List (Usize × Udp.Host.PendingSend)} (layerFacts : LayerFactsOf c₀ facts₀)
    {R MB : Usize} {D E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe events pulls, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor final.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after events pulls ∧
      linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) ∧ IpEvDeltaNoUnit ihe := by
  have actions := coldWildcardResolving_socketUdpIngress (c₀ := c₀) (facts₀ := facts₀) (n := n)
    (history := history) (tagged := tagged) tcp udp storage entries layerFacts before
  obtain ⟨frames, le, lhe, ie, ihe, _, _, trace, flag, lower', ⟨events, pulls, _, _, done⟩, device, quiet⟩ :=
    indexed_receive_link_device_frames_with_ip_delta
      (l := history.base.events.ordinary) (h := history.base.events.pulls)
      (Rel := fun set l h => ∃ events pulls, l = history.base.events.ordinary ++ events ∧
        h = history.base.events.pulls ++ pulls ∧
        ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before set events pulls)
      (Lower := fun stack ll lh il ih => ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor stack target ll lh il ih)
      (Delta := IpEvDeltaNoUnit) (by simp [IpEvDeltaNoUnit]) IpEvDeltaNoUnit.append
      (fun {start final _ _ _ ll lh il ih _ _} lower live delivered => by
        -- A Link behind its clock takes the frame as the one at its clock does.
        obtain ⟨link, aligned, delivered⟩ : ∃ link,
            ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor { start with link } ll lh il ih ∧
            Stack.deliver_frame (socketUpper tcp udp) { start with link } _ _ = ok (final, _) := by
          rcases lower with staged | aligned
          · rw [deliver_frame_eq_of_link_arrive_eq (laws.arrive_bridge _ staged.link staged.targetTime)] at delivered
            exact ⟨_, ⟨laws.at_target staged.link, staged.ip, staged.clock⟩, delivered⟩
          · exact ⟨start.link, aligned, delivered⟩
        obtain ⟨le, lhe, ie, ihe, lower⟩ := coldWildcardMany_ingress_lower_of_run tcp udp pack hands
          aligned.link aligned.ip ipMtu aligned.clock delivered
        obtain ⟨es, hs, live'⟩ := udp_ingress_deliver_configured_frame tcp udp actions pack hands
          aligned.link aligned.ip ipMtu aligned.clock live delivered
        exact ⟨le, lhe, ie, ihe, es, hs, .inr ⟨lower.link, lower.ip, lower.clock⟩, live',
          lower.crossed.device_frame, lower.crossed.ip_no_unit⟩)
      medium lower
      ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm, .refl storage entries initial rfl⟩ run
  exact ⟨frames, le, lhe, ie, ihe, events, pulls, trace, flag, lower', done, device, quiet⟩

#print axioms coldWildcardResolving_receive_device_frames

end StackGlue.Poll
