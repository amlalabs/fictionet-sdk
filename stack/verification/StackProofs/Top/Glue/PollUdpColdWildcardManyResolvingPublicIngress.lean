import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressReceive
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressNotice

/-! # Received frames, then the link notices, while cold wildcards wait -/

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
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

/-- The literal receive loop, then the notice part of the native pull on the
stack and sockets it returned. A wildcard or ordinary packet leaves only when the
lookup it waits for fails. -/
theorem coldWildcardResolving_public_receive_then_notices
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {isIp acquiring : Bool} {driver : device.Device D}
    {start reached : iface.InterfaceOf R MB} {final : Stack R MB} {tick : time.Instant} {d d' : D}
    {before middle after : Socks} {received : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (receive : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, reached, d', middle))
    (notices : (if reached.stack.link.owed_up_len > 0#usize || reached.stack.last_now ≥ reached.stack.link_due
      then Stack.drain_link_up (socketUpper tcp udp) reached.stack middle
      else ok (reached.stack, middle)) = ok (final, after)) :
    ∃ frames events pulls history' tagged' reports le lhe le' lhe' ie ihe,
      RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before middle events pulls ∧
      ColdWildcardResolvingNoticePhase tcp udp c₀ facts₀ n reached.stack
        (history.next ⟨events, pulls, []⟩ history.base.tracked history.base.refusal history.lookups []) tagged
        middle final history' tagged' after reports ∧
      (∀ sizes, UdpEntriesNoted udp before.udp after.udp (udpHistoryNotes pulls ++ udpReportNotes sizes reports)) ∧
      history'.AtQueued udp c₀ facts₀ n after tagged' ∧
      ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor final target
        (ll ++ le ++ le') (lh ++ lhe ++ lhe') (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe' = [] := by
  obtain ⟨frames, le, lhe, ie, ihe, events, pulls, trace, flag, lower', done⟩ :=
    coldWildcardResolving_receive_frames_of_run tcp udp storage entries layerFacts pack laws hands ipMtu
      medium lower initial receive
  split at notices
  · obtain ⟨link, ip, history', tagged', reports, steps, settled⟩ :=
      coldWildcardResolving_drain_link_up_steps tcp udp storage entries done.at_ notices
    obtain ⟨le', lhe', ie', ihe', last, noWire⟩ := lower'.drain_link_up_device_frames hands ipMtu notices
    refine ⟨frames, events, pulls, history', tagged', reports, le, lhe, le', lhe', ie ++ ie', ihe ++ ihe', trace, flag,
      done, .drained steps settled, fun sizes => done.entries.trans (steps.entries entries sizes), steps.at_, ?_, noWire⟩
    simpa only [List.append_assoc] using last
  · rename_i idle
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj notices
    refine ⟨frames, events, pulls, _, tagged, [], le, lhe, [], [], ie, ihe, trace, flag, done,
      .quiet (Bool.eq_false_iff.mpr idle) done.at_, ?_, done.at_, ?_, rfl⟩
    · exact fun _ => by simpa [udpReportNotes] using done.entries
    · simpa only [List.append_nil] using lower'

#print axioms coldWildcardResolving_public_receive_then_notices

end StackGlue.Poll
