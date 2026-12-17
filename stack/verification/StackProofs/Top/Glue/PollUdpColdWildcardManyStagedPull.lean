import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedReceive
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicPullLower
import StackProofs.Top.Glue.PollConfiguredNativeEntryParts

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerRfc Machines.Storage
open StackEffect.StorageSliceVec
open IpLayerTop FictionetSpec.Ip.Host Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}

/-- The staged or clock-aligned lower history at an actual native boundary. -/
def ColdWildcardLowerAt (pack : LinkBundlePack linkBase mtu E)
    (laws : LinkStagedClockLaws R MB pack.Rel₁) (cfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop) (stack : Stack R MB) (target : U64)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) : Prop :=
  ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor stack target ll lh il ih ∨
  ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor stack ll lh il ih

private theorem drain_link_up_clock_same
    {S : Type} {upper : Upper S} {before after : S} {start final : Stack R MB}
    (run : Stack.drain_link_up upper start before = ok (final, after)) :
    final.last_now = start.last_now := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, sockets⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
  obtain rfl := (Library.ok_pair_inj run).1
  rw [StackEffect.sync_link_due_eq] at due
  split at due <;> cases Library.ok_inj due <;> rfl

theorem ColdWildcardStagedLower.drain_link_up_device_frames_ip_delta
    {S : Type} {upper : Upper S} {before after : S} {start final : Stack R MB} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe := by
  rcases laws.pull_bridge live.link live.targetTime with idle | actual
  · obtain ⟨link, ip, _, _⟩ := drain_link_up_idle_keeps_layers idle run
    have clock := drain_link_up_clock_same run
    refine ⟨[], [], [], [], Or.inl ?_, rfl, by simp [IpEvDeltaNoUnit]⟩
    simp only [List.append_nil]
    exact ⟨link.symm ▸ live.link, clock.symm ▸ live.targetTime,
      ip.symm ▸ live.ip, by simpa only [ip, clock] using live.clock⟩
  · have shifted := drain_link_up_of_first_pull_eq actual run
    have nowAligned : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor
        {start with link := laws.atTarget start.link target} ll lh il ih :=
      ⟨laws.at_target live.link, live.ip, live.clock⟩
    obtain ⟨le, lhe, ie, ihe, result, frames, ipDelta⟩ := nowAligned.drain_link_up_device_frames_ip_delta hands ipMtu shifted
    exact ⟨le, lhe, ie, ihe, Or.inr result, frames, ipDelta⟩

theorem ColdWildcardStagedLower.drain_link_up_device_frames
    {S : Type} {upper : Upper S} {before after : S} {start final : Stack R MB} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] := by
  obtain ⟨le, lhe, ie, ihe, reached, frames, _⟩ :=
    live.drain_link_up_device_frames_ip_delta hands ipMtu run
  exact ⟨le, lhe, ie, ihe, reached, frames⟩

theorem ColdWildcardStagedLower.drain_link_up
    {S : Type} {upper : Upper S} {before after : S} {start final : Stack R MB} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) := by
  obtain ⟨le, lhe, ie, ihe, reached, _⟩ := live.drain_link_up_device_frames hands ipMtu run
  exact ⟨le, lhe, ie, ihe, reached⟩

theorem ColdWildcardStagedLower.sync6
    {start final : Stack R MB} {changed : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (run : Stack.sync6 start = ok (changed, final)) :
    ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor final target ll lh il ih := by
  rw [StackGlue.sync6_readback_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases (Library.ok_pair_inj run).2
    exact live
  · obtain ⟨_, copy, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    obtain ⟨link, ip, _, time, _, _⟩ := copied_preserves_layers copy
    exact ⟨link.symm ▸ live.link, time.symm ▸ live.targetTime,
      ip.symm ▸ live.ip, by simpa only [ip, time] using live.clock⟩

theorem ColdWildcardLowerAt.ip
    {stack : Stack R MB} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor stack target ll lh il ih) :
    IpNativeUnifiedRel cfg e4 g4 g6 six ctor stack.ip il ih :=
  live.elim ColdWildcardStagedLower.ip ColdWildcardIngressLower.ip

theorem ColdWildcardLowerAt.drain_link_up_device_frames_ip_delta
    {S : Type} {upper : Upper S} {before after : S} {start final : Stack R MB} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe := by
  rcases live with staged | aligned
  · exact staged.drain_link_up_device_frames_ip_delta hands ipMtu run
  · obtain ⟨le, lhe, ie, ihe, next, frames, ipDelta⟩ := aligned.drain_link_up_device_frames_ip_delta hands ipMtu run
    exact ⟨le, lhe, ie, ihe, Or.inr next, frames, ipDelta⟩

theorem ColdWildcardLowerAt.drain_link_up_device_frames
    {S : Type} {upper : Upper S} {before after : S} {start final : Stack R MB} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] := by
  obtain ⟨le, lhe, ie, ihe, reached, frames, _⟩ :=
    live.drain_link_up_device_frames_ip_delta hands ipMtu run
  exact ⟨le, lhe, ie, ihe, reached, frames⟩

theorem ColdWildcardLowerAt.drain_link_up
    {S : Type} {upper : Upper S} {before after : S} {start final : Stack R MB} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) := by
  obtain ⟨le, lhe, ie, ihe, reached, _⟩ := live.drain_link_up_device_frames hands ipMtu run
  exact ⟨le, lhe, ie, ihe, reached⟩

theorem ColdWildcardLowerAt.sync6
    {start final : Stack R MB} {changed : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (run : Stack.sync6 start = ok (changed, final)) :
    ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor final target ll lh il ih :=
  live.elim (fun staged => Or.inl (staged.sync6 run)) (fun aligned => Or.inr (aligned.sync6 run))

section NativePull

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem coldWildcardMany_staged_public_pull_device_frames_ip_delta
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    {history : ColdWildcardEgressHistory} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.stack)
    (initial : history.At udp c₀ facts₀ n before)
    (run : iface.InterfaceOf.pull_phase tcp udp start before = ok (quiet, final, after)) :
    history.Reaches udp c₀ facts₀ n after ∧ StackUdpSourcesValid final.stack ∧
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final.stack target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe := by
  obtain ⟨valid', udp', lower, afterLink, changed, pulled, drain, _, sync, _, _⟩ :=
    coldWildcardMany_public_pull_phase_of_run storage entries addresses hSendFacts valid
      (fun path copy => by
        rcases path with rfl | ⟨_, native⟩
        · exact live.ip.stack_copied_udpSourcesValid copy
        · obtain ⟨_, _, _, _, reached⟩ := live.drain_link_up hands ipMtu native
          exact reached.ip.stack_copied_udpSourcesValid copy)
      run initial
  refine ⟨udp', valid', ?_⟩
  split at drain
  · obtain ⟨le, lhe, ie, ihe, reached, frames, ipDelta⟩ := live.drain_link_up_device_frames_ip_delta hands ipMtu drain
    exact ⟨le, lhe, ie, ihe, reached.sync6 sync, frames, ipDelta⟩
  · obtain rfl := (Library.ok_pair_inj drain).1
    exact ⟨[], [], [], [], by simpa using live.sync6 sync, rfl, by simp [IpEvDeltaNoUnit]⟩

theorem coldWildcardMany_staged_public_pull_device_frames
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    {history : ColdWildcardEgressHistory} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.stack)
    (initial : history.At udp c₀ facts₀ n before)
    (run : iface.InterfaceOf.pull_phase tcp udp start before = ok (quiet, final, after)) :
    history.Reaches udp c₀ facts₀ n after ∧ StackUdpSourcesValid final.stack ∧
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final.stack target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] := by
  obtain ⟨udpOut, validOut, le, lhe, ie, ihe, reached, frames, _⟩ :=
    coldWildcardMany_staged_public_pull_device_frames_ip_delta
      storage entries addresses hSendFacts hands ipMtu live valid initial run
  exact ⟨udpOut, validOut, le, lhe, ie, ihe, reached, frames⟩

theorem coldWildcardMany_staged_public_pull_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    {history : ColdWildcardEgressHistory} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.stack)
    (initial : history.At udp c₀ facts₀ n before)
    (run : iface.InterfaceOf.pull_phase tcp udp start before = ok (quiet, final, after)) :
    history.Reaches udp c₀ facts₀ n after ∧ StackUdpSourcesValid final.stack ∧
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final.stack target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) := by
  obtain ⟨udpOut, validOut, le, lhe, ie, ihe, reached, _⟩ :=
    coldWildcardMany_staged_public_pull_device_frames storage entries addresses hSendFacts hands ipMtu live valid initial run
  exact ⟨udpOut, validOut, le, lhe, ie, ihe, reached⟩

end NativePull

#print axioms coldWildcardMany_staged_public_pull_device_frames
#print axioms ColdWildcardStagedLower.drain_link_up
#print axioms ColdWildcardStagedLower.sync6
#print axioms coldWildcardMany_staged_public_pull_of_run

end StackGlue.Poll
