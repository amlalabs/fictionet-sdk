import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicPullLower
import StackProofs.Top.Glue.PollConfiguredNativeEntryParts

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerRfc Machines.Storage
open StackEffect.StorageSliceVec
open IpLayerTop FictionetSpec.Ip.Host Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {E : Type} {linkBase : lm.State} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws lm im pack.Rel₁}

/-- The staged or clock-aligned lower history at an actual native boundary. -/
def ColdWildcardLowerAt (pack : LinkBundlePack linkBase mtu E)
    (laws : LinkStagedClockLaws lm im pack.Rel₁) (cfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (stack : stackOn! lm im) (target : U64)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) : Prop :=
  ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor stack target ll lh il ih ∨
  ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor stack ll lh il ih

private theorem drain_link_up_clock_same
    {S : Type} {upper : Upper S} {before after : S} {start final : stackOn! lm im}
    (run : Stack.drain_link_up lm.mem im.mem upper start before = ok (final, after)) :
    final.last_now = start.last_now := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, sockets⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
  obtain rfl := (Library.ok_pair_inj run).1
  rw [StackEffect.sync_link_due_eq] at due
  split at due <;> cases Library.ok_inj due <;> rfl

theorem ColdWildcardStagedLower.drain_link_up_device_frames_ip_delta
    {S : Type} {upper : Upper S} {before after : S} {start final : stackOn! lm im} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up lm.mem im.mem upper start before = ok (final, after)) :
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
    {S : Type} {upper : Upper S} {before after : S} {start final : stackOn! lm im} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up lm.mem im.mem upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] := by
  obtain ⟨le, lhe, ie, ihe, reached, frames, _⟩ :=
    live.drain_link_up_device_frames_ip_delta hands ipMtu run
  exact ⟨le, lhe, ie, ihe, reached, frames⟩

theorem ColdWildcardStagedLower.drain_link_up
    {S : Type} {upper : Upper S} {before after : S} {start final : stackOn! lm im} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up lm.mem im.mem upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) := by
  obtain ⟨le, lhe, ie, ihe, reached, _⟩ := live.drain_link_up_device_frames hands ipMtu run
  exact ⟨le, lhe, ie, ihe, reached⟩

theorem ColdWildcardStagedLower.sync6
    {start final : stackOn! lm im} {changed : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (run : Stack.sync6 lm.mem im.mem start = ok (changed, final)) :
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
    {stack : stackOn! lm im} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor stack target ll lh il ih) :
    IpNativeUnifiedRel cfg e4 g4 g6 six ctor stack.ip il ih :=
  live.elim ColdWildcardStagedLower.ip ColdWildcardIngressLower.ip

theorem ColdWildcardLowerAt.drain_link_up_device_frames_ip_delta
    {S : Type} {upper : Upper S} {before after : S} {start final : stackOn! lm im} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up lm.mem im.mem upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe := by
  rcases live with staged | aligned
  · exact staged.drain_link_up_device_frames_ip_delta hands ipMtu run
  · obtain ⟨le, lhe, ie, ihe, next, frames, ipDelta⟩ := aligned.drain_link_up_device_frames_ip_delta hands ipMtu run
    exact ⟨le, lhe, ie, ihe, Or.inr next, frames, ipDelta⟩

theorem ColdWildcardLowerAt.drain_link_up_device_frames
    {S : Type} {upper : Upper S} {before after : S} {start final : stackOn! lm im} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up lm.mem im.mem upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
      final target (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] := by
  obtain ⟨le, lhe, ie, ihe, reached, frames, _⟩ :=
    live.drain_link_up_device_frames_ip_delta hands ipMtu run
  exact ⟨le, lhe, ie, ihe, reached, frames⟩

theorem ColdWildcardLowerAt.sync6
    {start final : stackOn! lm im} {changed : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (run : Stack.sync6 lm.mem im.mem start = ok (changed, final)) :
    ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor final target ll lh il ih :=
  live.elim (fun staged => Or.inl (staged.sync6 run)) (fun aligned => Or.inr (aligned.sync6 run))

#print axioms ColdWildcardStagedLower.drain_link_up
#print axioms ColdWildcardStagedLower.sync6
end StackGlue.Poll
