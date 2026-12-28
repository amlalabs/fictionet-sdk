import StackProofs.Top.Glue.PollLinkDeviceFramesReceive
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicReceive
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncRead
import StackProofs.Top.Glue.PollNativeUnifiedIpNoticeFailure
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryPrefixPull

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets
open UdpLayerSim UdpLayerRfc Machines.Storage
open StackEffect.StorageSliceVec
open IpLayerTop
open FictionetSpec.Ip.Host Machines Machines.Calls
open StackEffect
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

private theorem native_ip_failure_read
    {before after : StackDriven.IpState R MB} {now : U64} {failure : Option U128}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : IpNativeUnifiedRel cfg e4 g4 g6 six ctor before il ih)
    (clock : before.host.now.val ≤ callTime now)
    (run : takeResolutionFailure before = ok (failure, after)) :
    IpNativeUnifiedRel cfg e4 g4 g6 six ctor after il
      (ih ++ failure.toList.map (fun token => .failedUp token.val)) ∧
    after.host.now.val ≤ callTime now := by
  have read := IpEffect.ip_take_failed_v6_effect (ipMem R MB) before
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans run))
  obtain ⟨_, _, ran, next⟩ := ipNativeUnifiedBoundaryWitness.takeFailedV6 live
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran.symm.trans read))
  exact ⟨next, clock⟩

private theorem native_ip_drained_notice
    {before after : StackDriven.IpState R MB} {now : U64} {packet : ToIp (Slice U8)}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : IpNativeUnifiedRel cfg e4 g4 g6 six ctor before il ih)
    (ipMtu : cfg.mtu.val = mtu.val) (clock : before.host.now.val ≤ callTime now)
    (admission : linkSixNoticeMtuOk mtu packet)
    (run : deliver_link_up_notice before now packet = ok (true, after)) :
    ∃ ie ihe, IpNativeUnifiedRel cfg e4 g4 g6 six ctor after (il ++ ie) (ih ++ ihe) ∧
      after.host.now.val ≤ callTime now ∧ IpEvDeltaNoUnit ihe := by
  have arrived := deliver_link_up_notice_true_to_arrive run
  obtain ⟨a, ip, ran, _, branches⟩ := ipNativeUnifiedRel_arrive ipMtu now packet live clock admission
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran.symm.trans arrived))
  have bound := ip_arrive_clock_le arrived (clock.trans (Nat.min_le_left _ _)) (le_refl _)
  rcases branches with ⟨es, related, _, _, _⟩ | ⟨_, _, es, _, related, _, _⟩
  · have next := related (by simp)
    exact ⟨es, [.below packet], next, Nat.le_min.mpr ⟨bound, Nat.le_sub_one_of_lt next.now_below_max⟩,
      by simp [IpEvDeltaNoUnit]⟩
  · exact ⟨es, [.offered packet], related,
      Nat.le_min.mpr ⟨bound, Nat.le_sub_one_of_lt related.now_below_max⟩, by simp [IpEvDeltaNoUnit]⟩

/-- The real lower notice drain advances both lower histories, preserving
IP's clock admission. Reading a failed token records it only when native
IP returns one. -/
theorem ColdWildcardIngressLower.drain_link_up_device_frames_ip_delta
    {S : Type} {upper : Upper S} {before after : S} {start final : Stack R MB}
    {pack : LinkBundlePack linkBase mtu E}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor start ll lh il ih)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    (run : Stack.drain_link_up upper start before = ok (final, after)) :
    ∃ le lhe ie ihe, ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor
        final (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, sockets⟩, lower, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, settled, run⟩ := Library.bind_ok_inv run
  obtain rfl := (Library.ok_pair_inj run).1
  have native := (drain_link_up_loop_iff upper start.link start.ip before start.last_now (link, ip, sockets)).mp lower
  have fold : ∀ {link : DrainLink} {ip : DrainIp R MB} {sockets : S}
      {result : DrainLink × DrainIp R MB × S}, DrainRun upper start.last_now link ip sockets result →
      ∀ {ll : List E} {lh il ih}, pack.Rel₁ link ll lh → IpNativeUnifiedRel cfg e4 g4 g6 six ctor ip il ih →
        ip.host.now.val ≤ callTime start.last_now →
      ∃ le lhe ie ihe, pack.Rel₁ result.1 (ll ++ le) (lh ++ lhe) ∧
        IpNativeUnifiedRel cfg e4 g4 g6 six ctor result.2.1 (il ++ ie) (ih ++ ihe) ∧
        result.2.1.host.now.val ≤ callTime start.last_now ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe := by
    intro _ _ _ _ native
    induction native with
    | stop pull =>
      intro ll lh il ih link ip clock
      obtain ⟨_, _, es, actual, reached, _, _, _⟩ := pack.m₁.pull start.last_now link
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans pull))
      exact ⟨es, _, [], [], reached, by simpa using ip, clock, rfl, by simp [IpEvDeltaNoUnit]⟩
    | taken pull _ _ ih =>
      intro ll lh il ihLog link ip clock
      obtain ⟨_, _, es, actual, reached, _, _, _⟩ := pack.m₁.pull start.last_now link
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans pull))
      obtain ⟨le, lhe, ie, ihe, lEnd, iEnd, lastClock, noWire, noIpWire⟩ := ih reached ip clock
      exact ⟨es ++ le, lhe, ie, ihe, by simpa only [Machines.Calls.pulled, List.nil_append,
        List.append_assoc] using lEnd, iEnd, lastClock, noWire, noIpWire⟩
    | @up _ _ _ _ _ _ _ _ _ failure packet pull done read _ _ _ ih =>
      intro ll lh il ihLog link ip clock
      obtain ⟨_, _, es, actual, reached, _, _, _⟩ := pack.m₁.pull start.last_now link
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans pull))
      have admissible := hands _ _ packet ⟨ll ++ es, reached⟩ (by simp [Machines.Calls.pulled])
      obtain ⟨ie, ihe, iReach, bound, noIpFrame⟩ := native_ip_drained_notice ip ipMtu clock admissible done
      obtain ⟨iRead, bound'⟩ := native_ip_failure_read iReach bound read
      obtain ⟨le, lhe, ie', ihe', lEnd, iEnd, lastClock, noWire, noIpWire⟩ := ih reached iRead bound'
      refine ⟨es ++ le, pulled (.Up packet) ++ lhe, ie ++ ie',
        (ihe ++ failure.toList.map (fun token => .failedUp token.val)) ++ ihe', ?_, ?_, lastClock, ?_, ?_⟩
      · simpa only [List.append_assoc] using lEnd
      · simpa only [List.append_assoc] using iEnd
      · simpa [Machines.Calls.pulled, linkDeviceFrames, linkDeviceFrame] using noWire
      · exact (noIpFrame.append (by cases failure <;> simp [IpEvDeltaNoUnit])).append noIpWire
  obtain ⟨le, lhe, ie, ihe, linkRel, ipRel, clock, noWire, noIpWire⟩ := fold native live.link live.ip live.clock
  rw [StackEffect.sync_link_due_eq] at settled
  split at settled <;> cases Library.ok_inj settled <;>
    exact ⟨le, lhe, ie, ihe, ⟨linkRel, ipRel, clock⟩, noWire, noIpWire⟩

/-- A native cache synchronization reads only its reached lower layers. -/
theorem ColdWildcardIngressLower.sync6
    {start final : Stack R MB} {changed : Bool} {pack : LinkBundlePack linkBase mtu E}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor start ll lh il ih)
    (run : Stack.sync6 start = ok (changed, final)) :
    ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor final ll lh il ih := by
  rw [StackGlue.sync6_readback_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases (Library.ok_pair_inj run).2
    exact live
  · obtain ⟨_, copy, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    obtain ⟨link, ip, _, time, _, _⟩ := copied_preserves_layers copy
    exact ⟨by rw [link]; exact live.link, by rw [ip]; exact live.ip, by rw [ip, time]; exact live.clock⟩

#print axioms ColdWildcardIngressLower.sync6

end StackGlue.Poll
