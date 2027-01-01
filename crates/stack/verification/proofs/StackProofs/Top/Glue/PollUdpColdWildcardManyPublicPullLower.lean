import StackProofs.Top.Glue.PollLinkDeviceFramesReceive
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicReceive
import StackProofs.Top.Glue.PollNativeUnifiedIpNoticeFailure
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckQueue
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncReturn

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_packets
open UdpLayerSim UdpLayerRfc Machines.Storage
open StackEffect.StorageSliceVec
open IpLayerTop
open FictionetSpec.Ip.Host Machines Machines.Calls
open StackEffect
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {E : Type} {linkBase : lm.State} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

private theorem native_ip_failure_read
    {before after : StackDriven.IpState im} {now : U64} {failure : Option U128}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : IpNativeUnifiedRel cfg e4 g4 g6 six ctor before il ih)
    (clock : before.host.now.val ≤ callTime now)
    (run : takeResolutionFailure before = ok (failure, after)) :
    IpNativeUnifiedRel cfg e4 g4 g6 six ctor after il
      (ih ++ failure.toList.map (fun token => .failedUp token.val)) ∧
    after.host.now.val ≤ callTime now := by
  have read := IpEffect.ip_take_failed_v6_effect (ipMem im) before
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans run))
  obtain ⟨_, _, ran, next⟩ := ipNativeUnifiedBoundaryWitness.takeFailedV6 live
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran.symm.trans read))
  exact ⟨next, clock⟩

private theorem native_ip_drained_notice
    {before after : StackDriven.IpState im} {now : U64} {packet : ToIp (Slice U8)}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : IpNativeUnifiedRel cfg e4 g4 g6 six ctor before il ih)
    (ipMtu : cfg.mtu.val = mtu.val) (clock : before.host.now.val ≤ callTime now)
    (admission : linkSixNoticeMtuOk mtu packet)
    (run : deliver_link_up_notice im.mem before now packet = ok (true, after)) :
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

/-- A native cache synchronization reads only its reached lower layers. -/
theorem ColdWildcardIngressLower.sync6
    {start final : stackOn! lm im} {changed : Bool} {pack : LinkBundlePack linkBase mtu E}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor start ll lh il ih)
    (run : Stack.sync6 lm.mem im.mem start = ok (changed, final)) :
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
