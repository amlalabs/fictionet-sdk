import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollConfiguredBundlePacks
import StackProofs.Top.Glue.PollPublicUdpCheckedBindShadow
import UdpLayer.Step.BindAt
import UdpLayer.Top.SocketBind
import UdpLayer.Effect.RevokeEnded
import UdpLayer.Step.Send
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import UdpLayer.Top.NamedSource
import UdpLayer.Top.PreparedHead
import UdpLayer.Step.Emit
import UdpLayer.Step.Unsent
import UdpLayer.Step.Deferred
import LayerDeferred
import UdpLayer.Step.Wake
import UdpLayer.Lemmas.NoHangs.Measure
import StackProofs.Top.Glue.PollConfiguredIpCommit
import StackProofs.Top.Glue.PollEntryIpNativeMinMtu
import StackProofs.Top.Glue.Maintenance
import StackProofs.Top.Glue.PollUdpSyncSettings
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_waiting_for_v6

/-! Connect native UDP socket synchronization to the evolving poll bundle.

Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll


/-- Copying current, valid IP addresses produces the native UDP source invariant
independently of the device MTU and of `any_ip`. -/
theorem stack_copied_udpSourcesValid_of_addresses
    {im : IpMemory} {before out : stackOn! lm im}
    (v4 : ∀ e ∈ liveAddrs4 before.ip, Addr4Ok (liveAddrs4 before.ip) e)
    (v6 : ∀ e ∈ liveAddrs6 before.ip, e.address.val / 2 ^ 120 ≠ 255)
    (returned : Stack.copied lm.mem im.mem before = ok out) :
    StackUdpSourcesValid out := by
  apply stack_copied_udpSourcesValid ?_ ?_ returned
  · intro i withinArray stored _
    let entry := before.ip.host.v4.val[i]'stored
    have within : i < (before.ip.host.v4.val.take before.ip.host.v4_len.val).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨withinArray, stored⟩
    have member : entry ∈ liveAddrs4 before.ip := by
      simpa only [liveAddrs4, List.getElem_take, entry] using
        (List.getElem_mem within)
    have address := v4 entry member
    have low := address.net_ne_zero
    have high := address.net_below_multicast
    have zero : entry.address ≠ 0#u32 := by
      intro eq
      rw [eq] at low
      exact low (by decide)
    have max : entry.address ≠ core.num.U32.MAX := by
      intro eq
      rw [eq] at high
      exact (by decide : ¬ (core.num.U32.MAX.val / 16777216 < 224)) high
    have group : entry.address.val / 268435456 ≠ 14 := by omega
    refine ⟨zero, ?_⟩
    change group4 entry.address = ok false
    simp [UdpEffect.group4_eq, UdpEffect.isGroup4, group, max]
  · intro i withinArray stored _
    have within : i < (before.ip.host.v6.val.take before.ip.host.v6_len.val).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨withinArray, stored⟩
    have member : before.ip.host.v6.val[i]'stored ∈ liveAddrs6 before.ip := by
      simpa only [liveAddrs6, List.getElem_take] using (List.getElem_mem within)
    simp only [UdpEffect.group6_eq, UdpEffect.isGroup6, v6 _ member, decide_false]

/-- A native IP invariant supplies the valid address readback consumed by the
stack's UDP source copy, at any supported device MTU. -/
theorem IpNativeEvolvedInv.stack_copied_udpSourcesValid
    {im : IpMemory} {c : fictionet_layer_ip.Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {before out : stackOn! lm im} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (returned : Stack.copied lm.mem im.mem before = ok out) :
    StackUdpSourcesValid out := by
  obtain ⟨s4, reads4, _, take4⟩ := inv.addr4
  obtain ⟨s6, reads6, _, take6⟩ := inv.addr6
  have read4 : s4 = before.ip.host.v4.to_slice := (Library.ok_inj reads4).symm
  have read6 : s6 = before.ip.host.v6.to_slice := (Library.ok_inj reads6).symm
  subst s4
  subst s6
  rw [Array.val_to_slice] at take4 take6
  exact stack_copied_udpSourcesValid_of_addresses
    (by simpa only [liveAddrs4, take4] using inv.cfgOk.addrs4_ok)
    (by simpa only [liveAddrs6, take6] using fun e he => (inv.cfgOk.addrs6_ok e he).2.1)
    returned

theorem IpNativeEvolvedRel.stack_copied_udpSourcesValid
    {im : IpMemory} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpNativeEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (returned : Stack.copied lm.mem im.mem before = ok out) :
    StackUdpSourcesValid out := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := related
  exact atIp.inv.stack_copied_udpSourcesValid returned

/-- The evolved relation has the same native address evidence. -/
theorem IpEvolvedRel.stack_copied_udpSourcesValid
    {im : IpMemory} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (returned : Stack.copied lm.mem im.mem before = ok out) :
    StackUdpSourcesValid out := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := related
  exact atIp.inv.toNative.stack_copied_udpSourcesValid returned

/-- Refreshing the Link scheduler leaves the cached UDP sources valid. -/
theorem StackUdpSourcesValid.sync_link_due
    {im : IpMemory} {before out : stackOn! lm im}
    (valid : StackUdpSourcesValid before)
    (returned : Stack.sync_link_due lm.mem im.mem before = ok out) : StackUdpSourcesValid out := by
  rw [StackEffect.sync_link_due_eq] at returned
  split at returned <;> cases Library.ok_inj returned <;>
    exact ⟨valid.s4_not_group, valid.s6_not_group, valid.addrs4, valid.addrs6_not_group⟩

/-- Preserve source validity through the exact native route-configuration
result. The successful branch reads the returned IP state before the cache
copy. Rejection preserves the previous cache. -/
theorem StackUdpSourcesValid.configure
    {im : IpMemory} {before out : stackOn! lm im} {applied : Bool}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    (valid : StackUdpSourcesValid before)
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out))
    (copied : ∀ {source cached : stackOn! lm im}, source.ip = out.ip →
      Stack.copied lm.mem im.mem source = ok cached → StackUdpSourcesValid cached) :
    StackUdpSourcesValid out := by
  cases applied with
  | false =>
    rw [(stack_configure_return_fields returned).1 rfl]
    exact valid
  | true =>
    obtain ⟨stages⟩ := Stack_configure_native_stages returned
    exact (copied stages.returned_layers.2.1.symm stages.copy).sync_link_due stages.deadline

/-- A generation check either retains a valid cache or refreshes it by copying
the current IP address fields. -/
theorem sync6_preserves_cache
    {im : IpMemory} {before out : stackOn! lm im} {changed : Bool}
    {cache : stackOn! lm im → Prop} (valid : cache before)
    (returned : Stack.sync6 lm.mem im.mem before = ok (changed, out))
    (copied : ∀ {cached}, Stack.copied lm.mem im.mem before = ok cached → cache cached) :
    cache out := by
  rw [StackGlue.sync6_readback_eq] at returned
  obtain ⟨config, _, branch⟩ := Library.bind_ok_inv returned
  by_cases same : config.changes = before.generation
  · rw [ite_eq_left same, ok.injEq, Prod.mk.injEq] at branch
    rw [← branch.2]
    exact valid
  · rw [ite_eq_right same] at branch
    obtain ⟨cached, refreshed, tail⟩ := Library.bind_ok_inv branch
    rw [ok.injEq, Prod.mk.injEq] at tail
    rw [← tail.2]
    exact copied refreshed

theorem StackUdpSourcesValid.sync6
    {im : IpMemory} {before out : stackOn! lm im} {changed : Bool}
    (valid : StackUdpSourcesValid before)
    (returned : Stack.sync6 lm.mem im.mem before = ok (changed, out))
    (copied : ∀ {cached}, Stack.copied lm.mem im.mem before = ok cached → StackUdpSourcesValid cached) :
    StackUdpSourcesValid out :=
  sync6_preserves_cache valid returned copied

/-- Source validity after a configuration batch follows from the native IP
relation on the actual returned IP state. -/
theorem IpNativeEvolvedRel.configure_udpSourcesValid
    {im : IpMemory} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {applied : Bool} {log : List IpEvolvedEv} {h : List IpEv}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    (relatedOut : IpNativeEvolvedRel c e4 g4 g6 six ctor out.ip log h)
    (valid : StackUdpSourcesValid before)
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out)) :
    StackUdpSourcesValid out := by
  apply valid.configure returned
  intro source cached same copied
  rw [← same] at relatedOut
  exact relatedOut.stack_copied_udpSourcesValid copied

/-- The evolved IP commit replay supplies the post-configuration address
evidence directly from the relation before the native call. -/
theorem IpEvolvedRel.configure_udpSourcesValid
    {im : IpMemory} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {applied : Bool} {log : List IpEvolvedEv} {h : List IpEv}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    (related : IpEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (valid : StackUdpSourcesValid before)
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out)) :
    StackUdpSourcesValid out := by
  apply valid.configure returned
  intro source cached same copied
  obtain ⟨_, _, _, _, _, _, relatedOut⟩ := related.configure_result returned
  rw [← same] at relatedOut
  exact relatedOut.stack_copied_udpSourcesValid copied

theorem IpNativeEvolvedRel.sync6_udpSourcesValid
    {im : IpMemory} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {changed : Bool} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpNativeEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (valid : StackUdpSourcesValid before)
    (returned : Stack.sync6 lm.mem im.mem before = ok (changed, out)) :
    StackUdpSourcesValid out :=
  valid.sync6 returned (fun copied => related.stack_copied_udpSourcesValid copied)

#print axioms stack_copied_udpSourcesValid_of_addresses
#print axioms IpNativeEvolvedInv.stack_copied_udpSourcesValid
#print axioms IpNativeEvolvedRel.stack_copied_udpSourcesValid
#print axioms IpEvolvedRel.stack_copied_udpSourcesValid
#print axioms StackUdpSourcesValid.sync_link_due
#print axioms StackUdpSourcesValid.configure
#print axioms StackUdpSourcesValid.sync6
#print axioms IpNativeEvolvedRel.configure_udpSourcesValid
#print axioms IpEvolvedRel.configure_udpSourcesValid
#print axioms IpNativeEvolvedRel.sync6_udpSourcesValid

end StackGlue.Poll
