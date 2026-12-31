import StackProofs.Top.Glue.PollEntryIpSettingEvents
import StackProofs.Top.Glue.PollEntryIpCommitNative
import StackProofs.Top.Glue.PollNativeIpAdmissionSetAnyIp

/-! `Stack::set_any_ip` does what its RFC event says, with `any_ip` on or off before and after. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- What a change of `any_ip` on the native stack reads of IP. -/
def anyIpReadingOf (before : stackOn! lm im) : IpAnyIpReading where
  gateway6 := liveGateway6 before.ip
  addrs6 := liveAddresses6 before.ip
  redirect := redirOf before.ip.host
  router4 := before.ip.host.redirect4_router
  now := before.last_now
  stored := before.ip.host.now

/-- IP after `set_any_ip` is IP before it but for the setting and the owed messages, and waits for nothing. -/
structure AnyIpKept (before out : stackOn! lm im) (on : Bool) : Prop where
  ip : out.ip = { before.ip with
    host := { before.ip.host with config := { before.ip.host.config with any_ip := on }, icmp := out.ip.host.icmp }
    deferred_at := core.num.U64.MAX, retry := none }
  count : out.ip.host.icmp.count = before.ip.host.icmp.count
  most : out.ip.host.icmp.most = before.ip.host.icmp.most
  size : out.ip.host.icmp.size = before.ip.host.icmp.size
  clock : out.last_now = before.last_now

theorem stack_set_any_ip_kept {before out : stackOn! lm im} {on : Bool} {floor : Nat}
    (bounds : IpLiveBounds before.ip floor) {frames : List StackBoundary.Frame}
    (owed : Owes (ipMem im) before.ip.host.icmp frames)
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out) : AnyIpKept before out on := by
  let host : StackDifftest.StackHost im :=
    { before.ip.host with config := { before.ip.host.config with any_ip := on } }
  have reads := ipAdmissionView_reads host bounds.v4Len bounds.v6Len
  obtain ⟨host4, run4, frame4, count4, most4, size4, _, owes4, reads4⟩ :=
    reads.recheck_run bounds.memLaws before.last_now .V4 owed bounds.icmpCountHalf
  obtain ⟨host6, run6, frame6, count6, most6, size6, _, _, _⟩ :=
    reads4.recheck_run bounds.memLaws before.last_now .V6 owes4
      (by rw [count4]; exact bounds.icmpCountHalf)
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at run
  obtain ⟨_, passes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, ran4, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj (run4.symm.trans ran4)
  obtain ⟨_, ran6, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj (run6.symm.trans ran6)
  rw [IpEffect.ip_unblocked_effect] at passes
  obtain rfl := Library.ok_inj passes
  have kept : out.ip = { before.ip with host := host6, deferred_at := core.num.U64.MAX, retry := none } ∧ out.last_now =
      before.last_now := by
    unfold Stack.copied at run
    iterate 8 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
    exact ⟨rfl, rfl⟩
  have same : host6 = { host with icmp := host6.icmp } := by
    conv_lhs => rw [frame6, frame4]
  refine ⟨?_, ?_, ?_, ?_, kept.2⟩
  · rw [kept.1]
    show ({ before.ip with host := host6, deferred_at := core.num.U64.MAX, retry := none } : StackDriven.IpState im) =
      { before.ip with host := { host with icmp := host6.icmp }, deferred_at := core.num.U64.MAX, retry := none }
    rw [← same]
  · rw [kept.1]; exact count6.trans count4
  · rw [kept.1]; exact most6.trans most4
  · rw [kept.1]; exact size6.trans size4

/-- The check of an owed message does not read the reassembly timeout. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheckBoth_timeout (view : IpAdmissionView) (timeout : U64) :
    IpAdmissionView.recheckBoth { view with config := { view.config with reassembly_timeout_ms := timeout } } =
      view.recheckBoth := rfl

/-- `set_any_ip` is its event: the reading is the state's, and the messages owed after the
call are those the event leaves. It holds for both values and from both values. -/
theorem stack_set_any_ip_native {before out : stackOn! lm im} {on : Bool} {c₀ c : Config}
    {st : IpEvolvedState} {e6 : Addresses6} {room floor : Nat} {stored : U64}
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out)
    (bounds : IpLiveBounds before.ip floor)
    (config : before.ip.host.config = { st.settings c₀ with
      gateway4 := st.gateway4, gateway6 := before.ip.host.config.gateway6, reassembly_timeout_ms := stored })
    (addrs4 : liveAddrs4 before.ip = st.addrs4) (addrs6 : liveAddresses6 before.ip = e6)
    (routes4 : triedRoutes4 before.ip = st.tried4) (routes6 : triedRoutes6 before.ip = st.tried6)
    (owed : Owes (ipMem im) before.ip.host.icmp st.q.owed)
    (paths : RoutedPaths c (redirOf before.ip.host) before.ip.host.redirect4_router st.q.paths) (router4 : c.gateway4 = st.gateway4)
    (six : ConfiguredSix before.ip.host.six e6 (liveGateway6 before.ip) room st.q.six)
    (clock : before.ip.host.now.val = st.q.aged) :
    AnyIpKept before out on ∧ (anyIpReadingOf before).Fits st ∧
    (ipAdmissionView out.ip.host).inOrder = { ((anyIpReadingOf before).view c₀ st on).inOrder with
      config := { ((anyIpReadingOf before).view c₀ st on).config with reassembly_timeout_ms := stored } } ∧
    Owes (ipMem im) out.ip.host.icmp ((anyIpReadingOf before).state c₀ st on).q.owed := by
  have kept := stack_set_any_ip_kept bounds owed run
  obtain ⟨_, _, left⟩ := stack_set_any_ip_admission bounds.memLaws bounds.v4Len bounds.v6Len
    owed
    bounds.icmpCountHalf run
  have view : (ipAdmissionView out.ip.host).inOrder = { ((anyIpReadingOf before).view c₀ st on).inOrder with
      config := { ((anyIpReadingOf before).view c₀ st on).config with reassembly_timeout_ms := stored } } := by
    rw [kept.ip]
    show (⟨{ before.ip.host.config with any_ip := on }, liveAddrs4 before.ip, liveAddresses6 before.ip,
      triedRoutes4 before.ip, triedRoutes6 before.ip, 0, 0, redirOf before.ip.host,
      before.ip.host.redirect4_router, before.ip.host.now⟩ : IpAdmissionView) = _
    rw [addrs4, routes4, routes6, config]
    rfl
  refine ⟨kept, ⟨by rw [six.held, ← addrs6]; rfl,
    by rw [six.configured]; exact configuredOf_cidrs before.ip.host.six, six.defaultRouter, clock,
        paths.inForce, ?_⟩, view, ?_⟩
  · intro entry inside v4
    rcases paths.entries4 entry inside v4 with ⟨rs, rd, rt, rg, known, key, gateway, instead⟩ | ⟨_, gateway, _⟩
    · left
      show entry ∈ redirectRoutes before.ip.host.redirect4_router (redirOf before.ip.host)
      rw [known]
      simp only [redirectRoutes, Option.map_some, Option.toList_some, List.mem_singleton]
      cases entry
      simp only at key gateway instead
      rw [key, gateway, instead]
    · exact .inr (by rw [gateway, router4])
  · have checks : (ipAdmissionView out.ip.host).recheckBoth = ((anyIpReadingOf before).view c₀ st on).recheckBoth :=
      (IpAdmissionView.recheckBoth_inOrder _).symm.trans ((congrArg IpAdmissionView.recheckBoth view).trans
        ((IpAdmissionView.recheckBoth_timeout _ stored).trans (IpAdmissionView.recheckBoth_inOrder _)))
    rw [checks] at left; exact left

#print axioms IpAdmissionView.recheckBoth_timeout
#print axioms stack_set_any_ip_native

end StackGlue.Poll
