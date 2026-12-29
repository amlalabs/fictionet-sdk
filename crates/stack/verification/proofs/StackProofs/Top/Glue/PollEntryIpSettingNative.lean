import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryIpSettingEvents
import StackProofs.Top.Glue.PollEntryIpCommitNative
import StackProofs.Top.Glue.PollNativeIpAdmissionSetAnyIp
import StackProofs.Top.Glue.PollPublicMulticastApplicationCall

/-! `Stack::set_any_ip` and the four group calls do what their RFC events say, with `any_ip`
on or off before and after. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What a change of `any_ip` on the native stack reads of IP. -/
def anyIpReadingOf (before : stackOn! lm R MB) : IpAnyIpReading where
  gateway6 := liveGateway6 before.ip
  addrs6 := liveAddresses6 before.ip
  redirect := redirOf before.ip.host
  router4 := before.ip.host.redirect4_router
  now := before.last_now
  stored := before.ip.host.now

/-- IP after `set_any_ip` is IP before it but for the setting and the owed messages. -/
structure AnyIpKept (before out : stackOn! lm R MB) (on : Bool) : Prop where
  ip : out.ip = { before.ip with host := { before.ip.host with
    config := { before.ip.host.config with any_ip := on }, icmp := out.ip.host.icmp } }
  count : out.ip.host.icmp.count = before.ip.host.icmp.count
  size : out.ip.host.icmp.size = before.ip.host.icmp.size
  clock : out.last_now = before.last_now

theorem stack_set_any_ip_kept {before out : stackOn! lm R MB} {on : Bool} {floor : Nat}
    (bounds : IpLiveBounds before.ip floor) {frames : List StackBoundary.Frame}
    (owed : Owes (ipMem R MB) before.ip.host.icmp frames)
    (run : Stack.set_any_ip lm.mem before on = ok out) : AnyIpKept before out on := by
  let host : StackDifftest.StackHost R MB :=
    { before.ip.host with config := { before.ip.host.config with any_ip := on } }
  have reads := ipAdmissionView_reads host bounds.v4Len bounds.v6Len
  obtain ⟨host4, run4, frame4, count4, size4, _, owes4, reads4⟩ :=
    reads.recheck_run bounds.memLaws before.last_now .V4 (frames.map fun frame => ((), frame))
      (by simpa [Function.comp_def] using owed) bounds.icmpCountHalf
  obtain ⟨host6, run6, frame6, count6, size6, _, _, _⟩ :=
    reads4.recheck_run bounds.memLaws before.last_now .V6 _ owes4
      (by rw [count4]; exact bounds.icmpCountHalf)
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at run
  obtain ⟨_, passes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, ran4, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj (run4.symm.trans ran4)
  obtain ⟨_, ran6, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj (run6.symm.trans ran6)
  obtain rfl := Library.ok_inj passes
  have kept : out.ip = { before.ip with host := host6 } ∧ out.last_now = before.last_now := by
    unfold Stack.copied at run
    iterate 8 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
    exact ⟨rfl, rfl⟩
  have same : host6 = { host with icmp := host6.icmp } := by
    conv_lhs => rw [frame6, frame4]
  refine ⟨?_, ?_, ?_, kept.2⟩
  · rw [kept.1]
    show ({ before.ip with host := host6 } : StackDriven.IpState R MB) =
      { before.ip with host := { host with icmp := host6.icmp } }
    rw [← same]
  · rw [kept.1]; exact count6.trans count4
  · rw [kept.1]; exact size6.trans size4

/-- The check of an owed message does not read the reassembly timeout. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheckBoth_timeout (view : IpAdmissionView) (timeout : U64) :
    IpAdmissionView.recheckBoth { view with config := { view.config with reassembly_timeout_ms := timeout } } =
      view.recheckBoth := rfl

/-- `set_any_ip` is its event: the reading is the state's, and the messages owed after the
call are those the event leaves. It holds for both values and from both values. -/
theorem stack_set_any_ip_native {before out : stackOn! lm R MB} {on : Bool} {c₀ c : Config}
    {st : IpEvolvedState} {e6 : Addresses6} {room floor : Nat} {stored : U64}
    (run : Stack.set_any_ip lm.mem before on = ok out)
    (bounds : IpLiveBounds before.ip floor)
    (config : before.ip.host.config = { st.settings c₀ with
      gateway4 := st.gateway4, gateway6 := before.ip.host.config.gateway6, reassembly_timeout_ms := stored })
    (addrs4 : liveAddrs4 before.ip = st.addrs4) (addrs6 : liveAddresses6 before.ip = e6)
    (routes4 : triedRoutes4 before.ip = st.tried4) (routes6 : triedRoutes6 before.ip = st.tried6)
    (owed : Owes (ipMem R MB) before.ip.host.icmp st.q.owed)
    (paths : RoutedPaths c (redirOf before.ip.host) before.ip.host.redirect4_router st.q.paths) (router4 : c.gateway4 = st.gateway4)
    (six : ConfiguredSix before.ip.host.six e6 (liveGateway6 before.ip) room st.q.six)
    (clock : before.ip.host.now.val = st.q.aged) :
    AnyIpKept before out on ∧ (anyIpReadingOf before).Fits st ∧
    (ipAdmissionView out.ip.host).inOrder = { ((anyIpReadingOf before).view c₀ st on).inOrder with
      config := { ((anyIpReadingOf before).view c₀ st on).config with reassembly_timeout_ms := stored } } ∧
    Owes (ipMem R MB) out.ip.host.icmp ((anyIpReadingOf before).state c₀ st on).q.owed := by
  have kept := stack_set_any_ip_kept bounds owed run
  obtain ⟨_, _, left⟩ := stack_set_any_ip_admission bounds.memLaws bounds.v4Len bounds.v6Len
    (st.q.owed.map fun frame => ((), frame)) (by simpa [Function.comp_def] using owed)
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
    rw [IpAdmissionView.survivors_frames, checks, List.map_map] at left
    show Owes (ipMem R MB) out.ip.host.icmp (st.q.owed.filterMap
      (((anyIpReadingOf before).view c₀ st on).recheckBoth
        (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now)))
    simpa [Function.comp_def] using left

open IpLayerTop.MulticastCall in
theorem _root_.IpLayerTop.MulticastCall.frameFrom_live (call : MulticastCall) (ip : StackDriven.IpState R MB) :
    call.frameFrom (liveAddrs4 ip) (liveAddrs6 ip) = call.frame ip := by
  have source : ((liveAddrs4 ip).head?.map (·.address)).getD 0#u32 = multicastSource4 ip := by
    unfold multicastSource4
    cases liveAddrs4 ip <;> rfl
  unfold frameFrom frame
  cases call <;> simp only [octetsFrom, octets, source, multicastSource6]

/-- The event of a native group call. -/
def groupCallOf (call : MulticastCall) (before out : stackOn! lm R MB) (answer : Bool) : IpGroupCall where
  call := call
  answer := answer
  groups4 := liveGroups4 out.ip
  groups6 := liveGroups6 out.ip
  addrs6 := liveAddrs6 before.ip
  born := if answer = true ∧ before.ip.host.icmp.len.val < before.ip.host.icmp.count.val
    then some (call.frame before.ip) else none

/-- The message read off the native ring is the one the event leaves in the state. -/
theorem groupCallOf_born {call : MulticastCall} {before out : stackOn! lm R MB} {answer : Bool}
    {st : IpEvolvedState} (ready : MulticastReady before.ip st.q.owed)
    (addrs4 : liveAddrs4 before.ip = st.addrs4)
    (ring : st.q.ring = before.ip.host.icmp.count.val) :
    (groupCallOf call before out answer).born = (groupCallOf call before out answer).bornIn st := by
  have length : st.q.messages = before.ip.host.icmp.len.val := ready.owes.messages
  simp only [groupCallOf, IpGroupCall.bornIn, length, ring, ← addrs4, MulticastCall.frameFrom_live]

/-- A native group call is its event: the answer and tables are those it allows, and the
messages owed after the call are those it leaves. -/
theorem stack_group_call_native {call : MulticastCall} {before out : stackOn! lm R MB} {answer : Bool}
    {st : IpEvolvedState}
    (run : call.run before = ok (answer, out))
    (ready : MulticastReady before.ip st.q.owed)
    (addrs4 : liveAddrs4 before.ip = st.addrs4)
    (groups4 : liveGroups4 before.ip = st.groups4) (groups6 : liveGroups6 before.ip = st.groups6)
    (ring : st.q.ring = before.ip.host.icmp.count.val) :
    call.Tables before.ip.host.config.mtu st.groups4 st.groups6 answer (liveGroups4 out.ip) (liveGroups6 out.ip) ∧
    MulticastKept before out ∧
    out.ip.host.icmp.count = before.ip.host.icmp.count ∧
    out.ip.host.icmp.size = before.ip.host.icmp.size ∧
    MulticastReady out.ip ((groupCallOf call before out answer).state st).q.owed := by
  obtain ⟨answer', out', after, ran, receipt, next⟩ := multicast_call_spec ready call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans ran))
  have length : st.q.messages = before.ip.host.icmp.len.val := ready.owes.messages
  have inRing : before.ip.host.icmp.len.val ≤ before.ip.host.icmp.count.val := ready.owes.len_le
  have tables : ∀ {yes : Bool}, call.Groups before.ip out.ip yes →
      call.Tables before.ip.host.config.mtu st.groups4 st.groups6 yes (liveGroups4 out.ip) (liveGroups6 out.ip) := by
    intro yes changed
    rw [← groups4, ← groups6]
    cases call <;> obtain ⟨table, same, len⟩ := changed <;>
      refine ⟨table, ?_⟩ <;> simp only [liveGroups4, liveGroups6, same, len]
  have state : ∀ {frames}, after = frames → frames = st.q.owed ++
      (if answer = true ∧ st.q.messages < st.q.ring
        then [call.frameFrom st.addrs4 (liveAddrs6 before.ip)] else []) →
      MulticastReady out.ip ((groupCallOf call before out answer).state st).q.owed := by
    intro frames same eq
    have : ((groupCallOf call before out answer).state st).q.owed = after := by
      rw [same, eq]; rfl
    rw [this]; exact next
  cases receipt with
  | refused groups => exact ⟨tables groups, rfl, rfl, rfl, state rfl (by simp)⟩
  | ringFull _ groups kept full same =>
    refine ⟨tables groups, kept, by rw [same], by rw [same], state rfl ?_⟩
    have : ¬ st.q.messages < st.q.ring := by rw [length, ring, full]; omega
    simp [this]
  | queued _ groups kept room count_eq size_eq =>
    refine ⟨tables groups, kept, count_eq, size_eq, state rfl ?_⟩
    have : st.q.messages < st.q.ring := by rwa [length, ring]
    rw [← addrs4, MulticastCall.frameFrom_live]
    simp [this]

#print axioms IpAdmissionView.recheckBoth_timeout
#print axioms stack_set_any_ip_native
#print axioms groupCallOf_born
#print axioms stack_group_call_native

end StackGlue.Poll
