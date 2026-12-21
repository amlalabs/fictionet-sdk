import StackProofs.Top.Glue.PollEntryIpConfiguredAcquire
import StackProofs.Top.Glue.PollEntryIpConfiguredInv
import StackProofs.Top.Glue.PollLayerLiveHistoryParametric

/-! The native configuration writes preserve the IP MTU and the payload
bounds used by bare-IP egress. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerQueue IpLayerSend FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

structure IpEgressMtu (mtu : Usize) (ip : StackDriven.IpState R MB) : Prop where
  device : ip.host.config.mtu = mtu
  ipv6 : IpLayerPmtu.hostMtu6 ip.host ≤ mtu.val
  payload : IpPayloadFitsMtu ip

theorem IpEgressMtu.of_ipInv {mtu : Usize} {ip : StackDriven.IpState R MB}
    {c e4 e6 g4 g6 q}
    (live : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q)
    (fixed : ip.host.config.mtu = mtu) :
    IpEgressMtu mtu ip := by
  refine ⟨fixed, ?_, IpPayloadFitsMtu.of_ipInv live⟩
  rw [← fixed, live.cfgEq, ← live.pmax.mtu6_eq]
  exact live.pmax.mtu6_le

theorem IpEgressMtu.of_configuredInv {mtu : Usize} {ip : StackDriven.IpState R MB}
    {c e4 e6 r4 r6 g4 g6 q}
    (live : IpConfiguredInv c e4 e6 r4 r6 g4 g6 ip q)
    (fixed : ip.host.config.mtu = mtu) :
    IpEgressMtu mtu ip := by
  have floor := live.bounds.mtuGe
  rw [live.cfgEq] at floor
  refine ⟨fixed, ?_, IpPayloadFitsMtu.of_payloadMax live.cfgEq floor live.pmax⟩
  rw [← fixed, live.cfgEq, ← live.pmax.mtu6_eq]
  exact live.pmax.mtu6_le

theorem IpEgressMtu.of_preserved_fields
    {mtu : Usize} {before after : StackDriven.IpState R MB}
    (start : IpEgressMtu mtu before) (frame : IpConfigAuxPreserved before after)
    (payload : after.host.payload_max = before.host.payload_max) :
    IpEgressMtu mtu after := by
  refine ⟨frame.mtuEq.trans start.device, by rw [frame.hostMtu6Eq]; exact start.ipv6, ?_⟩
  unfold IpPayloadFitsMtu
  rw [payload, frame.mtuEq]
  exact start.payload

/-- The actual cache refresh establishes both output bounds from the
configured device MTU and the IPv6 link MTU. -/
theorem IpConfiguredPostCommit.keeps_ipEgressMtu
    {mtu : Usize} {before out : Stack R MB}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out)
    (start : IpEgressMtu mtu before.ip) :
    IpEgressMtu mtu out.ip := by
  have fixed := post.aux.mtuEq.trans start.device
  refine ⟨fixed, by rw [post.aux.hostMtu6Eq]; exact start.ipv6, ?_⟩
  have floor4 := post.bounds.mtuGe
  have floor6 := post.bounds.mtu6Ge
  rw [fixed] at floor4
  rw [post.aux.hostMtu6Eq] at floor6
  have cap6 := start.ipv6
  unfold IpPayloadFitsMtu
  rw [post.payloadMax4, post.payloadMax6, fixed, start.device]
  omega

private theorem add4_keeps_payload_max {ip : StackDriven.IpState R MB}
    {host' : StackHost R MB} {cidr : Cidr4} {added : Bool}
    (run : Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr = ok (added, host')) :
    host'.payload_max = ip.host.payload_max := by
  rw [IpEffect.add4_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  change ite _ _ _ = _ at run
  split at run
  · cases (Prod.mk.inj (Library.ok_inj run)).2
    rfl
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · cases (Prod.mk.inj (Library.ok_inj run)).2
      rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_inj run)).2
      rfl

theorem applyIpRoutesCall_keeps_ipEgressMtu
    {mtu : Usize} {before after : StackDriven.IpState R MB} {call : IpRoutesCall}
    {owed : List StackBoundary.Frame}
    (bounds : IpLiveBounds before)
    (liveOwed : Owes (StackEffect.Tx.ipMem R MB) before.host.icmp owed)
    (start : IpEgressMtu mtu before)
    (run : applyIpRoutesCall before call = ok after) :
    IpEgressMtu mtu after := by
  have frame := applyIpRoutesCall_preserves_aux bounds liveOwed run
  cases call with
  | takeRedirect4 now =>
    unfold applyIpRoutesCall Host.take_redirect4 at run
    obtain ⟨⟨_, _⟩, took, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    split at took
    · obtain ⟨_, _, took⟩ := Library.bind_ok_inv took
      cases Library.ok_inj took
      exact start.of_preserved_fields frame rfl
    · cases Library.ok_inj took
      exact start
  | keepRedirect4 now learned =>
    obtain ⟨next, kept, same⟩ := keep_redirect4_answers bounds now learned
    simp only [applyIpRoutesCall, kept, Std.bind_ok] at run
    cases Library.ok_inj run
    rcases same with rfl | ⟨_, rfl⟩
    · exact start
    · exact start.of_preserved_fields frame rfl
  | recheckOwedV4 now =>
    unfold applyIpRoutesCall at run
    obtain ⟨next, recheck, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    have same := (IpLayerDropTo.native_revalidate_owed_of_run (StackEffect.Tx.ipMem R MB)
      bounds.memLaws now .V4 owed liveOwed bounds.icmpCountHalf recheck).2.1
    have payload := congrArg fictionet_layer_ip.Host.payload_max same
    exact start.of_preserved_fields frame payload
  | clearAddrs4 =>
    cases Library.ok_inj run
    exact start.of_preserved_fields frame rfl
  | add4 cidr =>
    unfold applyIpRoutesCall at run
    obtain ⟨⟨_, _⟩, add, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact start.of_preserved_fields frame (add4_keeps_payload_max add)
  | setRouter4 router =>
    cases Library.ok_inj run
    exact start.of_preserved_fields frame rfl
  | installRoutes routing =>
    unfold applyIpRoutesCall at run
    obtain ⟨host', installed, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨_, _, _, _, readback, _⟩ := StackEffect.install_routes_readback before.host routing
    cases Library.ok_inj (installed.symm.trans readback)
    exact start.of_preserved_fields frame rfl
  | configured =>
    obtain ⟨next, observed, _, _, _, _, _, _, _, _, payload4, payload6, _⟩ := apply_configured_exact bounds
    cases Library.ok_inj (run.symm.trans observed)
    have cap6 := start.ipv6
    have floor4 := bounds.mtuGe
    have floor6 := bounds.mtu6Ge
    have fixed := frame.mtuEq.trans start.device
    rw [start.device] at floor4
    refine ⟨fixed, by rw [frame.hostMtu6Eq]; exact cap6, ?_⟩
    unfold IpPayloadFitsMtu
    rw [payload4, payload6, fixed, start.device]
    omega
  | configure6 now addrs router =>
    obtain ⟨_, _, _, _, _, _, payload⟩ := configure6_preserves_aux_and_caches bounds liveOwed run
    exact start.of_preserved_fields frame payload

/-- Carry the device MTU and numeric egress bounds alongside the exact
configured IP event and reading history. -/
theorem ipConfigRel_egressMtu_routesStep
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) (mtu : Usize) :
    IpRoutesStep (applyIpRoutesCall (R := R) (MB := MB)) (fun _ => none)
      (fun ip log history => IpConfigRel hosts ctor ip log history ∧ IpEgressMtu mtu ip) := by
  intro ip log history call state
  obtain ⟨q, owed, body⟩ := state.1
  obtain ⟨after, events, native, related⟩ :=
    applyIpRoutesCall_ipRoutesStep hosts ctor ip log history call state.1
  exact ⟨after, events, native, related,
    applyIpRoutesCall_keeps_ipEgressMtu body.bounds body.live_owed state.2 native⟩

/-- Changing the acquisition flag leaves the egress MTU facts intact. -/
theorem IpEgressMtu.set_acquiring4
    {mtu : Usize} {before after : StackDriven.IpState R MB} {active : Bool}
    (start : IpEgressMtu mtu before)
    (run : Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) before active = ok after) :
    IpEgressMtu mtu after := by
  cases active <;> cases Library.ok_inj run <;> exact ⟨start.device, start.ipv6, start.payload⟩

/-- Lift an IP acquisition law while retaining the native egress MTU bounds. -/
theorem ipAcquireStep_with_egressMtu
    {E : Type} {mtu : Usize} {event : Bool → E}
    {rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring rel) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring
      (fun ip log history => rel ip log history ∧ IpEgressMtu mtu ip) := by
  intro link ip log history active start
  obtain ⟨after, native, related⟩ := acquire link ip log history active start.1
  exact ⟨after, native, related, start.2.set_acquiring4 native⟩

/-- Configured routes preserve the IP MTU bounds on the public poll reading. -/
theorem ipConfigPollRel_egressMtu_routesStep
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) (mtu : Usize) :
    IpRoutesStep (applyIpRoutesCall (R := R) (MB := MB)) (fun _ => none)
      (fun ip log history => IpConfigPollRel hosts ctor ip log history ∧ IpEgressMtu mtu ip) := by
  intro ip log history call state
  exact ipConfigRel_egressMtu_routesStep hosts ctor mtu ip log (history.map pollIpEvToControl) call state

/-- The public acquisition reading can retain the same bare-IP egress MTU
used by the configured route steps. -/
theorem ipConfigPollRel_egressMtu_acquireStep
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) (mtu : Usize) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun enabled => IpConfigEv.normal (.setAcquiring4 enabled))
      RfcFormIpReading.IpCall.acquiring
      (fun ip log history => IpConfigPollRel hosts ctor ip log history ∧ IpEgressMtu mtu ip) :=
  ipAcquireStep_with_egressMtu (ipConfigPollRel_acquireStep R MB hosts ctor)

#print axioms IpEgressMtu.of_configuredInv
#print axioms IpConfiguredPostCommit.keeps_ipEgressMtu
#print axioms applyIpRoutesCall_keeps_ipEgressMtu
#print axioms ipConfigRel_egressMtu_routesStep
#print axioms ipAcquireStep_with_egressMtu
#print axioms ipConfigPollRel_egressMtu_routesStep
#print axioms ipConfigPollRel_egressMtu_acquireStep

end StackGlue.Poll
