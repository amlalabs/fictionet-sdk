import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu

/-! Native initialization, IPv4 acquisition, and egress MTUs for evolved IP. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerBuild IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Start the evolving model from the stack's empty IP build, including the
initial IPv6 configuration generation written by the stack constructor. IP has places for as
many IPv6 addresses as its arena, or the user's limit when that is lower. -/
theorem ipEvolvedRel_of_stack_ip_build
    {config : Config} {limits : memory.Limits} {built : StackDriven.IpState R MB}
    (returned : Ip.build (ipMem R MB) config limits (StackEffect.stackIpArenas R MB)
      (initEmptySlice Cidr4) (initEmptySlice Cidr6) (initEmptySlice U32) (initEmptySlice U128) =
      ok (some built)) :
    ∃ g4 g6,
      IpEvolvedRel config [] g4 g6
        ⟨RfcFormIpReading.ipSixOf config.gateway6 [], min 4 built.host.address_limits.2.val⟩ (fun _ => True)
        { built with host := { built.host with six := { built.host.six with changes := 1#u64 } } }
        [] [] := by
  obtain ⟨g4, g6, native⟩ := ip_build_spec (ipMem R MB) StackDriven.ipMem_laws config limits
    (StackEffect.stackIpArenas R MB) (initEmptySlice Cidr4) (initEmptySlice Cidr6)
    (initEmptySlice U32) (initEmptySlice U128) built returned
  let hosts := RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
    config.reassembly_timeout_ms config.loopback [] [] [] []
  have hostsOf : HostsOf hosts config [] g4 g6 := by
    intro held router gateway4 loopback timeout
    exact (ipHostAt_groups_congr _ _ _ _ _ _ _ _ _ native.groups4_any native.groups6_any held router gateway4).symm
  obtain ⟨q, initial⟩ := ip_built_rel native (fun _ _ _ => trivial) hostsOf rfl rfl rfl rfl
  have at0 : ipEvolvedStart config [] g4 g6
      ⟨RfcFormIpReading.ipSixOf config.gateway6 [], min 4 built.host.address_limits.2.val⟩ (fun _ => True)
      ⟨config.any_ip, g4, g6, config.reassembly_timeout_ms, config.gateway4, [], [], [],
        min 4 built.host.address_limits.2.val, q⟩ := by
    have runs := initial.runs
    generalize empty : ([] : List Whole.Ev) = log at runs
    cases runs with
    | nil start => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, start.1.1, start.1.2, trivial⟩
    | snoc _ _ => exact absurd empty.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  exact ⟨g4, g6, config, [], [], [], [], _, {
    cfgBase := rfl, addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl, places := rfl
    runs := .nil at0
    inv := IpEvolvedInv.of_ipInv (ipInv_with_changes initial.inv 1#u64)
    v6_entries := initial.v6_entries
    kept := ⟨⟨_, .nil at0⟩, rfl, rfl, .nil, .nil⟩
    now_eq := initial.now_eq
    aged := initial.aged }⟩

/-- The public acquisition call carries the effective IPv4 acquisition bit
into the evolved model and its boundary history. -/
theorem ipEvolvedRel_acquireStep
    (config : Config) (v4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun active => IpEvolvedEv.normal (.setAcquiring4 active))
      RfcFormIpReading.IpCall.acquiring
      (IpEvolvedRel (R := R) (MB := MB) config v4 g4 g6 six ctor) := by
  intro link ip log history active related
  exact related.set_acquiring4_step (acquiringEnabled link.medium active)

/-- The evolved relation's configuration invariant imposes the IPv4
minimum on the stored native MTU. -/
theorem IpEvolvedRel.device_mtu_floor
    {config : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {log : List IpEvolvedEv} {history : List IpEv}
    (related : IpEvolvedRel config v4 g4 g6 six ctor ip log history) :
    576 ≤ ip.host.config.mtu.val := by
  obtain ⟨c, _, e6, _, _, _, atIp⟩ := related
  rw [atIp.inv.cfgEq]
  have valid := atIp.inv.cfgOk.mtu_ge
  split at valid <;> omega

/-- The evolved relation supplies the current IPv4 and IPv6 output bounds
while retaining the base device MTU. -/
theorem IpEvolvedRel.egressMtu
    {config : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {log : List IpEvolvedEv} {history : List IpEv}
    (related : IpEvolvedRel config v4 g4 g6 six ctor ip log history) :
    IpEgressMtu config.mtu ip := by
  have floor := related.device_mtu_floor
  obtain ⟨c, e4, e6, r4, r6, state, atIp⟩ := related
  have fixed : c.mtu = config.mtu := by rw [atIp.cfgBase]
  rw [atIp.inv.cfgEq] at floor
  refine ⟨(congrArg Config.mtu atIp.inv.cfgEq).trans fixed, ?_,
    IpPayloadFitsMtu.of_payloadMax atIp.inv.cfgEq floor atIp.inv.pmax⟩
  rw [← fixed, ← atIp.inv.pmax.mtu6_eq]
  exact atIp.inv.pmax.mtu6_le

#print axioms ipEvolvedRel_of_stack_ip_build
#print axioms ipEvolvedRel_acquireStep
#print axioms IpEvolvedRel.device_mtu_floor
#print axioms IpEvolvedRel.egressMtu

end StackGlue.Poll
