import StackProofs.Top.Glue.PollEntryIpConfiguredAcquire
import StackProofs.Top.Glue.PollEntryIpConfiguredRecover

/-! The recovered IP state uses the public poll reading through repeated
configuration and acquisition changes. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip.Host
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Committed IP control with existential effective host and route state. -/
def IpRecoveredPollRel (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState R MB) (log : List IpConfigEv) (history : List IpLayerTop.IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 g4 g6 q,
    IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip log (history.map pollIpEvToControl) q

theorem IpRecoveredPollRel.to_configPollRel
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {log : List IpConfigEv} {history : List IpLayerTop.IpEv}
    (live : IpRecoveredPollRel hosts ctor ip log history) :
    IpConfigPollRel hosts ctor ip log history := by
  obtain ⟨_, _, _, _, _, _, _, _, recovered⟩ := live
  exact recovered.rel

theorem IpRecoveredPollRel.of_ipRelHosts
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {base : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ip : StackDriven.IpState R MB} {log : List Whole.Ev} {history : List IpLayerTop.IpEv}
    (live : IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) hosts base v4 g4 g6 ctor ip log history)
    (off : ip.host.config.any_ip = false) :
    IpRecoveredPollRel hosts ctor ip (log.map .normal) history := by
  obtain ⟨c, e6, _, q, old⟩ := live
  have atIp : IpControlAt hosts c v4 e6 g4 g6 ctor ip log (history.map pollIpEvToControl) q :=
    ⟨old.runs, old.host, old.inv, old.v6_entries,
      ipWhole_kept_poll_iff_control.mp old.kept, old.now_eq, old.aged,
      old.inv.cfgEq ▸ off⟩
  exact ⟨c, v4, e6, [], [], g4, g6, q, IpConfiguredControlAt.of_ipControlAt atIp⟩

/-- A second native configuration commit re-establishes the recovered public
poll relation with the actual updated IP state and the same readings. -/
theorem IpRecoveredPollRel.configure
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {log : List IpConfigEv} {history : List IpLayerTop.IpEv}
    (live : IpRecoveredPollRel hosts ctor before.ip log history)
    (run : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ∃ added, IpConfiguredPostCommit before addrs6 addrs6Len routing out ∧
      IpRecoveredPollRel hosts ctor out.ip (log ++ added) history := by
  obtain ⟨_, _, _, _, _, _, _, _, recovered⟩ := live
  obtain ⟨_, added, post, kept⟩ := configured_commit_recovers_ip_control run recovered
  exact ⟨added, post, _, _, _, _, _, _, _, _, kept⟩

/-- A native acquisition command records the requested enabled bit in both
histories and preserves the recovered IP state, including retained work. -/
theorem ipRecoveredPollRel_acquireStep
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun enabled => IpConfigEv.normal (.setAcquiring4 enabled))
      RfcFormIpReading.IpCall.acquiring
      (IpRecoveredPollRel (R := R) (MB := MB) hosts ctor) := by
  intro link ip log history active live
  let enabled := acquiringEnabled link.medium active
  let next : StackDriven.IpState R MB :=
    { ip with host := { ip.host with acquiring4 := if enabled then .OnLink else .No } }
  have exactSet : Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip enabled = ok next := by
    unfold next
    cases enabled <;> rfl
  obtain ⟨written, native, kept⟩ := ipConfigPollRel_acquireStep R MB hosts ctor link ip log history active
    live.to_configPollRel
  have same : written = next := Library.ok_inj (native.symm.trans exactSet)
  subst written
  obtain ⟨c, e4, e6, r4, r6, g4, g6, q, recovered⟩ := live
  refine ⟨next, exactSet, c, e4, e6, r4, r6, g4, g6, { q with acquiring4 := enabled },
    ⟨kept, ?_, recovered.entries, ipConfigRel_clock kept, recovered.aged⟩⟩
  exact { recovered.inv with
    pmax := ⟨recovered.inv.pmax.payload4, recovered.inv.pmax.payload6, recovered.inv.pmax.mtu6_eq,
      recovered.inv.pmax.mtu6_floor, recovered.inv.pmax.mtu6_le⟩
    acquiring4 := by
      change enabled = _
      unfold next
      cases enabled <;> rfl }

#print axioms IpRecoveredPollRel.of_ipRelHosts
#print axioms IpRecoveredPollRel.configure
#print axioms ipRecoveredPollRel_acquireStep

end StackGlue.Poll
