import StackProofs.Top.Glue.PollEntryIpControl
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollCachedGuardsCore
import IpLayer.Step.V4.Arrive
import IpLayer.Step.V6.Arrive

/-! Keep the IP constructor restrictions, host configuration, reassembly
facts and clocks together with the one-way acquisition commands. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip fictionet_stack IpLayerHost IpLayerSend IpLayerTop
open IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip.Host Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The IP state relation at the interface boundary. Its history includes
the acquisition input, which has no matching transport answer. -/
structure IpControlAt (hosts : Whole.Hosts) (cfg : Config)
    (v4 : List Cidr4) (v6 : IpLayerHost.Addresses6) (g4 : List U32) (g6 : List U128)
    (ctor : Whole.State → Prop) (ip : StackDriven.IpState im)
    (log : List Whole.Ev) (calls : List IpControlEv) (q : Whole.State) : Prop where
  runs : DrawsRun hosts ctor (IpLayerId4.counterOf cfg) (IpLayerId4.hostIds ip.host) log q
  host : IpLayerTop.HostIs (StackEffect.stackMem im) hosts q (hostOf cfg v4 v6 g4 g6)
  inv : IpInv (StackEffect.stackMem im) cfg v4 v6 g4 g6 ip q
  entries : ReasmV6Inv (hostOf cfg v4 v6 g4 g6) q.reasm
  kept : Kept (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading log calls
  clock : ip.host.now.val = (Whole.wholeAnyIds4 hosts ipChoices).latest log
  aged : q.aged = ip.host.now.val
  anyIpOff : cfg.any_ip = false

namespace IpControlAt

variable {hosts : Whole.Hosts} {cfg : Config}
  {v4 : List Cidr4} {v6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
  {ctor : Whole.State → Prop} {ip : StackDriven.IpState im}
  {log : List Whole.Ev} {calls : List IpControlEv} {q : Whole.State}

local notation "AtIp" => IpControlAt hosts cfg v4 v6 g4 g6 ctor
local notation "hostRfc" => Whole.wholeAnyIds4 hosts ipChoices
local notation "ipMem" => StackEffect.stackMem im
local notation "takes" => StackDriven.Prepare.ipTakes im
local notation "arriveFn" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive

theorem runs_init (live : AtIp ip log calls q) : IpLayerRuns.Runs hosts ipChoices log q :=
  live.runs.runs

/-- A setter keeps the full relation, including the constructor's
restriction on the starting host. The control input leaves time unchanged. -/
theorem set {s after : stackOn! lm im} {active : Bool}
    (live : AtIp s.ip log calls q) (write : Stack.set_acquiring4 lm.mem im.mem s active = ok after) :
    let enabled := match s.link.medium with | .Ethernet => active | .Ip => false
    AtIp after.ip (log ++ [.setAcquiring4 enabled])
      (calls ++ [.above (.call (.acquiring enabled))]) { q with acquiring4 := enabled } := by
  intro enabled
  obtain ⟨q', _, post, kept⟩ := set_acquiring4_kept live.runs_init live.inv live.kept write
  have next : q' = { q with acquiring4 := enabled } := post.step
  have same : after.ip.host.now = s.ip.host.now := by
    have h := post.set_eq
    unfold Ip.set_acquiring4 at h
    cases m : s.link.medium <;> cases active <;> simp only [m, Bool.false_eq_true, ↓reduceIte] at h <;>
      rw [← Library.ok_inj h]
  obtain ⟨runs, host⟩ := runs_snoc_nr live.runs live.host post.step (by simp [Whole.Ev.Reconfig]) (by simp [Whole.Ev.SetsHost])
    (.kept rfl post.ident4_eq (by rw [same]))
  rw [← next]
  refine ⟨runs, host, post.inv, ?_, kept, ?_, ?_, live.anyIpOff⟩
  · rw [next]
    exact live.entries
  · rw [same, live.clock, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none _ _ rfl, Nat.max_zero]
  · rw [next, same]
    exact live.aged

private theorem time (live : AtIp ip log calls q) (tick : U64) :
    (hostRfc).clock log tick = max (callNow tick).val ip.host.now.val ∧
      (hostRfc).clock log tick < U64.max := by
  rw [Machines.Rfc.clock, ← live.clock, callNow_val, Machines.callTime]
  exact ⟨rfl, by have := live.inv.nowBelowMax; omega⟩

/-- The actual IPv4 arrival following a setting has the full IP packet
specification at the same RFC clock, also in acquisition mode. -/
theorem ipv4 (live : AtIp ip log calls q) (tick : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a next, (takes).arrive ip tick (.Packet (.Ipv4 p link)) = ok (a, next) ∧
      V4ArrivePost ipMem cfg v4 v6 g4 g6 ip q (callNow tick) ((hostRfc).clock log tick)
        link p a next := by
  obtain ⟨same, bound⟩ := live.time tick
  obtain ⟨a, next, post⟩ := v4_arrive_spec ipMem cfg v4 v6 g4 g6 ip q live.inv live.entries
    (live.inv.unfinished live.runs_init) _ _ same bound link p
  refine ⟨a, next, ?_, post⟩
  have empty : (ip.host.routes4_len != 0#usize) = false := by rw [live.inv.routes4Empty]; decide
  change arriveFn ipMem ip tick (.Packet (.Ipv4 p link)) = ok (a, next)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
  simp only [call_time_eq, empty, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  exact post.run

/-- IPv6 delivery keeps using the same retained reassembly evidence. -/
theorem ipv6 (live : AtIp ip log calls q) (tick : U64) (mc : Bool) (p : Slice U8) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    ∃ a next, (takes).arrive ip tick (.Packet (.Ipv6 p mc)) = ok (a, next) ∧
      ArriveBody6 ipMem cfg v4 v6 g4 g6 ip q (callNow tick) ((hostRfc).clock log tick)
        link p a next := by
  intro link
  obtain ⟨same, bound⟩ := live.time tick
  obtain ⟨a, next, read, post⟩ := v6_arrive_spec ipMem cfg v4 v6 g4 g6 ip q live.inv
    live.entries (live.inv.unfinished live.runs_init) _ _ same bound link p
  refine ⟨a, next, ?_, post⟩
  have cast : cast6 mc = ok link := by unfold cast6; cases mc <;> rfl
  have empty : (ip.host.routes6_len != 0#usize) = false := by rw [live.inv.routes6Empty]; decide
  change arriveFn ipMem ip tick (.Packet (.Ipv6 p mc)) = ok (a, next)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
  simp only [call_time_eq, empty, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, cast, read]

#print axioms set
#print axioms ipv4
#print axioms ipv6

end IpControlAt

end StackGlue.Poll
