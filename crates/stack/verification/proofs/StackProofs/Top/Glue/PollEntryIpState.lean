import StackProofs.Top.Glue.PollEntryIpControl
import StackProofs.Top.Glue.PollEntryLive
import IpLayer.Step.V4.Arrive
import IpLayer.Step.V6.Arrive

/-! Keep the IP constructor restrictions, host configuration, reassembly
facts and clocks together with the one-way acquisition commands. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_stack IpLayerHost IpLayerSend IpLayerTop
open IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip.Host Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The IP state relation at the interface boundary. Its history includes
the acquisition input, which has no matching transport answer. -/
structure IpControlAt (hosts : Whole.Hosts) (cfg : Config)
    (v4 : List Cidr4) (v6 : IpLayerHost.Addresses6) (g4 : List U32) (g6 : List U128)
    (ctor : Whole.State → Prop) (ip : StackDriven.IpState R MB)
    (log : List Whole.Ev) (calls : List IpControlEv) (q : Whole.State) : Prop where
  runs : DrawsRun hosts ctor (IpLayerId4.counterOf cfg) (IpLayerId4.hostIds ip.host) log q
  host : IpLayerTop.HostIs hosts q (hostOf cfg v4 v6 g4 g6)
  inv : IpInv (StackEffect.stackMem R MB) cfg v4 v6 g4 g6 ip q
  entries : ReasmV6Inv (hostOf cfg v4 v6 g4 g6) q.reasm
  kept : Kept (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading log calls
  clock : ip.host.now.val = (Whole.wholeAnyIds4 hosts ipChoices).latest log
  aged : q.aged = ip.host.now.val
  anyIpOff : cfg.any_ip = false

namespace IpControlAt

variable {hosts : Whole.Hosts} {cfg : Config}
  {v4 : List Cidr4} {v6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
  {ctor : Whole.State → Prop} {ip : StackDriven.IpState R MB}
  {log : List Whole.Ev} {calls : List IpControlEv} {q : Whole.State}

local notation "AtIp" => IpControlAt hosts cfg v4 v6 g4 g6 ctor
local notation "hostRfc" => Whole.wholeAnyIds4 hosts ipChoices
local notation "ipMem" => StackEffect.stackMem R MB
local notation "takes" => StackDriven.Prepare.ipTakes R MB
local notation "arriveFn" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive

theorem of_hosts {base : Config} {original : List IpLayerTop.IpEv}
    (rel : IpRelHosts ipMem hosts base v4 g4 g6 ctor ip log original)
    (off : ip.host.config.any_ip = false) :
    ∃ cfg v6 q, GatewayOf base cfg ∧
      IpControlAt hosts cfg v4 v6 g4 g6 ctor ip log (original.map ipHostEvent) q := by
  obtain ⟨c, e, gateway, state, old⟩ := rel
  exact ⟨c, e, state, gateway, old.runs, old.host, old.inv, old.v6_entries,
    ip_control_of_kept old.kept, old.now_eq, old.aged,
    old.inv.cfgEq ▸ off⟩

theorem runs_init (live : AtIp ip log calls q) : IpLayerRuns.Runs hosts ipChoices log q :=
  live.runs.runs

/-- A setter keeps the full relation, including the constructor's
restriction on the starting host. The control input leaves time unchanged. -/
theorem set {s after : Stack R MB} {active : Bool}
    (live : AtIp s.ip log calls q) (write : Stack.set_acquiring4 s active = ok after) :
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
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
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
    live.entries (live.inv.unfinished live.runs_init) live.inv.owed.count_pos _ _ same bound link p
  refine ⟨a, next, ?_, post⟩
  have cast : cast6 mc = ok link := by unfold cast6; cases mc <;> rfl
  have empty : (ip.host.routes6_len != 0#usize) = false := by rw [live.inv.routes6Empty]; decide
  change arriveFn ipMem ip tick (.Packet (.Ipv6 p mc)) = ok (a, next)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  simp only [call_time_eq, empty, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, cast, read]

#print axioms of_hosts
#print axioms set
#print axioms ipv4
#print axioms ipv6

end IpControlAt

namespace PrefixLive

variable {TM UM TE UE B G C O U P D A : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
  {s : iface.InterfaceOf R MB} {after : Stack R MB} {active : Bool}
  {ss : sockets.SocketSet TM UM TE B G C O UE U P D A}
  {control : Control} {joined : Joined R MB TM UM B G C O U P D A}

local notation "Layers" => Joined R MB TM UM B G C O U P D A

/-- Thread the acquisition input through the IP relation while retaining
the typed socket caches. The Link state and the transport pair stay put. -/
theorem acquisition
    {hosts : Whole.Hosts} {cfg : Config} {v4 : List Cidr4} {v6 : IpLayerHost.Addresses6}
    {g4 : List U32} {g6 : List U128} {ctor : Whole.State → Prop}
    {log : List Whole.Ev} {calls : List IpControlEv} {q : Whole.State}
    (live : PrefixLive tcp udp
      (fun j => IpControlAt hosts cfg v4 v6 g4 g6 ctor j.lower.upper log calls q)
      s ss control joined)
    (write : Stack.set_acquiring4 s.stack active = ok after) :
    let enabled := match s.stack.link.medium with | .Ethernet => active | .Ip => false
    let j' := joinedView { s with stack := after } ss control
    PrefixLive tcp udp
      (fun j => IpControlAt hosts cfg v4 v6 g4 g6 ctor j.lower.upper
        (log ++ [.setAcquiring4 enabled]) (calls ++ [.above (.call (.acquiring enabled))])
        { q with acquiring4 := enabled }) { s with stack := after } ss control j' ∧
      j'.lower.lower = joined.lower.lower ∧ j'.upper = joined.upper := by
  have related := live.related
  unfold Related at related
  subst joined
  have post := IpControlAt.set live.invariant write
  obtain ⟨read, _⟩ := set_acquiring4_related s ss active live.related
  cases Library.ok_inj (write.symm.trans read)
  exact ⟨⟨rfl, post, live.cache, live.udpCount, live.udpNoNamed⟩, rfl, rfl⟩

/-- If the native mode already agrees with the command, the existing
joined reach suffices. This includes bare IP whenever acquisition is off. -/
theorem acquisition_unchanged {Q X : Type} {api : Api Layers Q X} {initial : Layers}
    {layers : Layers → Prop} (prior : PollReach tcp udp api initial joined)
    (live : PrefixLive tcp udp layers s ss control joined)
    (same : s.stack.ip.host.acquiring4 = match s.stack.link.medium with
      | .Ethernet => if active then .OnLink else .No
      | .Ip => .No)
    (write : Stack.set_acquiring4 s.stack active = ok after) :
    let j' := joinedView { s with stack := after } ss control
    PollReach tcp udp api initial j' ∧
      PrefixLive tcp udp layers { s with stack := after } ss control j' := by
  have related := live.related
  unfold Related at related
  subst joined
  have read := (set_acquiring4_related s ss active live.related).1
  have eq : after = s.stack := by
    have effect := Library.ok_inj (write.symm.trans read)
    cases medium : s.stack.link.medium <;> cases active <;>
      simp only [medium, Bool.false_eq_true, ↓reduceIte] at same effect <;>
      rw [← same] at effect <;> exact effect
  subst after
  exact ⟨prior, live⟩

#print axioms acquisition
#print axioms acquisition_unchanged

end PrefixLive
end StackGlue.Poll
