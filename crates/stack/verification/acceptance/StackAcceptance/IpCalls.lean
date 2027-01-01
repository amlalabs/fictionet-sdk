import StackProofs.Acceptance.OnMemory
import FictionetStack
import IpLayer.Top.Form.Groups
import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Tx.Memory

/-! # The calls the running stack makes to IP

`Calls` has every function of IP the stack calls. `shipped` is the generated code. A configure and a
group call are several calls to IP in one function of the stack; `configureIp` and `groupIp` are those
calls in their order, and `Calls.AsStack` says that the stack's own functions do to IP what they do. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_layer_ip fictionet_stack
open IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAcceptance.IpRuns

/-- IP as the stack holds it, on the memory `im`. -/
abbrev IpState (im : IpMemory) := StackEffect.StackIp im
abbrev IpHeld (im : IpMemory) :=
  Host im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) im.Reassembly im.Messages
    im.MessageBytes (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- The layer's trait instance, and its `Layer` part. -/
abbrev ipTakes (im : IpMemory) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
    (ipMem im)

abbrev Upward := fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.Errored (Slice U8))

abbrev IpTakes (im : IpMemory) := layer.Takes (IpState im) (fictionet_interface_packets.ToIp (Slice U8)) Upward
  fictionet_interface_packets.Taken
  (layer.PairRefusal Upward (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
  (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (fictionet_interface_packets.Frame U32)
  fictionet_interface_datagrams.SendRefusal (Option Refused)

/-- The IPv4 addresses `from`, the first `n`, given one by one to the host. -/
def addAll4 {im : IpMemory} : List Cidr4 → IpHeld im → Result (IpHeld im)
  | [], host => ok host
  | cidr :: rest, host => do
      let (_, host) ← Host.add4 (ipMem im) host cidr
      addAll4 rest host

/-- How many addresses are read of a configure that names `n`. -/
def named (n : Usize) : Usize := if n.val ≤ 8 then n else 8#usize

/-- The calls to IP in `Stack.configure`, in their order. -/
def configureIp {im : IpMemory} (ip : IpState im) (now : U64) (addrs4 : Array Cidr4 8#usize) (n4 : Usize)
    (addrs6 : Array Cidr6 8#usize) (n6 : Usize) (routing : given.Routing) : Result (Bool × IpState im) := do
  let s4 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4))
    addrs4 { «end» := named n4 }
  let s6 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr6))
    addrs6 { «end» := named n6 }
  let valid ← Ip.addrs_valid (ipMem im) s4 s6
  if valid then
    let host ← Host.set_now (ipMem im) ip.host now
    let (redirect, host) ← Host.take_redirect4 (ipMem im) host now
    let host ← addAll4 s4.val { host with v4_len := 0#usize }
    let host ← install_routes im.mem host now routing
    let ip ← Ip.configured (ipMem im) { ip with host := host }
    let ip ← Ip.set_gateway4 (ipMem im) ip now routing.gateway4 redirect
    let ip ← Ip.configure6 (ipMem im) ip now s6 routing.gateway6
    ok (true, ip)
  else ok (false, ip)

/-- A group call that IP took leaves its report to send. -/
def reported {im : IpMemory} (ip : IpState im) (host : IpHeld im) (done : Bool) (report : reports.GroupReport) :
    Result (Bool × IpState im) :=
  if done then do
    let reports ← reports.GroupReports.add host.reports report
    ok (true, { ip with host := { host with reports := reports } })
  else ok (false, { ip with host := host })

/-- The calls to IP in the stack's four group functions. -/
def groupIp {im : IpMemory} (ip : IpState im) : MulticastCall → Result (Bool × IpState im)
  | .join4 group => do
      let (done, host) ← Host.join_group4 (ipMem im) ip.host group
      reported ip host done (.Join4 group)
  | .leave4 group => do
      let (done, host) ← Host.leave_group4 (ipMem im) ip.host group
      reported ip host done (.Leave4 group)
  | .join6 group => do
      let (done, host) ← Host.join_group6 (ipMem im) ip.host group
      reported ip host done (.Join6 group)
  | .leave6 group => do
      let (done, host) ← Host.leave_group6 (ipMem im) ip.host group
      reported ip host done (.Leave6 group)

/-- The stack's function for a group call. -/
def groupStack {im : IpMemory} (stack : stackOn! lm im) : MulticastCall → Result (Bool × stackOn! lm im)
  | .join4 group => Stack.join_group4 lm.mem im.mem stack group
  | .leave4 group => Stack.leave_group4 lm.mem im.mem stack group
  | .join6 group => Stack.join_group6 lm.mem im.mem stack group
  | .leave6 group => Stack.leave_group6 lm.mem im.mem stack group

/-- Every function of IP the stack calls, over IP on the memory `im`. -/
structure Calls (im : IpMemory) where
  new : im.Arenas → Usize → Array U8 32#usize → Result (Option (IpState im))
  takes : IpTakes im
  /-- What the user sets. -/
  configure : IpState im → U64 → Array Cidr4 8#usize → Usize → Array Cidr6 8#usize → Usize → given.Routing →
    Result (Bool × IpState im)
  group : IpState im → MulticastCall → Result (Bool × IpState im)
  setAnyIp : IpState im → U64 → Bool → Result (IpState im)
  setLoopback : IpState im → Bool → Result (IpState im)
  setTimeout : IpState im → U64 → Result (Bool × IpState im)
  setAcquiring : IpState im → Bool → Result (IpState im)
  /-- What the transports ask and report. -/
  sizes4 : IpState im → U64 → U32 × U32 × U8 → Result (U32 × U32)
  sizes6 : IpState im → U128 → Result (U32 × U32)
  pathTooBig : IpState im → U64 → fictionet_interface_datagrams.TooBig → Result (IpState im)
  /-- The way out beside the layer's own calls. -/
  headerFor : IpState im → fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading →
    Result (layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)
  pathClock : IpState im → U64 → Result (IpState im)
  /-- What the stack reads. -/
  holds4 : IpState im → U32 → Result Bool
  holds6 : IpState im → U128 → Result Bool
  hasGroup4 : IpState im → U32 → Result Bool
  hasGroup6 : IpState im → U128 → Result Bool
  anyIp : IpState im → Result Bool
  timeout : IpState im → Result U64
  mtu : IpState im → Result Usize

/-- The generated code. -/
def shipped (im : IpMemory) : Calls im where
  new := ip_layer im.mem
  takes := ipTakes im
  configure := configureIp
  group := groupIp
  setAnyIp := Ip.set_any_ip (ipMem im)
  setLoopback := Ip.set_loopback (ipMem im)
  setTimeout := Ip.set_reassembly_timeout_ms (ipMem im)
  setAcquiring := Ip.set_acquiring4 (ipMem im)
  sizes4 := Ip.max_sizes4 (ipMem im)
  sizes6 := Ip.max_sizes6 (ipMem im)
  pathTooBig := Ip.path_too_big (ipMem im)
  headerFor := fun ip send => Host.header_for (ipMem im) ip.host send
  pathClock := fun ip now => do let host ← Host.path_mtu_clock (ipMem im) ip.host now; ok { ip with host := host }
  holds4 := fun ip => Host.holds4 (ipMem im) ip.host
  holds6 := fun ip => Host.holds6 (ipMem im) ip.host
  hasGroup4 := fun ip => Host.has_group4 (ipMem im) ip.host
  hasGroup6 := fun ip => Host.has_group6 (ipMem im) ip.host
  anyIp := Ip.any_ip (ipMem im)
  timeout := Ip.reassembly_timeout_ms (ipMem im)
  mtu := Ip.mtu (ipMem im)

/-- The stack's configure and group functions, when they return, did to IP what `calls` does, on the memory `lm` of the link. -/
structure Calls.AsStack (lm : _root_.Link.Calls.LinkMemory) {im : IpMemory} (calls : Calls im) : Prop where
  configure : ∀ (stack after : stackOn! lm im) addrs4 n4 addrs6 n6 routing done,
    Stack.configure lm.mem im.mem stack addrs4 n4 addrs6 n6 routing = ok (done, after) →
      calls.configure stack.ip stack.last_now addrs4 n4 addrs6 n6 routing = ok (done, after.ip)
  group : ∀ (stack after : stackOn! lm im) call done, groupStack stack call = ok (done, after) →
    calls.group stack.ip call = ok (done, after.ip)

end StackAcceptance.IpRuns
