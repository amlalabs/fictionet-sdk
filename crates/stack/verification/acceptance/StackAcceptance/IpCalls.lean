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
open fictionet_core fictionet_layer_ip fictionet_stack
open IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAcceptance.IpRuns

/-- IP as the stack holds it, with `R` octets for reassembly and `MB` for its messages. -/
abbrev IpState (R MB : Usize) := StackEffect.StackIp R MB
abbrev IpHeld (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 16#usize)
    (Array U8 MB) (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- The layer's trait instance, and its `Layer` part. -/
abbrev ipTakes (R MB : Usize) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (ipMem R MB)

abbrev Upward := fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.Errored (Slice U8))

abbrev IpTakes (R MB : Usize) := layer.Takes (IpState R MB) (fictionet_interface_packets.ToIp (Slice U8)) Upward
  fictionet_interface_packets.Taken
  (layer.PairRefusal Upward (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
  (fictionet_interface_datagrams.IpSend U32 Unit) (fictionet_interface_packets.Frame U32)
  fictionet_interface_datagrams.SendRefusal (Option Refused)

/-- The IPv4 addresses `from`, the first `n`, given one by one to the host. -/
def addAll4 {R MB : Usize} : List Cidr4 → IpHeld R MB → Result (IpHeld R MB)
  | [], host => ok host
  | cidr :: rest, host => do
      let (_, host) ← Host.add4 (ipMem R MB) host cidr
      addAll4 rest host

/-- How many addresses are read of a configure that names `n`. -/
def named (n : Usize) : Usize := if n.val ≤ 8 then n else 8#usize

/-- The calls to IP in `Stack.configure`, in their order. -/
def configureIp {R MB : Usize} (ip : IpState R MB) (now : U64) (addrs4 : Array Cidr4 8#usize) (n4 : Usize)
    (addrs6 : Array Cidr6 8#usize) (n6 : Usize) (routing : given.Routing) : Result (Bool × IpState R MB) := do
  let s4 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4))
    addrs4 { «end» := named n4 }
  let s6 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr6))
    addrs6 { «end» := named n6 }
  let valid ← Ip.addrs_valid (ipMem R MB) s4 s6
  if valid then
    let host ← Host.set_now (ipMem R MB) ip.host now
    let (redirect, host) ← Host.take_redirect4 (ipMem R MB) host now
    let host ← addAll4 s4.val { host with v4_len := 0#usize }
    let host ← install_routes host now routing
    let ip ← Ip.configured (ipMem R MB) { ip with host := host }
    let ip ← Ip.set_gateway4 (ipMem R MB) ip now routing.gateway4 redirect
    let ip ← Ip.configure6 (ipMem R MB) ip now s6 routing.gateway6
    ok (true, ip)
  else ok (false, ip)

/-- The calls to IP in the stack's four group functions. -/
def groupIp {R MB : Usize} (ip : IpState R MB) : MulticastCall → Result (Bool × IpState R MB)
  | .join4 group => do
      let (done, host) ← Host.join_group4 (ipMem R MB) ip.host group
      let host ← if done then do let (_, host) ← Host.emit_igmp_report (ipMem R MB) host group; ok host else ok host
      ok (done, { ip with host := host })
  | .leave4 group => do
      let (done, host) ← Host.leave_group4 (ipMem R MB) ip.host group
      let host ← if done then do let (_, host) ← Host.emit_igmp_leave (ipMem R MB) host group; ok host else ok host
      ok (done, { ip with host := host })
  | .join6 group => do
      let (done, host) ← Host.join_group6 (ipMem R MB) ip.host group
      let host ← if done then do let (_, host) ← Host.emit_mld_report (ipMem R MB) host group true; ok host else ok host
      ok (done, { ip with host := host })
  | .leave6 group => do
      let (done, host) ← Host.leave_group6 (ipMem R MB) ip.host group
      let host ← if done then do let (_, host) ← Host.emit_mld_report (ipMem R MB) host group false; ok host else ok host
      ok (done, { ip with host := host })

/-- The stack's function for a group call. -/
def groupStack {R MB : Usize} (stack : stackOn! lm R MB) : MulticastCall → Result (Bool × stackOn! lm R MB)
  | .join4 group => Stack.join_group4 lm.mem stack group
  | .leave4 group => Stack.leave_group4 lm.mem stack group
  | .join6 group => Stack.join_group6 lm.mem stack group
  | .leave6 group => Stack.leave_group6 lm.mem stack group

/-- Every function of IP the stack calls, over IP with `R` octets for reassembly and `MB` for messages. -/
structure Calls (R MB : Usize) where
  new : Usize → Array U8 32#usize → Result (Option (IpState R MB))
  takes : IpTakes R MB
  /-- What the user sets. -/
  configure : IpState R MB → U64 → Array Cidr4 8#usize → Usize → Array Cidr6 8#usize → Usize → given.Routing →
    Result (Bool × IpState R MB)
  group : IpState R MB → MulticastCall → Result (Bool × IpState R MB)
  setAnyIp : IpState R MB → U64 → Bool → Result (IpState R MB)
  setLoopback : IpState R MB → Bool → Result (IpState R MB)
  setTimeout : IpState R MB → U64 → Result (Bool × IpState R MB)
  setAcquiring : IpState R MB → Bool → Result (IpState R MB)
  /-- What the transports ask and report. -/
  sizes4 : IpState R MB → U64 → U32 × U32 × U8 → Result (U32 × U32)
  sizes6 : IpState R MB → U128 → Result (U32 × U32)
  pathTooBig : IpState R MB → U64 → fictionet_interface_datagrams.TooBig → Result (IpState R MB)
  /-- The way out beside the layer's own calls. -/
  headerFor : IpState R MB → fictionet_interface_datagrams.IpSend U32 Unit →
    Result (layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)
  pathClock : IpState R MB → U64 → Result (IpState R MB)
  /-- What the stack reads. -/
  holds4 : IpState R MB → U32 → Result Bool
  holds6 : IpState R MB → U128 → Result Bool
  hasGroup4 : IpState R MB → U32 → Result Bool
  hasGroup6 : IpState R MB → U128 → Result Bool
  anyIp : IpState R MB → Result Bool
  timeout : IpState R MB → Result U64
  mtu : IpState R MB → Result Usize

/-- The generated code. -/
def shipped (R MB : Usize) : Calls R MB where
  new := ip_layer R MB
  takes := ipTakes R MB
  configure := configureIp
  group := groupIp
  setAnyIp := Ip.set_any_ip (ipMem R MB)
  setLoopback := Ip.set_loopback (ipMem R MB)
  setTimeout := Ip.set_reassembly_timeout_ms (ipMem R MB)
  setAcquiring := Ip.set_acquiring4 (ipMem R MB)
  sizes4 := Ip.max_sizes4 (ipMem R MB)
  sizes6 := Ip.max_sizes6 (ipMem R MB)
  pathTooBig := Ip.path_too_big (ipMem R MB)
  headerFor := fun ip send => Host.header_for (ipMem R MB) ip.host send
  pathClock := fun ip now => do let host ← Host.path_mtu_clock (ipMem R MB) ip.host now; ok { ip with host := host }
  holds4 := fun ip => Host.holds4 (ipMem R MB) ip.host
  holds6 := fun ip => Host.holds6 (ipMem R MB) ip.host
  hasGroup4 := fun ip => Host.has_group4 (ipMem R MB) ip.host
  hasGroup6 := fun ip => Host.has_group6 (ipMem R MB) ip.host
  anyIp := Ip.any_ip (ipMem R MB)
  timeout := Ip.reassembly_timeout_ms (ipMem R MB)
  mtu := Ip.mtu (ipMem R MB)

/-- The stack's configure and group functions, when they return, did to IP what `calls` does, on the memory `lm` of the link. -/
structure Calls.AsStack (lm : _root_.Link.Calls.LinkMemory) {R MB : Usize} (calls : Calls R MB) : Prop where
  configure : ∀ (stack after : stackOn! lm R MB) addrs4 n4 addrs6 n6 routing done,
    Stack.configure lm.mem stack addrs4 n4 addrs6 n6 routing = ok (done, after) →
      calls.configure stack.ip stack.last_now addrs4 n4 addrs6 n6 routing = ok (done, after.ip)
  group : ∀ (stack after : stackOn! lm R MB) call done, groupStack stack call = ok (done, after) →
    calls.group stack.ip call = ok (done, after.ip)

end StackAcceptance.IpRuns
