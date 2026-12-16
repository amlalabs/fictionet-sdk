import StackProofs.Top.Glue.PollNativeTransportRouteSuffix
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerIpClock

/-! # IP after one transport wrap: history, route and clock

The same native `header_for` and `wrap` calls extend the reached IP history by
the route lookup of this very request, and leave the clock and route cache the
next send starts from. Both media and both address families. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6 Machines Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP's state `next` after it wrapped `data`, asked for by `rq`, into
`packet` from `s` at the call time `now`. Its history gained `event`, the send
of this packet, and `age`, the clock IP read back. -/
structure TransportIpReturn (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) (s next : StackDriven.IpState R MB) (now : U64)
    (rq : IpSend U32 Unit) (hd : layer.Header (Frame U32)) (data packet : List U8)
    (l : List IpNativeRoutedEv) (h : List IpEv) (event age : IpNativeRoutedEv) : Prop where
  /-- The transport's octets are the payload of the packet. -/
  payload : packet.drop hd.len.val = data
  /-- The send names this request, this packet and its next hop, and the clock
  IP held when it looked up the route. -/
  sends : NativeTransportFrameEvent next.host.now.val s.host.now.val (sendOf rq (wire data))
    ⟨addrOf hd.requested.next_hop, wire packet, hd.requested.tos.val⟩ event
  aged : ∃ k4 k6, age = .evolved (.normal (.age next.host.now.val k4 k6))
  /-- IP took the transport's SEND and handed down the packet. -/
  ip : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor next (l ++ [event, age])
    (h ++ [.above (.unit rq data), .down (.unit hd.requested packet)])
  ipAt : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now)
    [event, age]
  ipOnTime : OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l [event, age]
    ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now)
  /-- The longest-prefix lookup for this request's destination, in the state
  the history reached before the send. No selection means that no live static
  route matches. -/
  route : ∃ before after,
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ six₀ ctor) (IpNativeRoutedStep c₀ g4 g6) l before ∧
    IpNativeRoutedStep c₀ g4 g6 before event after ∧ NativeTransportRouteAt before event
  clock : next.host.now.val = callTime now
  routes : liveRoutes6 next = liveRoutes6 s
  fresh : Last6Fresh (liveRoutes6 next) next

theorem transport_ip_return_of_run {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {s next : StackDriven.IpState R MB} {now : U64}
    {rq : IpSend U32 Unit} {hd : layer.Header (Frame U32)} {input packet data : Slice U8}
    {l : List IpNativeRoutedEv} {h : List IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (fresh : Last6Fresh (liveRoutes6 s) s) (admitted : s.host.now.val ≤ callTime now)
    (ahead : liveRoutes6 s ≠ [] → s.host.last6.2.2 ≠ none → callTime now < s.host.last6_until.val)
    (ready : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (size : input.length = hd.len.val + rq.payload.val) (payload : input.val.drop hd.len.val = data.val)
    (run : (ipLayer R MB).wrap s now rq input = ok (next, packet)) :
    ∃ event age, TransportIpReturn c₀ e4₀ g4 g6 six₀ ctor s next now rq hd data.val packet.val l h
      event age := by
  obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) s _ _ ready
  obtain ⟨event, k4, k6, sends, _, behind, reached, timed, ordered⟩ :=
    live.transport_wrap_suffix ready (fun _ _ => ⟨fresh, admitted⟩) (by omega) run
  rw [payload] at sends behind reached
  obtain ⟨clock, routes, kept⟩ := ip_wrap_last6Fresh_of_admitted admitted (fun _ => ahead) run
  exact ⟨event, _, {
    payload := behind, sends, aged := ⟨k4, k6, rfl⟩, ip := reached, ipAt := timed, ipOnTime := ordered
    route := reached.transport_route_of_append, clock, routes, fresh := kept }⟩

#print axioms transport_ip_return_of_run

end StackGlue.Poll
