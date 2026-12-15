import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.PollUdpActiveNetworkHistory

/-! Component-fixed-point transfer and first settled `.Sent` UDP continuation
for `InterfaceOf.udp_step` on Bare IP and Ethernet (including active zero-source
IPv4-broadcast bootstrap packets).

Parameterized over the generic shared Link/IP preservation hooks
(`UdpSentQuietHooks`) so concrete component preservation proofs stay single-sourced
with TCP transmit lower-quiet leaves. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (chainPrepare ipLayer linkTakes networkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

section UdpSentLowerQuiet

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Generic component fixed-point preservation hooks for shared Link and IP
emission operations, keeping concrete component proofs single-sourced. -/
structure UdpSentQuietHooks (R MB : Usize)
    (linkV6Guard : StackDriven.LinkState → U64 → Prop) : Prop where
  ipWrapFixed :
    ∀ {ip ip' : StackDriven.IpState R MB} {req : fictionet_interface_datagrams.IpSend U32 Unit}
      {sIn sOut : Slice U8} {tick : U64},
      (ipLayer R MB).prepare ip tick = ok (none, ip) →
      (ipLayer R MB).wrap ip tick req sIn = ok (ip', sOut) →
      (ipLayer R MB).prepare ip' tick = ok (none, ip')
  linkSendToFixed :
    ∀ {l l' : StackDriven.LinkState} {req : fictionet_interface_packets.Frame U32}
      {mac : Std.Array U8 6#usize} {tick : U64},
      linkTakes.LayerInst.prepare l tick = ok (none, l) →
      fictionet_layer_link.Link.send_to linkMem l req = ok (.Now mac, l') →
      linkTakes.LayerInst.prepare l' tick = ok (none, l')
  linkSendToGuard :
    ∀ {l l' : StackDriven.LinkState} {req : fictionet_interface_packets.Frame U32}
      {mac : Std.Array U8 6#usize} {tick : U64},
      linkV6Guard l tick →
      fictionet_layer_link.Link.send_to linkMem l req = ok (.Now mac, l') →
      linkV6Guard l' tick
  linkWrapV6Fixed :
    ∀ {l l' : StackDriven.LinkState} {req : fictionet_interface_packets.Frame U32}
      {nh : Std.Array U8 16#usize} {mac : Std.Array U8 6#usize} {sIn sOut : Slice U8} {tick : U64},
      req.next_hop = .V6 nh → linkV6Guard l tick →
      linkTakes.LayerInst.prepare l tick = ok (none, l) →
      fictionet_layer_link.Link.wrap_resolved linkMem l tick req mac sIn = ok (l', sOut) →
      linkTakes.LayerInst.prepare l' tick = ok (none, l')

/-- Bare IP (`isIp = true`) `.Sent` UDP retains both component prepare fixed points
using only `Ip.wrap` preservation (zero Link hook, zero clock ceiling). -/
theorem udp_sent_bareIp_fixed_points_of_hook {before after : Stack R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (ipWrapFixed :
      ∀ {ip ip' : StackDriven.IpState R MB} {req : fictionet_interface_datagrams.IpSend U32 Unit}
        {sIn sOut : Slice U8} {tick : U64},
        (ipLayer R MB).prepare ip tick = ok (none, ip) →
        (ipLayer R MB).wrap ip tick req sIn = ok (ip', sOut) →
        (ipLayer R MB).prepare ip' tick = ok (none, ip'))
    (ops : UdpSentLowerOps true before after req)
    (hLinkQuiet : linkTakes.LayerInst.prepare before.link before.last_now = ok (none, before.link))
    (hIpQuiet : (ipLayer R MB).prepare before.ip before.last_now = ok (none, before.ip)) :
    linkTakes.LayerInst.prepare after.link after.last_now = ok (none, after.link) ∧
    (ipLayer R MB).prepare after.ip after.last_now = ok (none, after.ip) := by
  cases ops with
  | bareIpShort _ _ _ _ hLink hIp _ hNow => rw [hLink, hIp, hNow]; exact ⟨hLinkQuiet, hIpQuiet⟩
  | bareIpWrap _ _ _ _ _ _ hWrap hLink _ hNow =>
    rw [hLink, hNow]; exact ⟨hLinkQuiet, ipWrapFixed hIpQuiet hWrap⟩
  | ethShort h | ethV4 h | ethV6 h => cases h

/-- Any IPv4 (including zero-source limited-broadcast bootstrap) `.Sent` UDP step
on either medium retains both component prepare fixed points without any IPv6
`Link.wrap_resolved` hook or clock ceiling. -/
theorem udp_sent_v4_fixed_points_of_hooks {isIp : Bool} {before after : Stack R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {d : Std.Array U8 4#usize}
    (ipWrapFixed :
      ∀ {ip ip' : StackDriven.IpState R MB} {req : fictionet_interface_datagrams.IpSend U32 Unit}
        {sIn sOut : Slice U8} {tick : U64},
        (ipLayer R MB).prepare ip tick = ok (none, ip) →
        (ipLayer R MB).wrap ip tick req sIn = ok (ip', sOut) →
        (ipLayer R MB).prepare ip' tick = ok (none, ip'))
    (linkSendToFixed :
      ∀ {l l' : StackDriven.LinkState} {req : fictionet_interface_packets.Frame U32}
        {mac : Std.Array U8 6#usize} {tick : U64},
        linkTakes.LayerInst.prepare l tick = ok (none, l) →
        fictionet_layer_link.Link.send_to linkMem l req = ok (.Now mac, l') →
        linkTakes.LayerInst.prepare l' tick = ok (none, l'))
    (ops : UdpSentLowerOps isIp before after req) (hDst : req.destination = .V4 d)
    (hNow : after.last_now = before.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare before.link before.last_now = ok (none, before.link))
    (hIpQuiet : (ipLayer R MB).prepare before.ip before.last_now = ok (none, before.ip)) :
    linkTakes.LayerInst.prepare after.link after.last_now = ok (none, after.link) ∧
    (ipLayer R MB).prepare after.ip after.last_now = ok (none, after.ip) := by
  obtain ⟨-, hLinkCase, hIpCase⟩ := udp_sent_v4_never_ethV6 ops hDst
  rw [hNow]
  constructor
  · rcases hLinkCase with hEq | ⟨_, _, _, -, hS⟩
    · rw [hEq]; exact hLinkQuiet
    · exact linkSendToFixed hLinkQuiet hS
  · rcases hIpCase with hEq | ⟨_, _, hW⟩
    · rw [hEq]; exact hIpQuiet
    · exact ipWrapFixed hIpQuiet hW

/-- On Ethernet with an uncached limited-broadcast entry (or on Bare IP), an actual
zero-source (`0.0.0.0`), IPv4-broadcast (`255.255.255.255`) `.Sent` UDP step leaves
`link` completely identical and retains both component prepare fixed points using
only `Ip.wrap` preservation. -/
theorem udp_sent_bootstrap_uncached_fixed_points_of_hook {isIp : Bool} {before after : Stack R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (ipWrapFixed :
      ∀ {ip ip' : StackDriven.IpState R MB} {req : fictionet_interface_datagrams.IpSend U32 Unit}
        {sIn sOut : Slice U8} {tick : U64},
        (ipLayer R MB).prepare ip tick = ok (none, ip) →
        (ipLayer R MB).wrap ip tick req sIn = ok (ip', sOut) →
        (ipLayer R MB).prepare ip' tick = ok (none, ip'))
    (ops : UdpSentLowerOps isIp before after req) (hBoot : IsBootstrapBroadcastRequest req)
    (hNow : after.last_now = before.last_now)
    (hEthUncached : isIp = false →
      before.link.medium = .Ethernet ∧
      fictionet_layer_link.Link.cached_link linkMem before.link core.num.U32.MAX before.link.now =
        ok none)
    (hLinkQuiet : linkTakes.LayerInst.prepare before.link before.last_now = ok (none, before.link))
    (hIpQuiet : (ipLayer R MB).prepare before.ip before.last_now = ok (none, before.ip)) :
    after.link = before.link ∧
    linkTakes.LayerInst.prepare after.link after.last_now = ok (none, after.link) ∧
    (ipLayer R MB).prepare after.ip after.last_now = ok (none, after.ip) := by
  obtain ⟨-, -, -, -, hEthEq, hIpCase⟩ := udp_sent_bootstrap_broadcast_plan_frame ops hBoot
  have hLinkEq : after.link = before.link := by
    cases isIp with
    | true =>
      cases ops with
      | bareIpShort _ _ _ _ hL _ _ _ | bareIpWrap _ _ _ _ _ _ _ hL _ _ => exact hL
      | ethShort h | ethV4 h | ethV6 h => cases h
    | false => obtain ⟨hMed, hNoCache⟩ := hEthUncached rfl; exact hEthEq hMed hNoCache
  refine ⟨hLinkEq, by rw [hLinkEq, hNow]; exact hLinkQuiet, ?_⟩
  rw [hNow]; rcases hIpCase with hEq | ⟨_, _, hW⟩
  · rw [hEq]; exact hIpQuiet
  · exact ipWrapFixed hIpQuiet hW

/-- Full parameterized component-fixed-point transfer across any `.Sent` UDP step
on either medium, requiring `linkV6Guard` only on the Ethernet IPv6 branch. -/
theorem udp_sent_fixed_points_of_hooks {linkV6Guard : StackDriven.LinkState → U64 → Prop}
    {isIp : Bool} {before after : Stack R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (hooks : UdpSentQuietHooks R MB linkV6Guard) (ops : UdpSentLowerOps isIp before after req)
    (hGuard : isIp = false → linkV6Guard before.link before.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare before.link before.last_now = ok (none, before.link))
    (hIpQuiet : (ipLayer R MB).prepare before.ip before.last_now = ok (none, before.ip)) :
    linkTakes.LayerInst.prepare after.link after.last_now = ok (none, after.link) ∧
    (ipLayer R MB).prepare after.ip after.last_now = ok (none, after.ip) := by
  cases ops with
  | bareIpShort _ _ _ _ hLink hIp _ hNow => rw [hLink, hIp, hNow]; exact ⟨hLinkQuiet, hIpQuiet⟩
  | bareIpWrap _ _ _ _ _ _ hWrap hLink _ hNow =>
    rw [hLink, hNow]; exact ⟨hLinkQuiet, hooks.ipWrapFixed hIpQuiet hWrap⟩
  | ethShort _ _ _ _ _ hSendTo hIp _ hNow =>
    rw [hIp, hNow]; exact ⟨hooks.linkSendToFixed hLinkQuiet hSendTo, hIpQuiet⟩
  | ethV4 _ _ _ _ _ _ _ hSendTo _ _ hWrap _ _ _ _ hNow =>
    rw [hNow]; exact ⟨hooks.linkSendToFixed hLinkQuiet hSendTo, hooks.ipWrapFixed hIpQuiet hWrap⟩
  | ethV6 hIsIp _ _ _ _ _ _ _ _ hHop hSendTo _ _ hWrap _ _ hLinkWrap _ hLink _ hNow =>
    rw [hLink, hNow]
    exact ⟨hooks.linkWrapV6Fixed hHop (hooks.linkSendToGuard (hGuard hIsIp) hSendTo)
      (hooks.linkSendToFixed hLinkQuiet hSendTo) hLinkWrap, hooks.ipWrapFixed hIpQuiet hWrap⟩

/-- From any native `.Sent` `InterfaceOf.udp_step` and `UdpSentQuietHooks`, derives
`LowerStackReady`, transferred component fixed points, and the exact joined
`chainPrepare = ok (none, ⟨after.link, after.ip, .Nothing⟩)` receipt. -/
theorem udp_step_sent_chainPrepare_none_of_hooks
    {linkV6Guard : StackDriven.LinkState → U64 → Prop} (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (control : Control) (hooks : UdpSentQuietHooks R MB linkV6Guard)
    (hReady : LowerStackReady s.stack)
    (hGuard : isIp = false → linkV6Guard s.stack.link s.stack.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (none, s.stack.link))
    (hIpQuiet : (ipLayer R MB).prepare s.stack.ip s.stack.last_now = ok (none, s.stack.ip))
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    LowerStackReady s'.stack ∧
    linkTakes.LayerInst.prepare s'.stack.link s'.stack.last_now = ok (none, s'.stack.link) ∧
    (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) ∧
    chainPrepare R MB (joinedView s' set' control).lower s'.stack.last_now =
      ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨⟨_, ops⟩, -, -, -⟩ := udp_step_sent_lower_ops isIp driver tcp udp step
  obtain ⟨hReady', -, -⟩ := udp_step_keeps_ready isIp driver tcp udp step hReady
  obtain ⟨hLink', hIp'⟩ := udp_sent_fixed_points_of_hooks hooks ops hGuard hLinkQuiet hIpQuiet
  exact ⟨hReady', hLink', hIp',
    chainPrepare_none_of_fixed_points s'.stack control.networkPending hLink' hIp'⟩

end UdpSentLowerQuiet

section FirstContinuation

open Machines Machines.Calls
open fictionet_interface_packets (Frame)

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

/-- First settled `.Sent` UDP continuation via `PollUdpActiveNetworkHistory.udp_step_exact_with_network`
with zero external `ExactLowerQuiet` oracle. -/
theorem udp_sent_first_continuation_of_hooks
    {Q A : Type} {base : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop}
    {linkV6Guard : StackDriven.LinkState → U64 → Prop}
    {dev0 : D} {ops : List (FrameOp D)}
    {before : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {ptMid : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {went₂ : iface.Went}
    (netHooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (quietHooks : UdpSentQuietHooks R MB linkV6Guard)
    (hGuard : isIp = false → linkV6Guard before.ifaceState.stack.link before.ifaceState.stack.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare before.ifaceState.stack.link
      before.ifaceState.stack.last_now = ok (none, before.ifaceState.stack.link))
    (hIpQuiet : (ipLayer R MB).prepare before.ifaceState.stack.ip
      before.ifaceState.stack.last_now = ok (none, before.ifaceState.stack.ip))
    (step₁ : iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.ifaceState now
      before.dev before.sockets = ok (.Sent, ptMid.concrete.toTuple))
    (reachMid : PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial ptMid.joined)
    (txMid : TxDeviceTrace driver now dev0 ops ptMid.concrete.dev)
    (liveMid : UdpNetworkLiveEgressPoint tcp udp
      (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) ptMid)
    (step₂ : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ptMid.concrete.ifaceState now
      ptMid.concrete.dev ptMid.concrete.sockets = ok (went₂, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went₂ after := by
  obtain ⟨⟨_, ops₁⟩, -, -, -⟩ := udp_step_sent_lower_ops isIp driver tcp udp step₁
  obtain ⟨hLinkMid, hIpMid⟩ :=
    udp_sent_fixed_points_of_hooks quietHooks ops₁ hGuard hLinkQuiet hIpQuiet
  have hChainQuiet :
      (networkTakes R MB).LayerInst.prepare
        (joinedView ptMid.concrete.ifaceState ptMid.concrete.sockets ptMid.control).lower
        ptMid.concrete.ifaceState.stack.last_now =
      ok (none, ⟨ptMid.concrete.ifaceState.stack.link, ptMid.concrete.ifaceState.stack.ip, .Nothing⟩) :=
    chainPrepare_none_of_fixed_points ptMid.concrete.ifaceState.stack ptMid.control.networkPending
      hLinkMid hIpMid
  exact udp_step_exact_with_network netHooks keepStackReady extract reachMid txMid liveMid
    hChainQuiet step₂

/-- First settled `.Sent` continuation for a zero-source (`0.0.0.0`), limited-broadcast
(`255.255.255.255`) IPv4 bootstrap UDP step on either medium, needing no IPv6
`Link.wrap_resolved` hook or clock ceiling. -/
theorem udp_sent_bootstrap_first_continuation_of_hooks
    {Q A : Type} {base : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop}
    {dev0 : D} {ops : List (FrameOp D)}
    {before : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {ptMid : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {went₂ : iface.Went}
    {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (netHooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (ipWrapFixed :
      ∀ {ip ip' : StackDriven.IpState R MB} {req : fictionet_interface_datagrams.IpSend U32 Unit}
        {sIn sOut : Slice U8} {tick : U64},
        (ipLayer R MB).prepare ip tick = ok (none, ip) →
        (ipLayer R MB).wrap ip tick req sIn = ok (ip', sOut) →
        (ipLayer R MB).prepare ip' tick = ok (none, ip'))
    (linkSendToFixed :
      ∀ {l l' : StackDriven.LinkState} {req : fictionet_interface_packets.Frame U32}
        {mac : Std.Array U8 6#usize} {tick : U64},
        linkTakes.LayerInst.prepare l tick = ok (none, l) →
        fictionet_layer_link.Link.send_to linkMem l req = ok (.Now mac, l') →
        linkTakes.LayerInst.prepare l' tick = ok (none, l'))
    (ops₁ : UdpSentLowerOps isIp before.ifaceState.stack ptMid.concrete.ifaceState.stack req)
    (hBoot : IsBootstrapBroadcastRequest req)
    (hNow : ptMid.concrete.ifaceState.stack.last_now = before.ifaceState.stack.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare before.ifaceState.stack.link
      before.ifaceState.stack.last_now = ok (none, before.ifaceState.stack.link))
    (hIpQuiet : (ipLayer R MB).prepare before.ifaceState.stack.ip
      before.ifaceState.stack.last_now = ok (none, before.ifaceState.stack.ip))
    (reachMid : PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial ptMid.joined)
    (txMid : TxDeviceTrace driver now dev0 ops ptMid.concrete.dev)
    (liveMid : UdpNetworkLiveEgressPoint tcp udp
      (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) ptMid)
    (step₂ : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ptMid.concrete.ifaceState now
      ptMid.concrete.dev ptMid.concrete.sockets = ok (went₂, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went₂ after := by
  obtain ⟨_, d, -, hDst, -, -⟩ := hBoot
  obtain ⟨hLinkMid, hIpMid⟩ :=
    udp_sent_v4_fixed_points_of_hooks ipWrapFixed linkSendToFixed ops₁ hDst hNow hLinkQuiet hIpQuiet
  have hChainQuiet :
      (networkTakes R MB).LayerInst.prepare
        (joinedView ptMid.concrete.ifaceState ptMid.concrete.sockets ptMid.control).lower
        ptMid.concrete.ifaceState.stack.last_now =
      ok (none, ⟨ptMid.concrete.ifaceState.stack.link, ptMid.concrete.ifaceState.stack.ip, .Nothing⟩) :=
    chainPrepare_none_of_fixed_points ptMid.concrete.ifaceState.stack ptMid.control.networkPending
      hLinkMid hIpMid
  exact udp_step_exact_with_network netHooks keepStackReady extract reachMid txMid liveMid
    hChainQuiet step₂

end FirstContinuation

end StackGlue.Poll
