import StackProofs.Top.Glue.PollUdpSentLowerQuiet
import StackProofs.Top.Glue.PollUdpSentLinkHintFree
import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves
import StackProofs.Top.Glue.PollTcpSentLinkQuietLeaves
import StackProofs.Top.Glue.PollTcpSentLowerQuiet

/-! Concrete, single-sourced instantiation of `UdpSentQuietHooks` and the
exact-cursor `.Sent` UDP continuation from the verified Link and IP leaves
(`PollTcpSentIpQuietLeaves`, `PollTcpSentLinkQuietLeaves`,
`PollUdpSentLinkHintFree`, and `PollUdpSentLowerQuiet`).

Scope summary:
- Bare IP (`isIp = true`): 100% unconditional on raw component fixed-point
  prepares, with zero clock ceiling and zero Link guard.
- IPv4 destinations on Ethernet and active zero-source limited-broadcast
  (`0.0.0.0 -> 255.255.255.255`) bootstrap packets on either medium:
  unconditional on raw component fixed-point prepares, with zero clock ceiling.
- Full both-media coverage (`isIp = true` and `isIp = false`, IPv4 and IPv6):
  instantiates `UdpSentQuietHooks` under `UdpSentLinkV6Guard` (discharged on
  every public poll clock by `last_now ≤ facade.MAX_INSTANT_MS`), feeding
  directly into `PollUdpActiveNetworkHistory.udp_step_exact_with_network` with
  zero external `ExactLowerQuiet` oracle. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (chainPrepare ipLayer linkTakes networkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

section ConcreteHooks

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Concrete Ethernet IPv6 Link guard required by `Link.wrap_resolved` to
preserve a same-tick `Link.prepare = ok (none, ·)` fixed point: ND timers are
in the future, the owed queue is empty, the Link clock does not exceed `tick`,
and `tick` stays below the sharp `U64.max - 1` `Stale → Delay` ceiling. -/
def UdpSentLinkV6Guard (l : StackDriven.LinkState) (tick : U64) : Prop :=
  l.now < l.due ∧ l.owed_len = 0#usize ∧ l.now.val ≤ tick.val ∧ tick.val < U64.max - 1

/-- Any public poll clock (`tick ≤ facade.MAX_INSTANT_MS`) discharges the
clock-ceiling component of `UdpSentLinkV6Guard`. -/
theorem udpSentLinkV6Guard_of_max_instant_ms {l : StackDriven.LinkState} {tick : U64}
    (hnd : l.now < l.due) (hempty : l.owed_len = 0#usize)
    (hclk : l.now.val ≤ tick.val) (hmax : tick ≤ facade.MAX_INSTANT_MS) :
    UdpSentLinkV6Guard l tick :=
  ⟨hnd, hempty, hclk, (tick_lt_sub_one_of_le_max_instant_ms hmax).1⟩

/-- Settled Link quietness (`LinkSettledQuietAt`) on any public poll clock
immediately implies `UdpSentLinkV6Guard`. -/
theorem udpSentLinkV6Guard_of_linkSettledQuietAt {l : StackDriven.LinkState} {tick : U64}
    (hq : LinkSettledQuietAt l tick) (hmax : tick ≤ facade.MAX_INSTANT_MS) :
    UdpSentLinkV6Guard l tick := by
  have hclk : l.now.val ≤ tick.val := by
    rw [hq.clock, Machines.callNow_val]
    exact Nat.min_le_left _ _
  exact udpSentLinkV6Guard_of_max_instant_ms hq.ndFuture hq.empty hclk hmax

/-- Single-sourced concrete `UdpSentQuietHooks` built directly from the verified
IP (`ip_wrap_keeps_prepare_none`) and Link (`link_send_to_keeps_prepare_none`,
`link_send_to_only_neighbour_hint`,
`link_wrap_resolved_keeps_prepare_none_of_ndFuture_empty`) leaves. -/
theorem udpSentQuietHooks (R MB : Usize) : UdpSentQuietHooks R MB UdpSentLinkV6Guard where
  ipWrapFixed := fun hPrep hWrap => ip_wrap_keeps_prepare_none hPrep hWrap
  linkSendToFixed := fun hPrep hSend => link_send_to_keeps_prepare_none hPrep hSend
  linkSendToGuard := fun hGuard hSend => by
    have hEq := link_send_to_only_neighbour_hint hSend
    rw [hEq]
    exact hGuard
  linkWrapV6Fixed := fun _ hGuard hPrep hWrap =>
    link_wrap_resolved_keeps_prepare_none_of_ndFuture_empty hWrap
      hGuard.1 hGuard.2.1 hGuard.2.2.1 hGuard.2.2.2 hPrep

/-- Bare IP (`isIp = true`) `.Sent` UDP unconditionally preserves both component
fixed-point prepares, `last_now`, and the quiet `chainPrepare` receipt with zero
clock ceiling or Link guard. -/
theorem udp_step_sent_bareIp_keeps_prepare_fixed (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hLinkQuiet : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (none, s.stack.link))
    (hIpQuiet : (ipLayer R MB).prepare s.stack.ip s.stack.last_now = ok (none, s.stack.ip))
    (step : iface.egress.InterfaceOf.udp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    linkTakes.LayerInst.prepare s'.stack.link s'.stack.last_now = ok (none, s'.stack.link) ∧
    (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) ∧
    s'.stack.last_now = s.stack.last_now ∧
    ∀ (control : Control),
      chainPrepare R MB (joinedView s' set' control).lower s'.stack.last_now =
        ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨⟨_, ops⟩, -, hNow, -⟩ := udp_step_sent_lower_ops true driver tcp udp step
  obtain ⟨hLink', hIp'⟩ :=
    udp_sent_bareIp_fixed_points_of_hook (fun hP hW => ip_wrap_keeps_prepare_none hP hW)
      ops hLinkQuiet hIpQuiet
  exact ⟨hLink', hIp', hNow, fun control =>
    chainPrepare_none_of_fixed_points s'.stack control.networkPending hLink' hIp'⟩

/-- Scoped to an actual zero-source (`0.0.0.0`), limited-broadcast
(`255.255.255.255`) IPv4 bootstrap plan emitted by a `.Sent` UDP step:
unconditionally preserves both component fixed-point prepares, `link_due`, and
`chainPrepare` on BOTH Bare IP and Ethernet with zero clock ceiling. -/
theorem udp_step_sent_bootstrap_keeps_prepare_fixed {isIp : Bool} {before after : Stack R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (ops : UdpSentLowerOps isIp before after req) (hBoot : IsBootstrapBroadcastRequest req)
    (hNow : after.last_now = before.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare before.link before.last_now = ok (none, before.link))
    (hIpQuiet : (ipLayer R MB).prepare before.ip before.last_now = ok (none, before.ip)) :
    linkTakes.LayerInst.prepare after.link after.last_now = ok (none, after.link) ∧
    (ipLayer R MB).prepare after.ip after.last_now = ok (none, after.ip) ∧
    after.link_due = before.link_due ∧
    ∀ (pending : layer.Pending (fictionet_interface_packets.Frame U32)),
      chainPrepare R MB ⟨after.link, after.ip, pending⟩ after.last_now =
        ok (none, ⟨after.link, after.ip, .Nothing⟩) := by
  obtain ⟨_, d, -, hDst, -, -⟩ := hBoot
  obtain ⟨hDue, -, -⟩ := udp_sent_v4_never_ethV6 ops hDst
  obtain ⟨hLink', hIp'⟩ := udp_sent_v4_fixed_points_of_hooks
    (fun hP hW => ip_wrap_keeps_prepare_none hP hW)
    (fun hP hS => link_send_to_keeps_prepare_none hP hS)
    ops hDst hNow hLinkQuiet hIpQuiet
  exact ⟨hLink', hIp', hDue, fun pending =>
    chainPrepare_none_of_fixed_points after pending hLink' hIp'⟩

/-- Uncached-broadcast specialization of `udp_step_sent_bootstrap_keeps_prepare_fixed`:
on Bare IP or Ethernet with `cached_link = none`, also proves `after.link = before.link`
identically. -/
theorem udp_step_sent_bootstrap_uncached_keeps_prepare_fixed {isIp : Bool}
    {before after : Stack R MB} {req : fictionet_interface_datagrams.IpSend U32 Unit}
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
    (ipLayer R MB).prepare after.ip after.last_now = ok (none, after.ip) :=
  udp_sent_bootstrap_uncached_fixed_points_of_hook
    (fun hP hW => ip_wrap_keeps_prepare_none hP hW)
    ops hBoot hNow hEthUncached hLinkQuiet hIpQuiet

/-- Any Ethernet IPv4-destination `.Sent` UDP step unconditionally preserves
both component fixed-point prepares, `link_due`, and `chainPrepare` with zero
clock ceiling or IPv6 Link guard. -/
theorem udp_step_sent_eth_v4_keeps_prepare_fixed {before after : Stack R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {d : Std.Array U8 4#usize}
    (ops : UdpSentLowerOps false before after req) (hDst : req.destination = .V4 d)
    (hNow : after.last_now = before.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare before.link before.last_now = ok (none, before.link))
    (hIpQuiet : (ipLayer R MB).prepare before.ip before.last_now = ok (none, before.ip)) :
    linkTakes.LayerInst.prepare after.link after.last_now = ok (none, after.link) ∧
    (ipLayer R MB).prepare after.ip after.last_now = ok (none, after.ip) ∧
    after.link_due = before.link_due ∧
    ∀ (pending : layer.Pending (fictionet_interface_packets.Frame U32)),
      chainPrepare R MB ⟨after.link, after.ip, pending⟩ after.last_now =
        ok (none, ⟨after.link, after.ip, .Nothing⟩) := by
  obtain ⟨hDue, -, -⟩ := udp_sent_v4_never_ethV6 ops hDst
  obtain ⟨hLink', hIp'⟩ := udp_sent_v4_fixed_points_of_hooks
    (fun hP hW => ip_wrap_keeps_prepare_none hP hW)
    (fun hP hS => link_send_to_keeps_prepare_none hP hS)
    ops hDst hNow hLinkQuiet hIpQuiet
  exact ⟨hLink', hIp', hDue, fun pending =>
    chainPrepare_none_of_fixed_points after pending hLink' hIp'⟩

/-- Full both-media (`isIp = true` and `isIp = false`, IPv4 and IPv6) component
fixed-point transfer across any native `.Sent` `InterfaceOf.udp_step`, requiring
`UdpSentLinkV6Guard` only on Ethernet (`isIp = false`). -/
theorem udp_step_sent_keeps_prepare_fixed (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hGuard : isIp = false → UdpSentLinkV6Guard s.stack.link s.stack.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (none, s.stack.link))
    (hIpQuiet : (ipLayer R MB).prepare s.stack.ip s.stack.last_now = ok (none, s.stack.ip))
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    linkTakes.LayerInst.prepare s'.stack.link s'.stack.last_now = ok (none, s'.stack.link) ∧
    (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) ∧
    s'.stack.last_now = s.stack.last_now := by
  obtain ⟨⟨_, ops⟩, -, hNow, -⟩ := udp_step_sent_lower_ops isIp driver tcp udp step
  obtain ⟨hLink', hIp'⟩ :=
    udp_sent_fixed_points_of_hooks (udpSentQuietHooks R MB) ops hGuard hLinkQuiet hIpQuiet
  exact ⟨hLink', hIp', hNow⟩

/-- Public-clock specialization of `udp_step_sent_keeps_prepare_fixed`: discharges
`last_now.val < U64.max - 1` from `last_now ≤ facade.MAX_INSTANT_MS` and
preserves the public clock bound on `s'.stack.last_now`. -/
theorem udp_step_sent_keeps_prepare_fixed_of_max_instant_ms (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hEth : isIp = false →
      s.stack.link.now < s.stack.link.due ∧
      s.stack.link.owed_len = 0#usize ∧
      s.stack.link.now.val ≤ s.stack.last_now.val)
    (hMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hLinkQuiet : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (none, s.stack.link))
    (hIpQuiet : (ipLayer R MB).prepare s.stack.ip s.stack.last_now = ok (none, s.stack.ip))
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    linkTakes.LayerInst.prepare s'.stack.link s'.stack.last_now = ok (none, s'.stack.link) ∧
    (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) ∧
    s'.stack.last_now = s.stack.last_now ∧
    s'.stack.last_now ≤ facade.MAX_INSTANT_MS := by
  obtain ⟨hLink', hIp', hNow⟩ := udp_step_sent_keeps_prepare_fixed isIp driver tcp udp
    (fun hIs =>
      let ⟨hnd, hempty, hclk⟩ := hEth hIs
      udpSentLinkV6Guard_of_max_instant_ms hnd hempty hclk hMax)
    hLinkQuiet hIpQuiet step
  exact ⟨hLink', hIp', hNow, hNow ▸ hMax⟩

/-- Both-media native `.Sent` `InterfaceOf.udp_step` transfer delivering
`LowerStackReady`, transferred component fixed points, preserved `last_now`, and
the exact quiet `chainPrepare` receipt. -/
theorem udp_step_sent_chainPrepare_none (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (control : Control)
    (hReady : LowerStackReady s.stack)
    (hGuard : isIp = false → UdpSentLinkV6Guard s.stack.link s.stack.last_now)
    (hLinkQuiet : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (none, s.stack.link))
    (hIpQuiet : (ipLayer R MB).prepare s.stack.ip s.stack.last_now = ok (none, s.stack.ip))
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    LowerStackReady s'.stack ∧
    linkTakes.LayerInst.prepare s'.stack.link s'.stack.last_now = ok (none, s'.stack.link) ∧
    (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) ∧
    s'.stack.last_now = s.stack.last_now ∧
    chainPrepare R MB (joinedView s' set' control).lower s'.stack.last_now =
      ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨hReady', hLink', hIp', hChain⟩ :=
    udp_step_sent_chainPrepare_none_of_hooks isIp driver tcp udp control (udpSentQuietHooks R MB)
      hReady hGuard hLinkQuiet hIpQuiet step
  obtain ⟨-, -, hNow, -⟩ := udp_step_sent_lower_ops isIp driver tcp udp step
  exact ⟨hReady', hLink', hIp', hNow, hChain⟩

/-- Public-clock specialization of `udp_step_sent_chainPrepare_none` under
`s.stack.last_now ≤ facade.MAX_INSTANT_MS`. -/
theorem udp_step_sent_chainPrepare_none_of_max_instant_ms (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (control : Control)
    (hReady : LowerStackReady s.stack)
    (hEth : isIp = false → s.stack.link.now < s.stack.link.due ∧ s.stack.link.owed_len = 0#usize)
    (hMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hLinkQuiet : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (none, s.stack.link))
    (hIpQuiet : (ipLayer R MB).prepare s.stack.ip s.stack.last_now = ok (none, s.stack.ip))
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    LowerStackReady s'.stack ∧
    linkTakes.LayerInst.prepare s'.stack.link s'.stack.last_now = ok (none, s'.stack.link) ∧
    (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) ∧
    s'.stack.last_now = s.stack.last_now ∧
    s'.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
    chainPrepare R MB (joinedView s' set' control).lower s'.stack.last_now =
      ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨hReady', hLink', hIp', hNow, hChain⟩ :=
    udp_step_sent_chainPrepare_none isIp driver tcp udp control hReady
      (fun hIs =>
        let ⟨hnd, hempty⟩ := hEth hIs
        udpSentLinkV6Guard_of_max_instant_ms hnd hempty hReady.linkClock hMax)
      hLinkQuiet hIpQuiet step
  exact ⟨hReady', hLink', hIp', hNow, hNow ▸ hMax, hChain⟩

end ConcreteHooks

section ExactContinuation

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

/-- First settled `.Sent` UDP continuation directly into
`PollUdpActiveNetworkHistory.udp_step_exact_with_network` on both media with
zero external `ExactLowerQuiet` oracle. -/
theorem udp_sent_first_continuation_exact_network
    {Q A : Type} {base : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop}
    {dev0 : D} {ops : List (FrameOp D)}
    {before : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {ptMid : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {went₂ : iface.Went}
    (netHooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (hGuard : isIp = false →
      UdpSentLinkV6Guard before.ifaceState.stack.link before.ifaceState.stack.last_now)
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
      dev0 went₂ after :=
  udp_sent_first_continuation_of_hooks netHooks keepStackReady extract (udpSentQuietHooks R MB)
    hGuard hLinkQuiet hIpQuiet step₁ reachMid txMid liveMid step₂

/-- Public-clock specialization of `udp_sent_first_continuation_exact_network`
under `before.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS`. -/
theorem udp_sent_first_continuation_exact_network_of_max_instant_ms
    {Q A : Type} {base : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop}
    {dev0 : D} {ops : List (FrameOp D)}
    {before : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {ptMid : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {went₂ : iface.Went}
    (netHooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (hEth : isIp = false →
      before.ifaceState.stack.link.now < before.ifaceState.stack.link.due ∧
      before.ifaceState.stack.link.owed_len = 0#usize ∧
      before.ifaceState.stack.link.now.val ≤ before.ifaceState.stack.last_now.val)
    (hMax : before.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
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
      dev0 went₂ after :=
  udp_sent_first_continuation_exact_network netHooks keepStackReady extract
    (fun hIs =>
      let ⟨hnd, hempty, hclk⟩ := hEth hIs
      udpSentLinkV6Guard_of_max_instant_ms hnd hempty hclk hMax)
    hLinkQuiet hIpQuiet step₁ reachMid txMid liveMid step₂

/-- First settled `.Sent` continuation for a zero-source (`0.0.0.0`),
limited-broadcast (`255.255.255.255`) IPv4 bootstrap UDP step on either medium,
feeding directly into `PollUdpActiveNetworkHistory.udp_step_exact_with_network`
with zero clock ceiling, zero IPv6 Link guard, and zero external
`ExactLowerQuiet` oracle. -/
theorem udp_sent_bootstrap_first_continuation_exact_network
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
      dev0 went₂ after :=
  udp_sent_bootstrap_first_continuation_of_hooks netHooks keepStackReady extract
    (fun hP hW => ip_wrap_keeps_prepare_none hP hW)
    (fun hP hS => link_send_to_keeps_prepare_none hP hS)
    ops₁ hBoot hNow hLinkQuiet hIpQuiet reachMid txMid liveMid step₂

end ExactContinuation

#print axioms udpSentLinkV6Guard_of_max_instant_ms
#print axioms udpSentLinkV6Guard_of_linkSettledQuietAt
#print axioms udpSentQuietHooks
#print axioms udp_step_sent_bareIp_keeps_prepare_fixed
#print axioms udp_step_sent_bootstrap_keeps_prepare_fixed
#print axioms udp_step_sent_bootstrap_uncached_keeps_prepare_fixed
#print axioms udp_step_sent_eth_v4_keeps_prepare_fixed
#print axioms udp_step_sent_keeps_prepare_fixed
#print axioms udp_step_sent_keeps_prepare_fixed_of_max_instant_ms
#print axioms udp_step_sent_chainPrepare_none
#print axioms udp_step_sent_chainPrepare_none_of_max_instant_ms
#print axioms udp_sent_first_continuation_exact_network
#print axioms udp_sent_first_continuation_exact_network_of_max_instant_ms
#print axioms udp_sent_bootstrap_first_continuation_exact_network

end StackGlue.Poll
