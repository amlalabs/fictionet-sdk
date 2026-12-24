import StackProofs.Top.Glue.PollEntryRoutesSpec
import StackProofs.Top.Glue.PollEntryAddressedPulls
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! Native-order `Stack.configure` replay for `PrefixOperations.routesApplied`,
folding all four configuration loops and the exact 9-stage factorization from
`PollEntryRoutesSpec` into `PollReach` under `chainRoutesApi`, together with
generic `PrefixReplay` / `PrefixOperations` / `PrefixLive` lifts mirroring
`PollEntryAcquireReplay`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section RoutesReplay

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-! ## Section 1: Exact native-order per-loop replay under `chainRoutesApi` -/

/-- Replay `Stack.configure_loop0` (`Link.address4 (.Withdraw held)` for each address left out)
into `PollReach` under `chainRoutesApi`, touching only `joined.lower.lower`. -/
theorem configure_loop0_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize} {link : StackDriven.LinkState} {t : _}
    {ip : StackDriven.IpState R MB}
    {netPend : layer.Pending (fictionet_interface_packets.Frame U32)}
    {upper : TransportPair TM UM B G C O U P Rows Addr}
    {outerPend : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : Stack.configure_loop0 addrs4 len4 link at_ = ok t)
    (prior : PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    PollReach tcp udp (chainRoutesApi api) initial
      ⟨⟨unpackLoop0 t, ip, netPend⟩, upper, outerPend⟩ := by
  revert prior run
  refine Stack.configure_loop0.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ link at_ t, f link at_ = ok t →
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      PollReach tcp udp (chainRoutesApi api) initial
        ⟨⟨unpackLoop0 t, ip, netPend⟩, upper, outerPend⟩)
    (Loop.answers_admissible2 fun link _ t =>
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      PollReach tcp udp (chainRoutesApi api) initial
        ⟨⟨unpackLoop0 t, ip, netPend⟩, upper, outerPend⟩)
    ?_ link at_ t
  intro rec ih link at_ t h hReach
  dsimp only at h
  by_cases hpos : at_ < link.addresses_len
  · simp only [hpos, ↓reduceIte] at h
    obtain ⟨held, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨asked, _, h⟩ := Library.bind_ok_inv h
    cases asked with
    | true =>
      obtain ⟨next, _, h⟩ := Library.bind_ok_inv h
      exact ih link next t h hReach
    | false =>
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      have hStep : PollReach tcp udp (chainRoutesApi api) initial
          ⟨⟨link1, ip, netPend⟩, upper, outerPend⟩ :=
        link_routes_call_reaches (lc := .address4 (.Withdraw held)) hReach ha4
      exact ih link1 at_ t h hStep
  · simp only [hpos, ↓reduceIte, ok.injEq] at h
    subst h
    exact hReach

/-- Replay the interleaved `Stack.configure_loop1` IPv4 installation loop
(`Host.add4` followed by `Link.address4 (.Install cidr.address)` on each slot)
in exact native order into `PollReach` under `chainRoutesApi`. -/
theorem configure_loop1_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {ip : StackDriven.IpState R MB}
    {netPend : layer.Pending (fictionet_interface_packets.Frame U32)}
    {upper : TransportPair TM UM B G C O U P Rows Addr}
    {outerPend : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hHost : ip.host = host)
    (prior : PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    PollReach tcp udp (chainRoutesApi api) initial
      ⟨⟨link', { ip with host := host' }, netPend⟩, upper, outerPend⟩ := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ (ip : StackDriven.IpState R MB), ip.host = host →
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      PollReach tcp udp (chainRoutesApi api) initial
        ⟨⟨r.2.1, { ip with host := r.1 }, netPend⟩, upper, outerPend⟩ := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r →
        ∀ (ip : StackDriven.IpState R MB), ip.host = host →
        PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
        PollReach tcp udp (chainRoutesApi api) initial
          ⟨⟨r.2.1, { ip with host := r.1 }, netPend⟩, upper, outerPend⟩)
      (Loop.answers_admissible5 fun (host : StackHost R MB) (link : StackDriven.LinkState) _ _ _
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
        ∀ (ip : StackDriven.IpState R MB), ip.host = host →
        PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
        PollReach tcp udp (chainRoutesApi api) initial
          ⟨⟨r.2.1, { ip with host := r.1 }, netPend⟩, upper, outerPend⟩)
      ?_
    intro rec ih host link bcasts cnt i r h ip hHost hReach
    dsimp only at h
    by_cases hlt : i < len4
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨added, host1⟩, hadd, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, hbr, h⟩ := Library.bind_ok_inv h
      have hh2 : host2 = host1 := by
        cases added with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbr
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
        | true =>
          simp only [↓reduceIte] at hbr
          obtain ⟨⟨h0, _, _⟩, hsub, hbr⟩ := Library.bind_ok_inv hbr
          have hh0 : h0 = host1 := by
            split at hsub
            · obtain ⟨_, _, hsub⟩ := Library.bind_ok_inv hsub
              obtain ⟨⟨_, _⟩, _, hsub⟩ := Library.bind_ok_inv hsub
              exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm.trans hh0
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
      have hIpStep : applyIpRoutesCall ip (.add4 cidr) = ok { ip with host := host1 } := by
        simp only [applyIpRoutesCall, hHost, hadd, Std.bind_ok]
        rfl
      have hReach1 : PollReach tcp udp (chainRoutesApi api) initial
          ⟨⟨link, { ip with host := host1 }, netPend⟩, upper, outerPend⟩ :=
        ip_routes_call_reaches (ic := .add4 cidr) hReach hIpStep
      have hReach2 : PollReach tcp udp (chainRoutesApi api) initial
          ⟨⟨link1, { ip with host := host1 }, netPend⟩, upper, outerPend⟩ := by
        split at ha4
        · cases Library.ok_inj ha4; exact hReach1
        · exact link_routes_call_reaches (lc := .address4 (.Install cidr1.address)) hReach1 ha4
      exact ih host2 link1 bcasts1 cnt1 i1 r h { ip with host := host1 } hh2.symm hReach2
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      have hIpEq : { ip with host := host } = ip := by
        cases ip; simp only [← hHost]
      simpa only [hIpEq] using hReach
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run ip hHost prior

/-- Replay `Stack.configure_loop2` (scanning `link.nd.own` and withdrawing
addresses absent from `addrs6[..len6]` via `discovery.Link.request now (.Withdraw held)`)
into `PollReach` under `chainRoutesApi`, touching only `joined.lower.lower`. -/
theorem configure_loop2_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : StackDriven.LinkState} {t : _}
    {ip : StackDriven.IpState R MB}
    {netPend : layer.Pending (fictionet_interface_packets.Frame U32)}
    {upper : TransportPair TM UM B G C O U P Rows Addr}
    {outerPend : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : Stack.configure_loop2 addrs6 now len6 link at_ = ok t)
    (prior : PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    PollReach tcp udp (chainRoutesApi api) initial
      ⟨⟨unpackConfigureWithdrawals t, ip, netPend⟩, upper, outerPend⟩ := by
  revert prior run
  refine Stack.configure_loop2.fixpoint_induct addrs6 now len6
    (motive := fun f => ∀ link at_ t, f link at_ = ok t →
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      PollReach tcp udp (chainRoutesApi api) initial
        ⟨⟨unpackConfigureWithdrawals t, ip, netPend⟩, upper, outerPend⟩)
    (Loop.answers_admissible2 fun link _ t =>
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      PollReach tcp udp (chainRoutesApi api) initial
        ⟨⟨unpackConfigureWithdrawals t, ip, netPend⟩, upper, outerPend⟩)
    ?_ link at_ t
  intro rec ih link at_ t h hReach
  dsimp only at h
  by_cases hlt : at_ < link.nd.own_len
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨held, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨at1, _, h⟩ := Library.bind_ok_inv h
      exact ih link at1 t h hReach
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
      have hStep : PollReach tcp udp (chainRoutesApi api) initial
          ⟨⟨link1, ip, netPend⟩, upper, outerPend⟩ :=
        link_routes_call_reaches (lc := .request6 now (.Withdraw held.address)) hReach hreq
      exact ih link1 at_ t h hStep
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h
    exact hReach

/-- Replay `Stack.configure_loop3` (installing only addresses absent from the current Link table)
into `PollReach` under `chainRoutesApi`, touching only `joined.lower.lower`. -/
theorem configure_loop3_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState}
    {ip : StackDriven.IpState R MB}
    {netPend : layer.Pending (fictionet_interface_packets.Frame U32)}
    {upper : TransportPair TM UM B G C O U P Rows Addr}
    {outerPend : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : Stack.configure_loop3 addrs6 now len6 link j = ok link')
    (prior : PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link', ip, netPend⟩, upper, outerPend⟩ := by
  revert prior run
  refine Stack.configure_loop3.fixpoint_induct addrs6 now len6
    (motive := fun f => ∀ link j link', f link j = ok link' →
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link', ip, netPend⟩, upper, outerPend⟩)
    (Loop.answers_admissible2 fun link _ link' =>
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link', ip, netPend⟩, upper, outerPend⟩)
    ?_ link j link'
  intro rec ih link j link' h hReach
  dsimp only at h
  by_cases hlt : j < len6
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨slot, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨link1, requested, h⟩ := Library.bind_ok_inv h
    obtain ⟨j1, _, h⟩ := Library.bind_ok_inv h
    by_cases missing : slot = link.nd.own_len
    · simp only [missing, ↓reduceIte] at requested
      exact ih link1 j1 link' h
        (link_routes_call_reaches
          (lc := .request6 now (.Install cidr.address false none none)) hReach requested)
    · simp only [missing, ↓reduceIte] at requested
      cases Result.ok_injective requested
      exact ih link j1 link' h hReach
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h
    exact hReach

/-! ## Section 2: Exact `PrefixOperations.routesApplied` discharge -/

/-- Exact discharge of `PrefixOperations.routesApplied` under `chainRoutesApi`:
from `PollReach` to `joined`, `Related s ss control joined`, and
`Stack.configure s.stack ... = ok (true, s')`, replays the Link and IP calls in
exact native order to `joinedView { s with changed := false, stack := s' } ss control`
and proves `s'.link.medium = s.stack.link.medium`. -/
theorem routes_applied_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks} {control : Control}
    (prior : PollReach tcp udp (chainRoutesApi api) initial joined)
    (related : Related s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s')) :
    PollReach tcp udp (chainRoutesApi api) initial
      (joinedView { s with changed := false, stack := s' } ss control) ∧
      s'.link.medium = s.stack.link.medium := by
  obtain ⟨⟨steps⟩, hLinkStable, -, hTurnEq, -⟩ := stack_configure_factor hcfg
  obtain ⟨hLinkEq, hIpEq, -, -⟩ := steps.returned_layers
  obtain ⟨clear, clearRun, clearEq⟩ := steps.withdraw4
  obtain ⟨withdraw, withdrawRun, withdrawEq⟩ := steps.withdraw6
  have hJoinedEq : joined = joinedView s ss control := related
  subst hJoinedEq
  have rRedirect := ip_routes_call_reaches (ic := .takeRedirect4 s.stack.last_now)
    prior (by
      simp only [applyIpRoutesCall, joinedView, steps.takeRedirect, Std.bind_ok]
      rfl)
  have rClearLink := configure_loop0_reaches clearRun rRedirect
  have cleared : steps.linkKept4 = unpackLoop0 clear := clearEq
  rw [← cleared] at rClearLink
  have rClearIp := ip_routes_call_reaches (ic := .clearAddrs4) rClearLink rfl
  have rAddresses := configure_loop1_reaches steps.address4 rfl rClearIp
  have rBroadcasts := steps.from_broadcasts
    (P := fun link => PollReach tcp udp (chainRoutesApi api) initial ⟨⟨link, _, _⟩, _, _⟩) rAddresses fun _ set =>
    link_routes_call_reaches (lc := .setIpv4Broadcasts steps.broadcastSlice) rAddresses set
  have rWithdraw := configure_loop2_reaches withdrawRun rBroadcasts
  rw [← withdrawEq] at rWithdraw
  have rInstall := configure_loop3_reaches steps.install6 rWithdraw
  have rRoutes := ip_routes_call_reaches (ip' := { s.stack.ip with host := steps.routed })
    (ic := .installRoutes s.cx.addressing.routing)
    rInstall (by simp only [applyIpRoutesCall, steps.routes, Std.bind_ok])
  have rConfigured := ip_routes_call_reaches (ic := .configured) rRoutes steps.configureIp
  have rGateway := ip_routes_call_reaches (ip' := { steps.configured with host := steps.configuredWritten })
    (ic := .setRouter4 s.cx.addressing.routing.gateway4) rConfigured rfl
  have rKeep := ip_routes_call_reaches (ip' := { steps.configured with host := steps.gw.kept })
    (ic := .keepRedirect4 s.stack.last_now steps.redirect)
    rGateway (by simp only [applyIpRoutesCall, steps.keepConfigured, Std.bind_ok])
  have rRecheck := ip_routes_call_reaches (ip' := steps.gatewaySet)
    (ic := .recheckOwedV4 s.stack.last_now)
    rKeep (by
      simp only [applyIpRoutesCall, steps.recheckKept, Std.bind_ok]
      exact congrArg ok steps.gatewaySetEq.symm)
  have rConfigure6 := ip_routes_call_reaches
    (ic := .configure6 s.stack.last_now steps.valid6 s.cx.addressing.routing.gateway6)
    rRecheck steps.configure6
  refine ⟨?_, hLinkStable.1⟩
  unfold joinedView
  rw [hLinkEq, hIpEq, hTurnEq]
  exact rConfigure6

/-- When `Stack.configure` rejects invalid addresses (`applied = false`), the
stack is unchanged and `PollReach` holds under ANY `api` (no `chainRoutesApi`
extension needed). -/
theorem routes_due_applied_false_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (related : Related s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (false, s')) :
    s' = s.stack ∧
      PollReach tcp udp api initial
        (joinedView { s with changed := false, stack := s' } ss control) := by
  obtain ⟨-, hNoop, -, -⟩ := routes_due_related s ss hcfg related
  have hSame : s' = s.stack := hNoop rfl
  have hJoinedEq : joined = joinedView s ss control := related
  subst hSame
  subst hJoinedEq
  exact ⟨rfl, prior⟩

/-- `Stack.configure ... = ok (true, s')` preserves both `PollReach`,
`s'.link.medium = s.stack.link.medium`, and `PrefixLive` under `chainRoutesApi`. -/
theorem routes_applied_preserves_prefixLive
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks} {control : Control}
    (prior : PollReach tcp udp (chainRoutesApi api) initial joined)
    (live : PrefixLive tcp udp (PollReach tcp udp (chainRoutesApi api) initial)
      s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s')) :
    let j' := joinedView { s with changed := false, stack := s' } ss control
    PollReach tcp udp (chainRoutesApi api) initial j' ∧
      s'.link.medium = s.stack.link.medium ∧
      PrefixLive tcp udp (PollReach tcp udp (chainRoutesApi api) initial)
        { s with changed := false, stack := s' } ss control j' := by
  obtain ⟨hReach', hMed⟩ := routes_applied_reaches prior live.related hcfg
  obtain ⟨-, -, hApplied, -⟩ := routes_due_related s ss hcfg live.related
  have hClock : s'.last_now = s.stack.last_now := (hApplied rfl).2.1
  refine ⟨hReach', hMed, ⟨rfl, hReach', ?_, live.udpCount, live.udpNoNamed⟩⟩
  intro tick later
  exact live.cache tick (by rwa [hClock] at later)

/-! ## Section 3: Generic `PrefixReplay`, `PrefixOperations`, and `PrefixConfigBridge` lifts -/

/-- Lift any universally-quantified `FailedV6ReportHook` into `chainRoutesApi`. -/
theorem failedV6ReportHook_withRoutesCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    (base : ∀ {init : Layers}, FailedV6ReportHook (R := R) (MB := MB) tcp udp api init) :
    FailedV6ReportHook (R := R) (MB := MB) tcp udp (chainRoutesApi api) initial := by
  intro l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop rec tFail uFail why
    prior pull delivered read h1 h2 h3 callback resume
  have step := base l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop rec tFail uFail why
    Reach.start pull delivered read h1 h2 h3 callback resume
  exact prior.append step.withRoutesCalls

/-- Lift any `IdleLinkPullReplay` into `chainRoutesApi`. -/
theorem idleLinkPullReplay_withRoutesCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A}
    (base : IdleLinkPullReplay (R := R) (MB := MB) tcp udp api) :
    IdleLinkPullReplay (R := R) (MB := MB) tcp udp (chainRoutesApi api) := by
  intro initial joined tick next prior pull
  exact prior.append (base Reach.start pull).withRoutesCalls

/-- Lift any `TransportReportReplay` into `chainRoutesApi`. -/
theorem transportReportReplay_withRoutesCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A}
    (base : TransportReportReplay (R := R) (MB := MB) tcp udp api) :
    TransportReportReplay (R := R) (MB := MB) tcp udp (chainRoutesApi api) := by
  intro initial s before after control prior pull
  exact prior.append (base Reach.start pull).withRoutesCalls

/-- Lift any universally-quantified `PrefixReplay` into `chainRoutesApi`. -/
theorem prefixReplay_withRoutesCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    (base : ∀ {init : Layers}, PrefixReplay (R := R) (MB := MB) tcp udp api init) :
    PrefixReplay (R := R) (MB := MB) tcp udp (chainRoutesApi api) initial where
  reportFailedV6 :=
    failedV6ReportHook_withRoutesCalls (fun {init} => (base (init := init)).reportFailedV6)
  idleLink := idleLinkPullReplay_withRoutesCalls (base (init := initial)).idleLink
  transportReports := transportReportReplay_withRoutesCalls (base (init := initial)).transportReports

/-- Specialize `prefixReplay_withRoutesCalls` to `openPollRoutesApi` using
the existing `prefixReplay_with_addressed_pulls` (`PollEntryAddressedPulls`). -/
theorem prefixReplay_with_open_poll_routes
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32} :
    PrefixReplay (R := R) (MB := MB) tcp udp (openPollRoutesApi tcp udp deviceMtu) initial :=
  prefixReplay_withRoutesCalls (fun {init} =>
    prefixReplay_with_addressed_pulls (initial := init) (deviceMtu := deviceMtu))

/-- Construct `PrefixOperations` for `chainRoutesApi api` with `routesApplied`
completely discharged (requiring only `syncSocketsSlow` and `setAcquiring4`).
Composes directly with Lane 4 (`chainAcquireApi`) and Lane 5 (`chainSocketSyncApi`),
since `chainRoutesApi` wraps any `Api Layers Q A`. -/
theorem prefixOperations_with_routes
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop}
    (syncSocketsSlow : ∀ (s : iface.InterfaceOf R MB) (ss ss' : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (chainRoutesApi api) initial joined →
      Related s ss control joined → Live s ss control joined →
      iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
      let j' := joinedView s ss' control
      PollReach tcp udp (chainRoutesApi api) initial j')
    (setAcquiring4 : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (acquiring : Bool) (control : Control) (joined : Layers),
      PollReach tcp udp (chainRoutesApi api) initial joined →
      Related s ss control joined → Live s ss control joined →
      Stack.set_acquiring4 s.stack acquiring = ok s' →
      let j' := joinedView { s with stack := s' } ss control
      PollReach tcp udp (chainRoutesApi api) initial j') :
    PrefixOperations tcp udp (chainRoutesApi api) initial Live where
  routesApplied := fun _ _ _ _ _ prior related _ hcfg =>
    routes_applied_reaches prior related hcfg
  syncSocketsSlow := syncSocketsSlow
  setAcquiring4 := setAcquiring4

/-- Build the full `PrefixConfigBridge` for `openPollRoutesApi` via
`PrefixLive.of_operations` (the routes-enabled counterpart of
`PrefixLive.of_open_poll_operations`), with `routesApplied` and all three
`PrefixReplay` hooks completely discharged. -/
theorem prefixLive_of_open_poll_routes_operations
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32}
    (tcpRows : Machines.Storage.RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : Machines.Storage.RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : Machines.Storage.SliceLawful
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (syncSocketsSlow : ∀ (s : iface.InterfaceOf R MB) (ss ss' : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (openPollRoutesApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollRoutesApi tcp udp deviceMtu) initial)
        s ss control joined →
      iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
      let j' := joinedView s ss' control
      PollReach tcp udp (openPollRoutesApi tcp udp deviceMtu) initial j')
    (setAcquiring4 : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (acquiring : Bool) (control : Control) (joined : Layers),
      PollReach tcp udp (openPollRoutesApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollRoutesApi tcp udp deviceMtu) initial)
        s ss control joined →
      Stack.set_acquiring4 s.stack acquiring = ok s' →
      let j' := joinedView { s with stack := s' } ss control
      PollReach tcp udp (openPollRoutesApi tcp udp deviceMtu) initial j') :
    PrefixConfigBridge tcp udp (openPollRoutesApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollRoutesApi tcp udp deviceMtu) initial)) :=
  PrefixLive.of_operations tcpRows udpRows entries
    (prefixReplay_with_open_poll_routes)
    (prefixOperations_with_routes syncSocketsSlow setAcquiring4)

end RoutesReplay

#print axioms configure_loop0_reaches
#print axioms configure_loop1_reaches
#print axioms configure_loop2_reaches
#print axioms configure_loop3_reaches
#print axioms routes_applied_reaches
#print axioms routes_due_applied_false_reaches
#print axioms routes_applied_preserves_prefixLive
#print axioms failedV6ReportHook_withRoutesCalls
#print axioms idleLinkPullReplay_withRoutesCalls
#print axioms transportReportReplay_withRoutesCalls
#print axioms prefixReplay_withRoutesCalls
#print axioms prefixReplay_with_open_poll_routes
#print axioms prefixOperations_with_routes
#print axioms prefixLive_of_open_poll_routes_operations

end StackGlue.Poll
