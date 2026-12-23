import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollPublicRouteLifecycleRoutes
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros

/-! # Deferred addressing staging, commit-point readback, and installed-route preservation

Reuses `SameInstalledRoutes`, `effectiveRouteCount`, `InstalledContextRoutes`,
and the verified post-commit preservation theorems from
`PollPublicRouteLifecyclePollRoutes` together with `set_addressing_routes_due_iff`
and `stack_configure_native_readback`:
1. `iface_set_addressing_exact` and `consecutive_set_addressing_stages_last`:
   one or more consecutive `InterfaceOf.set_addressing` calls leave `dev`,
   `sockets`, `stack`, and installed routes unchanged while staging the last
   requested `Addressing` with `changed = true`.
2. `public_poll_deferred_commit_outcome`: every completed `InterfaceOf.poll`
   starting from `before.changed = true` either commits the staged request at
   `routes_due` (retaining both the commit-point `cfg` with full
   `IpNativePostCommit` — including IPv6 address installation fields — and the
   end-of-poll installed route state, `InstalledContextRoutes after`,
   `after.cx = before.cx`, and `after.changed = false`), or refuses it (keeping
   both the unchanged installed route table and the retained requested context
   visible with `after.changed = false`).
3. `iface_configure_accepted_readback`: direct `IpNativePostCommit` and capped
   route readback for immediate accepted `InterfaceOf.configure` calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem advance_time_fields {before timed : iface.InterfaceOf R MB}
    {timestamp eff : time.Instant}
    (hAdv : iface.InterfaceOf.advance_time before timestamp = ok (eff, timed)) :
    timed.cx = before.cx ∧ timed.changed = before.changed ∧ timed.stack.ip = before.stack.ip := by
  unfold iface.InterfaceOf.advance_time at hAdv
  simp only [StackTime.total_micros_eq, StackEffect.last_now_eq, StackTime.from_micros_eq] at hAdv
  simp only [Std.bind_ok] at hAdv
  split at hAdv
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hAdv
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, hAdv⟩ := Library.bind_ok_inv hAdv
    obtain ⟨st1, hst1, hAdv⟩ := Library.bind_ok_inv hAdv
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hAdv
    refine ⟨rfl, rfl, ?_⟩
    split at hst1
    · obtain ⟨⟨_, st2⟩, hclk, hst1⟩ := Library.bind_ok_inv hst1
      cases Library.ok_inj hst1
      rw [StackEffect.advance_clock_eq] at hclk
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj hclk
      rfl
    · cases Library.ok_inj hst1; rfl

private theorem poll_before_egress_route_commit_and_keep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start : State} {timestamp : time.Instant} {input : Input}
    (hPre : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ (effective : time.Instant) (timed cfg : iface.InterfaceOf R MB),
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (effective, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      timed.cx = start.ifaceState.cx ∧
      timed.changed = start.ifaceState.changed ∧
      timed.stack.ip = start.ifaceState.stack.ip ∧
      cfg.changed = false ∧
      SameInstalledRoutes cfg.stack.ip.host input.state.ifaceState.stack.ip.host ∧
      input.state.ifaceState.cx = start.ifaceState.cx ∧
      input.state.ifaceState.changed = false := by
  have hRxPull : ∀ {isIp : Bool} {st0 : State} {now0 : time.Instant},
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st0.ifaceState st0.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp state now0 st0.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok (PollEgressInput.mk ⟨state, dev, sockets⟩ now0 isIp received udpEmpty)) = ok input →
      SameInstalledRoutes st0.ifaceState.stack.ip.host input.state.ifaceState.stack.ip.host ∧
        input.state.ifaceState.cx = st0.ifaceState.cx ∧
        input.state.ifaceState.changed = st0.ifaceState.changed := by
    intro isIp st0 now0 hrun
    obtain ⟨⟨_, s0, _⟩, hpull0, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨⟨_, s1, _, _⟩, hrx, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨⟨_, s2, _⟩, hpull, hrun⟩ := Library.bind_ok_inv hrun
    cases Library.ok_inj hrun
    obtain ⟨hR0, hCx0, hC0⟩ := pull_phase_keeps_installed_routes tcp udp hpull0
    obtain ⟨hR1, hCx1, hC1⟩ := receive_frames_keeps_installed_routes isIp false driver tcp udp hrx
    obtain ⟨hR2, hCx2, hC2⟩ := pull_phase_keeps_installed_routes tcp udp hpull
    exact ⟨(hR0.trans hR1).trans hR2, hCx2.trans (hCx1.trans hCx0), hC2.trans (hC1.trans hC0)⟩
  unfold pollBeforeEgress at hPre
  obtain ⟨isIp, -, hPre⟩ := Library.bind_ok_inv hPre
  obtain ⟨⟨eff, timed, _⟩, hClk, hPre⟩ := Library.bind_ok_inv hPre
  have hAdv := (advance_clocks_inv hClk).1
  simp only [Std.uncurry_apply_pair] at hPre
  obtain ⟨hCtx, hChgT, hIpT⟩ := advance_time_fields hAdv
  obtain ⟨cfg, hRoutes, hPre⟩ := Library.bind_ok_inv hPre
  have hCfgFields : cfg.cx = start.ifaceState.cx ∧ cfg.changed = false := by
    cases hct : timed.changed with
    | false =>
      simp only [hct, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRoutes
      rw [← hRoutes]; exact ⟨hCtx, hct⟩
    | true =>
      simp only [hct, ↓reduceIte] at hRoutes
      unfold iface.InterfaceOf.routes_due at hRoutes
      pop2 hRoutes; cases Library.ok_inj hRoutes; exact ⟨hCtx, rfl⟩
  refine ⟨eff, timed, cfg, hAdv, hRoutes, hCtx, hChgT, hIpT, hCfgFields.2, ?_⟩
  pop hPre
  split at hPre
  · obtain ⟨boot, -, hPre⟩ := Library.bind_ok_inv hPre
    cases boot with
    | false =>
      pop hPre
      obtain ⟨hR, hCx, hC⟩ := hRxPull hPre
      exact ⟨hR, hCx.trans hCfgFields.1, hC.trans hCfgFields.2⟩
    | true =>
      pop2 hPre
      obtain ⟨⟨_, s3, _⟩, hpull1, hPre⟩ := Library.bind_ok_inv hPre
      simp only [Std.uncurry_apply_pair] at hPre
      obtain ⟨hR1, hCx1, hC1⟩ := pull_phase_keeps_installed_routes tcp udp hpull1
      pop2 hPre
      obtain ⟨stAcq, hset1, hPre⟩ := Library.bind_ok_inv hPre
      have hR2 := set_acquiring4_keeps_installed_routes hset1
      obtain ⟨⟨_, s4, _, _⟩, hrx, hPre⟩ := Library.bind_ok_inv hPre
      simp only [Std.uncurry_apply_pair] at hPre
      obtain ⟨hR3, hCx3, hC3⟩ := receive_frames_keeps_installed_routes false true driver tcp udp hrx
      obtain ⟨stReset, hset2, hPre⟩ := Library.bind_ok_inv hPre
      have hR4 := set_acquiring4_keeps_installed_routes hset2
      obtain ⟨⟨_, s5, _⟩, hpull2, hPre⟩ := Library.bind_ok_inv hPre
      simp only [Std.uncurry_apply_pair] at hPre
      obtain ⟨hR5, hCx5, hC5⟩ := pull_phase_keeps_installed_routes tcp udp hpull2
      pop hPre; cases Library.ok_inj hPre
      exact ⟨(((hR1.trans hR2).trans hR3).trans hR4).trans hR5,
        hCx5.trans (hCx3.trans (hCx1.trans hCfgFields.1)),
        hC5.trans (hC3.trans (hC1.trans hCfgFields.2))⟩
  · obtain ⟨hR, hCx, hC⟩ := hRxPull hPre
    exact ⟨hR, hCx.trans hCfgFields.1, hC.trans hCfgFields.2⟩

private theorem public_poll_route_commit_and_keep {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    after.ifaceState.cx = before.ifaceState.cx ∧
    after.ifaceState.changed = false ∧
    ∃ (effective : time.Instant) (timed cfg : iface.InterfaceOf R MB),
      iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (effective, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      timed.cx = before.ifaceState.cx ∧
      timed.changed = before.ifaceState.changed ∧
      timed.stack.ip = before.ifaceState.stack.ip ∧
      cfg.changed = false ∧
      SameInstalledRoutes cfg.stack.ip.host after.ifaceState.stack.ip.host := by
  obtain ⟨input, mid, _, _, entered, loop, _, _, ifaceEq, _⟩ :=
    (public_poll_run_iff driver tcp udp before after timestamp answer).mp run
  obtain ⟨eff, timed, cfg, hAdv, hRoutes, hCtxT, hChgT, hIpT, hCfgChg, hPreR, hPreCx, hPreC⟩ :=
    poll_before_egress_route_commit_and_keep driver tcp udp entered
  obtain ⟨hLoopR, hLoopCx, hLoopC⟩ := egress_loop_keeps_installed_routes loop
  rw [← ifaceEq]
  exact ⟨hLoopCx.trans hPreCx, hLoopC.trans hPreC,
    eff, timed, cfg, hAdv, hRoutes, hCtxT, hChgT, hIpT, hCfgChg, hPreR.trans hLoopR⟩

/-- Exact effect of a native `InterfaceOf.set_addressing` call: it records the
requested `Addressing`, marks `changed = true`, and leaves `stack`, `now`,
`cx.device_ip_mtu`, and installed routes untouched. -/
theorem iface_set_addressing_exact {before after : iface.InterfaceOf R MB}
    {addressing : iface.Addressing}
    (h : iface.InterfaceOf.set_addressing before addressing = ok after) :
    after = { before with cx := { before.cx with addressing }, changed := true } ∧
    after.cx.addressing = addressing ∧
    after.cx.device_ip_mtu = before.cx.device_ip_mtu ∧
    after.changed = true ∧
    after.stack = before.stack ∧
    after.now = before.now ∧
    SameInstalledRoutes before.stack.ip.host after.stack.ip.host := by
  unfold iface.InterfaceOf.set_addressing at h
  cases Library.ok_inj h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, SameInstalledRoutes.refl _⟩

/-- Nonempty sequence of consecutive native `InterfaceOf.set_addressing` calls
leaving `dev` and `sockets` untouched. -/
inductive ConsecutiveSetAddressing : State → List iface.Addressing → State → Prop where
  | single {before after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok after.ifaceState)
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      ConsecutiveSetAddressing before [addressing] after
  | cons {before mid after : State} (addressing : iface.Addressing) (rest : List iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok mid.ifaceState)
      (devEq : mid.dev = before.dev) (sockEq : mid.sockets = before.sockets)
      (tail : ConsecutiveSetAddressing mid rest after) :
      ConsecutiveSetAddressing before (addressing :: rest) after

/-- Several consecutive `InterfaceOf.set_addressing` calls leave `dev`,
`sockets`, `stack`, `now`, `cx.device_ip_mtu`, and installed routes unchanged
while staging the last requested `Addressing` with `changed = true`. -/
theorem consecutive_set_addressing_stages_last {before after : State}
    {requests : List iface.Addressing}
    (seq : ConsecutiveSetAddressing before requests after) :
    ∃ (lastReq : iface.Addressing),
      requests.getLast? = some lastReq ∧
      after.ifaceState = { before.ifaceState with
        cx := { before.ifaceState.cx with addressing := lastReq }, changed := true } ∧
      after.ifaceState.cx.addressing = lastReq ∧
      after.ifaceState.cx.device_ip_mtu = before.ifaceState.cx.device_ip_mtu ∧
      after.ifaceState.changed = true ∧
      after.ifaceState.stack = before.ifaceState.stack ∧
      after.dev = before.dev ∧
      after.sockets = before.sockets ∧
      SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host := by
  induction seq with
  | single addr ran devEq sockEq =>
    obtain ⟨hEq, hAddr, hMtu, hChg, hSt, _, hRoutes⟩ := iface_set_addressing_exact ran
    exact ⟨addr, rfl, hEq, hAddr, hMtu, hChg, hSt, devEq, sockEq, hRoutes⟩
  | @cons b m a addr rest ran devEq sockEq tail ih =>
    obtain ⟨hEq1, _, _, _, _, _, _⟩ := iface_set_addressing_exact ran
    obtain ⟨lastReq, hLast, hEq2, hAddr, _, hChg, _, hDev2, hSock2, _⟩ := ih
    have hNonEmpty : rest ≠ [] := by
      cases tail <;> simp
    have hLastCons : (addr :: rest).getLast? = some lastReq := by
      rw [List.getLast?_cons_of_ne_nil hNonEmpty]
      exact hLast
    have hFinalIface : a.ifaceState = { b.ifaceState with
        cx := { b.ifaceState.cx with addressing := lastReq }, changed := true } := by
      rw [hEq2, hEq1]
    refine ⟨lastReq, hLastCons, hFinalIface, hAddr, ?_, hChg, ?_,
      hDev2.trans devEq, hSock2.trans sockEq, ?_⟩
    · rw [hFinalIface]
    · rw [hFinalIface]
    · rw [hFinalIface]; exact SameInstalledRoutes.refl _

/-- Commit-point and end-of-poll data for an accepted deferred `routes_due`
update inside `InterfaceOf.poll`. Retains the commit-point state `cfg` with full
`IpNativePostCommit` (including IPv6 address installation fields) and ties
`after`'s installed route table directly to the accepted request. -/
structure DeferredPollCommitAccepted
    (before timed cfg after : iface.InterfaceOf R MB) : Prop where
  wasChanged : before.changed = true
  timedCx : timed.cx = before.cx
  timedIp : timed.stack.ip = before.stack.ip
  routesDue : iface.InterfaceOf.routes_due timed = ok cfg
  stackCfg : Stack.configure timed.stack before.cx.addressing.v4 before.cx.addressing.n4
    before.cx.addressing.v6 before.cx.addressing.n6 before.cx.addressing.routing = ok (true, cfg.stack)
  cfgEq : cfg = { timed with changed := false, stack := cfg.stack }
  postCommit : IpNativePostCommit timed.stack before.cx.addressing.v6 before.cx.addressing.n6
    before.cx.addressing.routing cfg.stack
  routesKept : SameInstalledRoutes cfg.stack.ip.host after.stack.ip.host
  installedRoutes : InstalledContextRoutes after
  routes4LenEq : after.stack.ip.host.routes4_len.val =
    effectiveRouteCount before.cx.addressing.routing.routes4_len
      before.stack.ip.host.route_limits.1
  routes6LenEq : after.stack.ip.host.routes6_len.val =
    effectiveRouteCount before.cx.addressing.routing.routes6_len
      before.stack.ip.host.route_limits.2
  liveRoutes4Eq : liveRoutes4 after.stack.ip =
    before.cx.addressing.routing.routes4.val.take after.stack.ip.host.routes4_len.val
  liveRoutes6Eq : liveRoutes6 after.stack.ip =
    before.cx.addressing.routing.routes6.val.take after.stack.ip.host.routes6_len.val
  routeLimitsEq : after.stack.ip.host.route_limits = before.stack.ip.host.route_limits
  afterCx : after.cx = before.cx
  afterChanged : after.changed = false

/-- Commit-point and end-of-poll data for a refused deferred `routes_due` update
inside `InterfaceOf.poll`. Keeps both the unchanged installed route table and
the retained requested context visible with `after.changed = false`. -/
structure DeferredPollCommitRefused
    (before timed cfg after : iface.InterfaceOf R MB) : Prop where
  wasChanged : before.changed = true
  timedCx : timed.cx = before.cx
  timedIp : timed.stack.ip = before.stack.ip
  routesDue : iface.InterfaceOf.routes_due timed = ok cfg
  stackCfg : Stack.configure timed.stack before.cx.addressing.v4 before.cx.addressing.n4
    before.cx.addressing.v6 before.cx.addressing.n6 before.cx.addressing.routing = ok (false, cfg.stack)
  cfgStackEq : cfg.stack = timed.stack
  cfgEq : cfg = { timed with changed := false, stack := cfg.stack }
  routesUnchanged : SameInstalledRoutes before.stack.ip.host after.stack.ip.host
  afterCx : after.cx = before.cx
  afterChanged : after.changed = false

/-- Complete commit-point and end-of-poll classification for a completed
`InterfaceOf.poll` with `before.changed = true`, using
`set_addressing_routes_due_iff`, `stack_configure_native_readback`, and
`PollPublicRouteLifecyclePollRoutes`. -/
theorem public_poll_deferred_commit_outcome {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    {frames : List StackBoundary.Frame}
    (hChanged : before.ifaceState.changed = true)
    (bounds : IpNativeLiveBounds before.ifaceState.stack.ip)
    (owed : Owes (ipMem R MB) before.ifaceState.stack.ip.host.icmp frames)
    (run : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    ∃ (effective : time.Instant) (timed cfg : iface.InterfaceOf R MB),
      iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (effective, timed) ∧
      (DeferredPollCommitAccepted before.ifaceState timed cfg after.ifaceState ∨
       DeferredPollCommitRefused before.ifaceState timed cfg after.ifaceState) := by
  obtain ⟨hCtx, hChg, eff, timed, cfg, hAdv, hRoutes, hCtxT, hChgT, hIpT, _, hKeep⟩ :=
    public_poll_route_commit_and_keep run
  have hTTrue : timed.changed = true := hChgT.trans hChanged
  simp only [hTTrue, ↓reduceIte] at hRoutes
  have hCxSame : ({ timed.cx with addressing := before.ifaceState.cx.addressing } : iface.context.Context) = timed.cx := by
    rw [hCtxT]
  have hStaged :
      (do
        let pending ← iface.InterfaceOf.set_addressing timed before.ifaceState.cx.addressing
        iface.InterfaceOf.routes_due pending) = ok cfg := by
    have hPending :
        ({ timed with cx := { timed.cx with addressing := before.ifaceState.cx.addressing }, changed := true } :
          iface.InterfaceOf R MB) = timed := by
      rw [hCxSame, ← hTTrue]
    simpa only [iface.InterfaceOf.set_addressing, Std.bind_ok, hPending] using hRoutes
  obtain ⟨applied, stack, hCfg, hCfgEq, hRefused⟩ :=
    (set_addressing_routes_due_iff timed cfg before.ifaceState.cx.addressing).mp hStaged
  have hCfgEq' : cfg = { timed with changed := false, stack := stack } := by
    simpa only [hCxSame] using hCfgEq
  have hCfgStack : cfg.stack = stack := by rw [hCfgEq']
  rw [← hCfgStack] at hCfg hCfgEq' hRefused
  refine ⟨eff, timed, cfg, hAdv, ?_⟩
  cases applied with
  | true =>
    have hBoundsT : IpNativeLiveBounds timed.stack.ip := by rw [hIpT]; exact bounds
    have hOwedT : Owes (ipMem R MB) timed.stack.ip.host.icmp frames := by rw [hIpT]; exact owed
    obtain ⟨post, _⟩ := stack_configure_native_readback hBoundsT hOwedT hCfg
    have h4Len : after.ifaceState.stack.ip.host.routes4_len.val =
        effectiveRouteCount before.ifaceState.cx.addressing.routing.routes4_len
          before.ifaceState.stack.ip.host.route_limits.1 := by
      rw [hKeep.2.1, post.routes4LenEq, hIpT]; rfl
    have h6Len : after.ifaceState.stack.ip.host.routes6_len.val =
        effectiveRouteCount before.ifaceState.cx.addressing.routing.routes6_len
          before.ifaceState.stack.ip.host.route_limits.2 := by
      rw [hKeep.2.2.2.1, post.routes6LenEq, hIpT]; rfl
    have h4Live : liveRoutes4 after.ifaceState.stack.ip =
        before.ifaceState.cx.addressing.routing.routes4.val.take
          after.ifaceState.stack.ip.host.routes4_len.val := by
      rw [hKeep.liveRoutes4_eq, post.routes4Eq, hKeep.2.1]
    have h6Live : liveRoutes6 after.ifaceState.stack.ip =
        before.ifaceState.cx.addressing.routing.routes6.val.take
          after.ifaceState.stack.ip.host.routes6_len.val := by
      rw [hKeep.liveRoutes6_eq, post.routes6Eq, hKeep.2.2.2.1]
    have hLim : after.ifaceState.stack.ip.host.route_limits =
        before.ifaceState.stack.ip.host.route_limits := by
      rw [hKeep.2.2.2.2.1, post.aux.routeLimitsEq, hIpT]
    left
    exact
      { wasChanged := hChanged
        timedCx := hCtxT
        timedIp := hIpT
        routesDue := hRoutes
        stackCfg := hCfg
        cfgEq := hCfgEq'
        postCommit := post
        routesKept := hKeep
        installedRoutes := ⟨by rw [hCtx, hLim]; exact h4Len, by rw [hCtx, hLim]; exact h6Len,
          by rw [hCtx]; exact h4Live, by rw [hCtx]; exact h6Live⟩
        routes4LenEq := h4Len
        routes6LenEq := h6Len
        liveRoutes4Eq := h4Live
        liveRoutes6Eq := h6Live
        routeLimitsEq := hLim
        afterCx := hCtx
        afterChanged := hChg }
  | false =>
    have hStackSame : cfg.stack = timed.stack := hRefused rfl
    have hKeepMatch : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host := by
      rw [hStackSame, hIpT] at hKeep
      exact hKeep
    right
    exact
      { wasChanged := hChanged
        timedCx := hCtxT
        timedIp := hIpT
        routesDue := hRoutes
        stackCfg := hCfg
        cfgStackEq := hStackSame
        cfgEq := hCfgEq'
        routesUnchanged := hKeepMatch
        afterCx := hCtx
        afterChanged := hChg }

/-- Direct readback for a completed `InterfaceOf.configure` call (`applied = true`)
retaining full `IpNativePostCommit`, `InstalledContextRoutes`, and capped route counts. -/
theorem iface_configure_accepted_readback {before after : iface.InterfaceOf R MB}
    {addressing : iface.Addressing} {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.stack.ip)
    (owed : Owes (ipMem R MB) before.stack.ip.host.icmp frames)
    (ran : iface.InterfaceOf.configure before addressing = ok (true, after)) :
    Stack.configure before.stack addressing.v4 addressing.n4 addressing.v6 addressing.n6
      addressing.routing = ok (true, after.stack) ∧
    after = { before with cx := { before.cx with addressing }, changed := false, stack := after.stack } ∧
    IpNativePostCommit before.stack addressing.v6 addressing.n6 addressing.routing after.stack ∧
    InstalledContextRoutes after ∧
    after.stack.ip.host.routes4_len.val =
      effectiveRouteCount addressing.routing.routes4_len before.stack.ip.host.route_limits.1 ∧
    after.stack.ip.host.routes6_len.val =
      effectiveRouteCount addressing.routing.routes6_len before.stack.ip.host.route_limits.2 ∧
    liveRoutes4 after.stack.ip = addressing.routing.routes4.val.take after.stack.ip.host.routes4_len.val ∧
    liveRoutes6 after.stack.ip = addressing.routing.routes6.val.take after.stack.ip.host.routes6_len.val ∧
    after.stack.ip.host.route_limits = before.stack.ip.host.route_limits := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨applied, stack⟩, hCfg, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases applied with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    cases (Library.ok_pair_inj ran).1
  | true =>
    simp only [↓reduceIte] at ran
    have hAfter := (Library.ok_pair_inj ran).2.symm
    have hStackEq : after.stack = stack := by rw [hAfter]
    rw [← hStackEq] at hCfg hAfter
    obtain ⟨post, _⟩ := stack_configure_native_readback bounds owed hCfg
    have hAddrEq : after.cx.addressing = addressing := by rw [hAfter]
    exact ⟨hCfg, hAfter, post,
      ⟨by rw [hAddrEq, post.aux.routeLimitsEq]; exact post.routes4LenEq,
       by rw [hAddrEq, post.aux.routeLimitsEq]; exact post.routes6LenEq,
       by rw [hAddrEq]; exact post.routes4Eq,
       by rw [hAddrEq]; exact post.routes6Eq⟩,
      post.routes4LenEq, post.routes6LenEq, post.routes4Eq, post.routes6Eq, post.aux.routeLimitsEq⟩

#print axioms iface_set_addressing_exact
#print axioms consecutive_set_addressing_stages_last
#print axioms public_poll_deferred_commit_outcome
#print axioms iface_configure_accepted_readback

end StackGlue.Poll
