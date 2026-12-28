import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollPublicRouteLifecycleRoutes
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros

/-! # Deferred addressing staging, commit-point readback, and installed-route preservation

Reuses `SameSettled`, `effectiveRouteCount`, `InstalledContextRoutes`,
and the verified post-commit preservation theorems from
`PollPublicRouteLifecyclePollRoutes` together with `set_addressing_routes_due_iff`
and `stack_configure_native_readback`:
1. `iface_set_addressing_exact`: a call of `InterfaceOf.set_addressing` leaves
   `dev`, `sockets`, `stack`, and installed routes unchanged while staging the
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

theorem advance_time_fields {before timed : iface.InterfaceOf R MB}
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
      SameSettled cfg.stack.ip input.state.ifaceState.stack.ip ∧
      input.state.ifaceState.cx = start.ifaceState.cx ∧
      input.state.ifaceState.changed = false := by
  have hRxPull : ∀ {isIp : Bool} {st0 : State} {now0 : time.Instant},
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st0.ifaceState st0.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp state now0 st0.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok (PollEgressInput.mk ⟨state, dev, sockets⟩ now0 isIp received udpEmpty)) = ok input →
      SameSettled st0.ifaceState.stack.ip input.state.ifaceState.stack.ip ∧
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

theorem public_poll_route_commit_and_keep {driver : device.Device D}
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
      SameSettled cfg.stack.ip after.ifaceState.stack.ip := by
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
    SameSettled before.stack.ip after.stack.ip := by
  unfold iface.InterfaceOf.set_addressing at h
  cases Library.ok_inj h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, SameSettled.refl _⟩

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
  postCommit : IpNativePostCommit (clocked timed.stack) before.cx.addressing.v6 before.cx.addressing.n6
    before.cx.addressing.routing cfg.stack
  routesKept : SameSettled cfg.stack.ip after.stack.ip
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
  routesUnchanged : SameSettled before.stack.ip after.stack.ip
  afterCx : after.cx = before.cx
  afterChanged : after.changed = false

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
    IpNativePostCommit (clocked before.stack) addressing.v6 addressing.n6 addressing.routing after.stack ∧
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
#print axioms iface_configure_accepted_readback

end StackGlue.Poll
