import StackProofs.Top.Glue.PollEntryRoutesReplay
import StackProofs.Top.Glue.PollEntryLinkConfigDirect
import StackProofs.Top.Glue.PollConfigureLinkCalls
import StackProofs.Top.Glue.PollNativeConfigureGateway
import LinkLayer.Top.Form.Setters.Withdraw6

/-! Concrete route replay before the final IPv6 configure call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section NativeOrderDirectReplay

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr Q A IC : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {applyIp : StackDriven.IpState R MB → IC → Result (StackDriven.IpState R MB)}
  {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
  {initial : Joined R MB TM UM B G C O U P Rows Addr}
  {netPend : layer.Pending (fictionet_interface_packets.Frame U32)}
  {upper : TransportPair TM UM B G C O U P Rows Addr}
  {outerPend : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "DirReach" =>
  PollReach tcp udp (chainRoutesApiOf applyDirectLinkConfig applyIp api) initial

private theorem direct_link_call_reaches {current : Layers}
    {link' : StackDriven.LinkState} {dc : DirectLinkConfigCall}
    (prior : DirReach current) (write : applyDirectLinkConfig current.lower.lower dc = ok link') :
    DirReach { current with lower := { current.lower with lower := link' } } :=
  Reach.call (now := 0#u64) (q := .inr (.inl dc)) (x := .inr ()) prior trivial
    (chainRoutesApiOf.call_link write)

theorem direct_ip_route_call_reaches {current : Layers}
    {ip' : StackDriven.IpState R MB} {ic : IC}
    (prior : DirReach current) (write : applyIp current.lower.upper ic = ok ip') :
    DirReach { current with lower := { current.lower with upper := ip' } } :=
  Reach.call (now := 0#u64) (q := .inr (.inr ic)) (x := .inr ()) prior trivial
    (chainRoutesApiOf.call_ip write)

private theorem configure_loop0_reaches_direct
    {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize} {link : StackDriven.LinkState} {t : _} {ip : StackDriven.IpState R MB}
    (run : Stack.configure_loop0 addrs4 len4 link at_ = ok t)
    (prior : DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    DirReach ⟨⟨unpackLoop0 t, ip, netPend⟩, upper, outerPend⟩ := by
  revert prior run
  refine Stack.configure_loop0.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ link at_ t, f link at_ = ok t →
      DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      DirReach ⟨⟨unpackLoop0 t, ip, netPend⟩, upper, outerPend⟩)
    (Loop.answers_admissible2 _) ?_ link at_ t
  intro rec ih link at_ t h hReach; dsimp only at h
  by_cases hpos : at_ < link.addresses_len
  · simp only [hpos, ↓reduceIte] at h
    obtain ⟨held, _, h⟩ := Library.bind_ok_inv h; obtain ⟨asked, _, h⟩ := Library.bind_ok_inv h
    cases asked with
    | true => obtain ⟨next, _, h⟩ := Library.bind_ok_inv h; exact ih link next t h hReach
    | false =>
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      exact ih link1 at_ t h (direct_link_call_reaches (dc := .address4 (.Withdraw held)) hReach ha4)
  · simp only [hpos, ↓reduceIte, ok.injEq] at h; subst h; exact hReach

private theorem configure_loop1_reaches_direct
    (mkAdd4 : Cidr4 → IC) (hAdd4 : ∀ ip cidr, applyIp ip (mkAdd4 cidr) = applyIpRoutesCall ip (.add4 cidr))
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {host host' : StackHost R MB}
    {link link' : StackDriven.LinkState} {bcasts bcasts' : Array U32 4#usize}
    {cnt cnt' i : Usize} {ip : StackDriven.IpState R MB}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok (host', link', bcasts', cnt'))
    (hHost : ip.host = host) (prior : DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    DirReach ⟨⟨link', { ip with host := host' }, netPend⟩, upper, outerPend⟩ := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ (ip : StackDriven.IpState R MB), ip.host = host →
      DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      DirReach ⟨⟨r.2.1, { ip with host := r.1 }, netPend⟩, upper, outerPend⟩ := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r → ∀ (ip : StackDriven.IpState R MB), ip.host = host →
        DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
        DirReach ⟨⟨r.2.1, { ip with host := r.1 }, netPend⟩, upper, outerPend⟩)
      (Loop.answers_admissible5 _) ?_
    intro rec ih host link bcasts cnt i r h ip hH hReach; dsimp only at h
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
          simp only [↓reduceIte] at hbr; obtain ⟨⟨h0, _, _⟩, hsub, hbr⟩ := Library.bind_ok_inv hbr
          have hh0 : h0 = host1 := by
            split at hsub
            · obtain ⟨_, _, hsub⟩ := Library.bind_ok_inv hsub; obtain ⟨⟨_, _⟩, _, hsub⟩ := Library.bind_ok_inv hsub
              exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm.trans hh0
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h; obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
      have hIpStep : applyIp ip (mkAdd4 cidr) = ok { ip with host := host1 } := by
        rw [hAdd4]; simp only [applyIpRoutesCall, hH, hadd, Std.bind_ok]; rfl
      have added1 := direct_ip_route_call_reaches (ic := mkAdd4 cidr) hReach hIpStep
      refine ih host2 link1 bcasts1 cnt1 i1 r h { ip with host := host1 } hh2.symm ?_
      split at ha4
      · cases Library.ok_inj ha4; exact added1
      · exact direct_link_call_reaches (dc := .address4 (.Install cidr1.address)) added1 ha4
    · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
      have hEq : { ip with host := host } = ip := by cases ip; simp only [← hH]
      simpa only [hEq] using hReach
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run ip hHost prior

private theorem configure_withdrawals_reach_direct
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link out : StackDriven.LinkState} {gone : List U128} {ip : StackDriven.IpState R MB}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out)
    (prior : DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    DirReach ⟨⟨out, ip, netPend⟩, upper, outerPend⟩ := by
  induction calls with
  | done => exact prior
  | kept _ _ _ _ _ ih => exact ih prior
  | @withdrawn link next out at_ own gone _ _ _ call _ ih =>
    rw [request6_withdraw_ignores_now link now link.now own.address] at call
    exact ih (direct_link_call_reaches (dc := .request6 (.Withdraw own.address)) prior call)

private theorem configure_installs_reach_direct
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : StackDriven.LinkState} {added : List U128} {ip : StackDriven.IpState R MB}
    (calls : ConfigureInstalls addrs6 now len6 link j added out)
    (clock : added = [] ∨ now = link.now)
    (prior : DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    DirReach ⟨⟨out, ip, netPend⟩, upper, outerPend⟩ := by
  induction calls with
  | done => exact prior
  | held _ _ _ _ _ _ ih => exact ih clock prior
  | @installed link after out j next cidr added _ _ _ call _ _ ih =>
    have nowEq := clock.resolve_left (List.cons_ne_nil _ _)
    have run : applyDirectLinkConfig link (.request6 (.Install cidr.address false none none)) = ok after := by
      simpa only [applyDirectLinkConfig, nowEq] using call
    have nextClock := nowEq.trans (request6_keeps call).1.2.1.symm
    exact ih (.inr nextClock)
      (direct_link_call_reaches (dc := .request6 (.Install cidr.address false none none)) prior run)

/-- Replay the actual configuration up to the literal IPv6 configure call. -/
theorem stack_configure_reaches_before_configure6_of
    (mkTake : U64 → IC)
    (hTake : ∀ ip time, applyIp ip (mkTake time) = applyIpRoutesCall ip (.takeRedirect4 time))
    (mkKeep : U64 → Option Redirect4 → IC)
    (hKeep : ∀ ip time saved, applyIp ip (mkKeep time saved) = applyIpRoutesCall ip (.keepRedirect4 time saved))
    (mkRecheck : U64 → IC)
    (hRecheck : ∀ ip time, applyIp ip (mkRecheck time) = applyIpRoutesCall ip (.recheckOwedV4 time))
    (mkClear : IC) (hClear : ∀ ip, applyIp ip mkClear = applyIpRoutesCall ip .clearAddrs4)
    (mkAdd4 : Cidr4 → IC) (hAdd4 : ∀ ip c, applyIp ip (mkAdd4 c) = applyIpRoutesCall ip (.add4 c))
    (mkGw4 : U32 → IC) (hGw4 : ∀ ip g, applyIp ip (mkGw4 g) = applyIpRoutesCall ip (.setRouter4 g))
    {joined : Layers} {s : iface.InterfaceOf R MB} {next : Stack R MB} {ss : Socks} {control : Control}
    (mkInst : IC) (hInstEq : ∀ ip, applyIp ip mkInst = applyIpRoutesCall ip (.installRoutes s.cx.addressing.routing))
    (mkConf : IC) (hConf : ∀ ip, applyIp ip mkConf = applyIpRoutesCall ip .configured)
    (prior : DirReach joined) (related : Related s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hClock : s.cx.addressing.n6 = 0#usize ∨ s.stack.last_now = s.stack.link.now) :
    ∃ (ip1 : StackDriven.IpState R MB) (s6Slice : Slice Cidr6),
      DirReach ⟨⟨next.link, ip1, control.networkPending⟩, joined.upper, control.transportPending⟩ ∧
      Ip.configure6 (StackEffect.Tx.ipMem R MB) ip1 s.stack.last_now s6Slice
        s.cx.addressing.routing.gateway6 = ok next.ip ∧
      next.link.medium = s.stack.link.medium ∧ next.turn = s.stack.turn := by
  obtain ⟨⟨stages⟩, linkStable, -, turn, -⟩ := stack_configure_factor hcfg
  obtain ⟨linkEq, ipEq, -, -⟩ := stages.returned_layers
  obtain ⟨cleared, clearRun, clearEq⟩ := stages.withdraw4
  obtain ⟨withdrawn, withdrawRun, withdrawEq⟩ := stages.withdraw6
  obtain ⟨gone, added, linkCalls⟩ := stages.linkCalls
  have clearedEq : stages.linkKept4 = unpackLoop0 cleared := clearEq
  have withdrawnEq : stages.linkWithdrawn = unpackLoop3 withdrawn := withdrawEq
  have stageClock : stages.linkWithdrawn.now = s.stack.link.now := by
    have c0 := (configure_loop0_keeps clearRun).1.2.1
    have c1 := (configure_loop1_keeps stages.address4).1.2.1
    have cB : stages.withBroadcasts.now = stages.linkV4.now :=
      stages.from_broadcasts (P := fun link => link.now = stages.linkV4.now) rfl fun _ set =>
        (set_ipv4_broadcasts_keeps set).1.2.1
    have c2 := (configure_loop2_keeps withdrawRun).1.2.1
    rw [withdrawnEq, c2, cB, c1, clearedEq, c0]
  have hInstallClock : stages.len6.val ≤ (0#usize : Usize).val ∨
      s.stack.last_now = stages.linkWithdrawn.now := by
    rcases hClock with zero | same
    · left
      have counted := (congrArg address_count zero).symm.trans stages.length6
      have countValue := StackEffect.address_count_val counted
      change stages.len6.val = 0 at countValue
      exact le_of_eq countValue
    · right
      exact same.trans stageClock.symm
  have hJoinedEq : joined = joinedView s ss control := related
  subst hJoinedEq
  have rTaken := direct_ip_route_call_reaches (ip' := { s.stack.ip with host := stages.hostTaken })
    (ic := mkTake s.stack.last_now) prior (by
      rw [hTake]
      simp only [applyIpRoutesCall, joinedView, stages.takeRedirect, Std.bind_ok]
      rfl)
  have rClearLink := configure_loop0_reaches_direct clearRun rTaken
  rw [← clearedEq] at rClearLink
  have rClearIp := direct_ip_route_call_reaches (ic := mkClear) rClearLink (by rw [hClear]; rfl)
  have rAddresses := configure_loop1_reaches_direct mkAdd4 hAdd4 stages.address4 rfl rClearIp
  have rBroadcast := stages.from_broadcasts
    (P := fun link => DirReach ⟨⟨link, { s.stack.ip with host := stages.hostV4 }, control.networkPending⟩,
      (joinedView s ss control).upper, control.transportPending⟩) rAddresses fun _ set =>
    direct_link_call_reaches (dc := .setIpv4Broadcasts stages.broadcastSlice) rAddresses set
  have rWithdraw := configure_withdrawals_reach_direct linkCalls.withdrawals rBroadcast
  have installClock := hInstallClock.imp linkCalls.installs.none_asked id
  have rInstall := configure_installs_reach_direct linkCalls.installs installClock rWithdraw
  have rRoutes := direct_ip_route_call_reaches (ip' := { s.stack.ip with host := stages.routed }) (ic := mkInst)
    rInstall (by rw [hInstEq]; simp only [applyIpRoutesCall, stages.routes, Std.bind_ok])
  have rConfigured := direct_ip_route_call_reaches (ic := mkConf) rRoutes
    (by rw [hConf]; exact stages.configureIp)
  have rGateway := direct_ip_route_call_reaches (ip' := { stages.configured with host := stages.configuredWritten })
    (ic := mkGw4 s.cx.addressing.routing.gateway4) rConfigured (by rw [hGw4]; rfl)
  have rKeep := direct_ip_route_call_reaches (ip' := { stages.configured with host := stages.gw.kept })
    (ic := mkKeep s.stack.last_now stages.redirect) rGateway
    (by rw [hKeep]; simp only [applyIpRoutesCall, stages.keepConfigured, Std.bind_ok])
  have rRecheck := direct_ip_route_call_reaches (ip' := stages.gatewaySet)
    (ic := mkRecheck s.stack.last_now) rKeep
    (by
      rw [hRecheck]; simp only [applyIpRoutesCall, stages.recheckKept, Std.bind_ok]
      exact congrArg ok stages.gatewaySetEq.symm)
  refine ⟨stages.gatewaySet, stages.valid6, ?_, ?_, linkStable.1, turn⟩
  · rw [linkEq]
    exact rRecheck
  · rw [ipEq]
    exact stages.configure6

end NativeOrderDirectReplay

#print axioms direct_ip_route_call_reaches
#print axioms stack_configure_reaches_before_configure6_of

end StackGlue.Poll
