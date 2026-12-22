import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixArrive
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollDeferredRouteConfig
import StackProofs.Top.Glue.PollNativeConfigureRefused
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros

/-! # A network never given a static route has none

The calls of `PublicTrace.EmptySixFit` are polls, address settings whose accepted addressing has no
static route and at most four IPv6 addresses (none under a device MTU of 1280), and calls that
leave the interface as it is, as those on sockets do. After any sequence of them both route
tables of IP are empty, its IPv6 addresses fit its table, and the interface's addressing is
such a one too. The device the constructors left is the one they were given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What such calls keep. -/
structure EmptySixFitInterface (s : iface.InterfaceOf R MB) : Prop where
  applied : s.changed = false
  context : EmptySixFitContext s.cx
  routes : IpNativeEmptyRoutes s.stack.ip
  six : SixFitBounds s.stack.ip
  room : 4 ≤ s.stack.ip.host.address_limits.2.val

/-- IPv6's count, its limit and the MTU, as at `start`. -/
private def SixAs (start ip : StackEffect.StackIp R MB) : Prop := SameSixFit start.host ip.host

private theorem deferred_for_six {s s' : StackEffect.StackIp R MB} {now : U64} {retry : layer.Retry}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) s now retry = ok s') : SameSixFit s.host s'.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at ran
  obtain ⟨_, deferred, ran⟩ := Library.bind_ok_inv ran
  have first := ip_deferred_keeps_six_fit deferred
  obtain ⟨o, -, ran⟩ := Library.bind_ok_inv ran
  cases o <;> (cases Library.ok_inj ran; exact first)

private theorem sixKeeper (start : StackEffect.StackIp R MB) : IpKeeper (SixAs start) where
  arrive ran := fun held => held.trans (ip_arrive_keeps_six_fit ran)
  unblocked ran := fun held => held.trans (ip_unblocked_keeps_six_fit ran)
  lower_progress ran := fun held => held.trans (ip_lower_progress_keeps_six_fit ran)
  deferred_for ran := fun held => held.trans (deferred_for_six ran)
  set_acquiring4 ran := fun held => held.trans (ip_set_acquiring4_keeps_six_fit ran)
  emit ran := fun held => held.trans (ip_emit_keeps_six_fit ran)
  unsent ran := fun held => held.trans (ip_unsent_keeps_six_fit ran)
  want ran := fun held => held.trans (ip_want_keeps_six_fit ran)
  wrap ran := fun held => held.trans (ip_wrap_keeps_six_fit ran)
  prepare ran := fun held => held.trans (ip_prepare_keeps_six_fit ran)
  path_too_big ran := fun held => held.trans (ip_path_too_big_keeps_six_fit ran)
  refused ran := fun held => held.trans (ip_refused_keeps_six_fit ran)
  release ran := fun held => held.trans (ip_release_keeps_six_fit ran)
  take_failed_v6 ran := fun held => held.trans (by
    have same := ip_take_failed_v6_keeps_now ran
    exact ⟨congrArg (·.six.len) same, congrArg Host.address_limits same, congrArg (·.config.mtu) same⟩)
  path_mtu_clock ran := fun held => held.trans (host_path_mtu_clock_keeps_six_fit ran)

private theorem timed_changed {before timed : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (ran : iface.InterfaceOf.advance_time before timestamp = ok (eff, timed)) : timed.changed = before.changed := by
  unfold iface.InterfaceOf.advance_time at ran
  simp only [StackTime.total_micros_eq, StackEffect.last_now_eq, StackTime.from_micros_eq] at ran
  simp only [Std.bind_ok] at ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2; rfl

/-- A poll with no addressing left to apply keeps the count, the limit and the MTU. -/
private theorem poll_keeps_six {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {timestamp : time.Instant}
    {answer : iface.PollResult} (applied : start.ifaceState.changed = false)
    (run : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) : SameSixFit start.ifaceState.stack.ip.host out.ifaceState.stack.ip.host := by
  have keep := sixKeeper start.ifaceState.stack.ip
  obtain ⟨input, mid, _, _, prepared, egress, _, _, same, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 run
  rw [← same]
  refine (egress_loop_keeps_ip_property keep egress).1 ?_
  obtain ⟨_, timed, cfg, _, advance, routes, _, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have still : timed.changed = false := by rw [timed_changed advance]; exact applied
  rw [still] at routes
  cases Library.ok_inj routes
  have configured : SixAs start.ifaceState.stack.ip timed.stack.ip := by
    rw [advance_time_keeps_ip advance]; exact .refl _
  cases rest with
  | regular firstPull rx pull =>
    exact (pull_phase_keeps_ip_property keep tcp udp pull).1
      ((receive_frames_keeps_ip_property keep _ _ driver tcp udp rx).1
        ((pull_phase_keeps_ip_property keep tcp udp firstPull).1 configured))
  | bootstrap _ firstPull _ acquire rx clear lastPull _ =>
    have first := (pull_phase_keeps_ip_property keep tcp udp firstPull).1 configured
    refine (pull_phase_keeps_ip_property keep tcp udp lastPull).1 ?_
    refine set_acquiring4_keeps_ip_property keep clear ?_
    refine (receive_frames_keeps_ip_property keep _ _ driver tcp udp rx).1 ?_
    exact set_acquiring4_keeps_ip_property keep acquire first

namespace EmptySixFitInterface

/-- A fresh interface. -/
theorem made {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {dev dev' : D}
    {now : time.Instant} {s : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    EmptySixFitInterface s := by
  obtain ⟨_, room, six⟩ := sixFit_initial_of_iface_new ran
  have made_ := iface_new_initial_facts driver address linkSources ports dev dev' now s ran
  have context := emptySixFitContext_of_iface_new ran
  obtain ⟨len4, len6, _, _⟩ := installedContextRoutes_of_iface_new ran
  rw [context.1.1] at len4
  rw [context.1.2] at len6
  exact ⟨made_.changedFalse, context,
    ⟨by simp [liveRoutes4, len4, effectiveRouteCount], by simp [liveRoutes6, len6, effectiveRouteCount]⟩, six,
    by rw [room]; decide⟩

/-- A configure, from a state a trace reached. -/
theorem configured {p : PublicProfile} {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (at_ : EmptySixFitInterface before.ifaceState) {addressing : iface.Addressing} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (answer, next))
    (fits : answer = true → EmptySixFitAddressing before.ifaceState.cx.device_ip_mtu addressing) :
    EmptySixFitInterface next := by
  cases answer with
  | false => rw [iface_configure_false_eq ran]; exact at_
  | true =>
    obtain ⟨empty, small, wide⟩ := fits rfl
    have rel : ∃ l h, IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        before.ifaceState.stack.ip l h := by
      rcases reached.lower.lower with staged | still
      · exact ⟨_, _, staged.ip⟩
      · exact ⟨_, _, still.ip⟩
    obtain ⟨_, _, rel⟩ := rel
    obtain ⟨bounds, _, owed⟩ := ipNativeUnifiedRel_commitReadback rel
    have mtu : before.ifaceState.stack.ip.host.config.mtu.val = before.ifaceState.cx.device_ip_mtu.val := by
      rw [rel.egressMtu.device, m.base.ipMtu, reached.lower.deviceMtu]
    obtain ⟨stackRan, eq, _, _, len4, len6, live4, live6, _⟩ := iface_configure_accepted_readback bounds owed ran
    obtain ⟨six, room⟩ := stack_configure_true_six_fit bounds owed at_.room small (by rw [mtu]; exact wide) stackRan
    refine ⟨by rw [eq], ?_, ?_, six, room⟩
    · rw [eq]; exact ⟨empty, small, wide⟩
    · rw [empty.1] at len4
      rw [empty.2] at len6
      exact ⟨by rw [live4, len4]; simp [effectiveRouteCount], by rw [live6, len6]; simp [effectiveRouteCount]⟩

/-- A setting of the addresses, from a state a trace reached. -/
theorem ipAddrsSet {p : PublicProfile} {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (at_ : EmptySixFitInterface before.ifaceState) {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.set_ip_addrs before.ifaceState cidrs = ok (answer, next))
    (fits : answer = true → EmptySixFitAddressing before.ifaceState.cx.device_ip_mtu next.cx.addressing) :
    EmptySixFitInterface next := by
  rcases set_ip_addrs_run ran with
    ⟨rfl, rfl⟩ | ⟨rfl, _, refused⟩ | ⟨rfl, addressing, mid, addrs, configured, installed, rfl⟩
  · exact at_
  · rw [iface_configure_false_eq refused]; exact at_
  · have kept := at_.configured reached configured (fun _ => installed ▸ fits rfl)
    exact ⟨kept.applied, kept.context, kept.routes, kept.six, kept.room⟩

theorem polled {p : PublicProfile} {before after : p.State} (at_ : EmptySixFitInterface before.ifaceState)
    {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : EmptySixFitInterface after.ifaceState := by
  obtain ⟨routes, cx, applied⟩ := poll_keeps_installed_routes at_.applied ran
  have six := poll_keeps_six at_.applied ran
  refine ⟨applied, by rw [cx]; exact at_.context, ⟨?_, ?_⟩, at_.six.of_sameSixFit six, ?_⟩
  · rw [routes.liveRoutes4_eq]; exact at_.routes.1
  · rw [routes.liveRoutes6_eq]; exact at_.routes.2
  · rw [six.2.1]; exact at_.room

end EmptySixFitInterface

variable {p : PublicProfile}

/-- A poll, a setting of the addresses whose accepted addressing has no static route and fits, or a
call that leaves the interface. -/
def PublicCall.EmptySixFit {before after : p.State} (call : PublicCall p before after) : Prop :=
  match call with
  | .poll .. => True
  | .setIpAddrs _ answer next _ =>
      answer = true → EmptySixFitAddressing before.ifaceState.cx.device_ip_mtu next.cx.addressing
  | _ => after.ifaceState = before.ifaceState

def PublicTrace.EmptySixFit : {before after : p.State} → PublicTrace p before after → Prop
  | _, _, .nil _ => True
  | _, _, .cons call rest => call.EmptySixFit ∧ rest.EmptySixFit

/-- From any reached state with such an interface. `laws` are those of the calls. -/
theorem PublicTrace.keeps_empty_six_fit
    (laws : ∀ {before after : p.State} (call : PublicCall p before after) {model : PublicModel p},
      PublicReached p before model → call.Steps model)
    {initial final : p.State} (calls : PublicTrace p initial final) (fits : calls.EmptySixFit) {m : PublicModel p}
    (reached : PublicReached p initial m) (at_ : EmptySixFitInterface initial.ifaceState) :
    EmptySixFitInterface final.ifaceState := by
  induction calls generalizing m with
  | nil _ => exact at_
  | cons call rest ih =>
    obtain ⟨next, _, _, there⟩ := laws call reached
    refine ih fits.2 there ?_
    have here := fits.1
    cases call with
    | poll _ _ _ ran => exact at_.polled ran
    | setIpAddrs _ _ _ ran => exact at_.ipAddrsSet reached ran here
    | _ => exact (show _ = _ from here) ▸ at_

/-- From the constructors on. -/
theorem public_trace_empty_routes
    (laws : ∀ {before after : p.State} (call : PublicCall p before after) {model : PublicModel p},
      PublicReached p before model → call.Steps model)
    {initial final : p.State} (start : PublicNetStart p initial) {m : PublicModel p}
    (reached : PublicReached p initial m) (calls : PublicTrace p initial final) (fits : calls.EmptySixFit) :
    EmptySixFitContext final.ifaceState.cx ∧ IpNativeEmptyRoutes final.ifaceState.stack.ip ∧
      SixFitBounds final.ifaceState.stack.ip ∧ initial.dev = start.device := by
  have fresh := EmptySixFitInterface.made start.ifaceNew
  have ip : initial.ifaceState.stack.ip = start.fresh.stack.ip := by
    have limited := start.limited
    unfold Stack.set_receive_limit at limited
    obtain ⟨_, _, limited⟩ := Library.bind_ok_inv limited
    rw [← Library.ok_inj limited]
  have first : EmptySixFitInterface initial.ifaceState := by
    refine ⟨?_, ?_, by rw [ip]; exact fresh.routes, by rw [ip]; exact fresh.six, by rw [ip]; exact fresh.room⟩
    · rw [start.iface]; exact fresh.applied
    · rw [start.iface]; exact fresh.context
  have last := calls.keeps_empty_six_fit laws fits reached first
  exact ⟨last.context, last.routes, last.six, (iface_new_initial_facts p.driver start.address start.linkSources
    start.ports start.device initial.dev start.now start.fresh start.ifaceNew).devEq⟩

#print axioms PublicTrace.keeps_empty_six_fit
#print axioms public_trace_empty_routes

end StackGlue.Poll
