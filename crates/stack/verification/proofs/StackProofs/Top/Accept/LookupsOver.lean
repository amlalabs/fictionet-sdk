import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Iface.Full
import StackProofs.Effect.Iface.Quiet
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Effect.Stack.LearnNeighbour4
import StackProofs.Effect.Stack.LinkTook
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollPublicPollEquations
import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollStackConfigGen
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.PublicCallSets
import StackProofs.Top.Glue.SocketsInStep
import StackProofs.Effect.Iface.RoutesDue

/-! # Between two public calls no lookup is put off, and the lookups come last

A call that sends goes on until the lookups put off had their turn, and leaves the next call to send other output first
(`EgressLoopRun.lookups_over`). No other call changes the turn. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackGlue.Poll
open IpLayerTop (MulticastCall)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

section Loop

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D} {now : fictionet_core.Time}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}

private theorem quiet_last {s t : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {asked marked changed : Bool} (ran : iface.egress.InterfaceOf.quiet lm.mem im.mem tcp udp s set asked marked = ok
        ((changed, false), t, set')) :
    t.stack.lookups = .Last := by
  obtain ⟨-, is, -⟩ | ⟨-, -, _, -, is, -⟩ | ⟨-, -, -, rfl, -⟩ := StackEffect.quiet_ran ran
  · cases is
  · cases is
  · rfl

private theorem ends_last {s t : stackOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (ran : StackEffect.lookupsEnd tcp udp s set = ok (t, set')) : t.lookups = .Last := by
  unfold StackEffect.lookupsEnd at ran
  split at ran
  · cases Library.ok_inj ran; assumption
  · obtain ⟨_, -, told⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, -, rfl⟩ := StackEffect.link_took_ran told; rfl

private theorem full_last {s t : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {marked : Bool} {answer : Bool × Bool} (ran : iface.egress.InterfaceOf.full lm.mem im.mem tcp udp s set marked = ok
        (answer, t, set')) :
    t.stack.lookups = .Last := by
  rw [StackEffect.full_eq] at ran
  obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact ends_last told

/-- After a phase that nothing follows the lookups come last. -/
private theorem settled {ended : EgressEnd} {marked changed : Bool}
    (run : ended.settle tcp udp start marked = ok ((changed, false), out)) : out.ifaceState.stack.lookups = .Last := by
  cases ended with
  | again => cases Library.ok_inj run
  | quiet =>
    obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact quiet_last ran
  | full =>
    obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact full_last ran
  | spent =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · cases Library.ok_inj run
    · obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact full_last ran

theorem _root_.StackGlue.Poll.EgressLoopRun.lookups_over {isIp udpEmpty before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    out.ifaceState.stack.lookups = .Last := by
  obtain ⟨_, _, resume, -, ⟨_, _, _, _, -, -, last⟩, rest⟩ := run
  cases resume with
  | false => cases rest; exact settled last
  | true =>
    replace rest : ResumeRun driver now tcp udp isIp _ out := rest
    clear last
    induction rest with
    | stop _ phase => obtain ⟨_, _, _, _, -, -, last⟩ := phase; exact settled last
    | again _ _ _ ih => exact ih

end Loop

variable {p : PublicProfile} {before after : p.State}

private theorem configured {im : IpMemory} {a b : stackOn! lm im} {v4 n4 v6 n6 routing applied}
    (ran : Stack.configure lm.mem im.mem a v4 n4 v6 n6 routing = ok (applied, b)) : b.lookups = a.lookups := by
  unfold Stack.configure at ran
  iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid, _, ran⟩ := Library.bind_ok_inv ran
  cases valid with
  | false => cases Library.ok_inj ran; rfl
  | true =>
    simp only [↓reduceIte] at ran
    iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    iterate 10 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, copied, ran⟩ := Library.bind_ok_inv ran
    rw [StackEffect.sync_link_due_eq] at ran
    split at ran <;>
    · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨-, rfl⟩ := ran
      exact (copied_preserves_layers copied).2.2.2.2.2.1

private theorem entered {s timed cfg : p.Iface} {timestamp eff : fictionet_core.Time}
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    cfg.stack.lookups = s.stack.lookups := by
  refine Eq.trans ?_ (congrArg (·.lookups) (iface_advance_time_stack advance))
  split at routes
  · rw [StackEffect.routes_due_eq] at routes
    obtain ⟨⟨_, _⟩, ran, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    exact configured ran
  · cases Library.ok_inj routes; rfl

private theorem pulled {s s' : p.Iface} {ss ss' : p.Sockets} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s ss = ok (quiet, s', ss')) : s'.stack.lookups = s.stack.lookups := by
  obtain ⟨noticed, _, _, _, _, calls⟩ := pull_phase_calls run
  have copy := calls.copy
  rw [calls.returned]
  refine Eq.trans (b := noticed.lookups) ?_ ?_
  rotate_left
  · cases calls.notices with
    | idle => rfl
    | drained _ _ deadline =>
      rw [StackEffect.sync_link_due_eq] at deadline
      split at deadline <;> cases Library.ok_inj deadline <;> rfl
  · unfold Stack.sync6 at copy
    obtain ⟨_, -, copy⟩ := Library.bind_ok_inv copy
    split at copy
    · cases Library.ok_inj copy; rfl
    · obtain ⟨_, copied, copy⟩ := Library.bind_ok_inv copy
      cases Library.ok_inj copy
      exact (copied_preserves_layers copied).2.2.2.2.2.1

/-- **What a poll does before its egress loop**, or in place of one, leaves the lookups last. -/
theorem lookups_over_intake (p : PublicProfile) :
    IntakeKept p (fun a _ => a.lookups = .Last) (fun a _ => a.lookups = .Last) (fun a _ => a.lookups = .Last) where
  first := ⟨fun over _ => over, fun over _ => over, fun over _ => over⟩
  again := ⟨fun over _ => over, fun over _ => over, fun over _ => over⟩
  synced := id
  pull over ran := (pulled ran).trans over
  acquiring over ran := (set_acquiring4_keeps_lookups ran).trans over
  frame over ran := (deliver_frame_keeps_config_gen _ ran).2.trans over
  textWaits over _ := over
  finish over _ _ := over
  table over _ := over
  mark := id

/-- The clock and the routes are set. -/
theorem lookups_over_entered (over : before.ifaceState.stack.lookups = .Last) {timed cfg : p.Iface} {timestamp eff : fictionet_core.Time}
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    cfg.stack.lookups = .Last := (entered advance routes).trans over

/-- **Every public call** leaves the lookups last. -/
theorem _root_.StackGlue.Poll.PublicCall.keeps_lookups_over {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) (over : before.ifaceState.stack.lookups = .Last) :
    after.ifaceState.stack.lookups = .Last := by
  obtain ⟨_, _, -, there⟩ := public_call_steps call reached
  cases sets : call.setsStack with
  | false => rw [PublicCall.leaves_stack sets]; exact over
  | true =>
  have group {call : MulticastCall} {answer : Bool} {next : stackOn! p.link p.ip}
      (ran : call.run before.ifaceState.stack = ok (answer, next)) : next.lookups = .Last := by
    have same := ipNativeUnified_group_kept (before := before.ifaceState.stack) reached.lower.lower.ip ran
    unfold MulticastKept at same
    rw [same]; exact over
  cases call
  case poll ran =>
    obtain ⟨_, _, _, _, -, loop, -, -, same, -⟩ := (public_poll_run_iff ..).1 ran
    rw [← same]; exact loop.lookups_over
  case pollEgress ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff ..).mp ran
    rw [run.final]; exact run.loop.lookups_over
  case pollIngressSingle ran =>
    exact (lookups_over_intake p).poll_ingress_single (lookups_over_entered over) there.udp.carrier.table ran
  case setIpAddrs ran =>
    obtain ⟨given, gives, told⟩ := StackEffect.set_ip_addrs_ran ran
    have taken : given.stack.lookups = .Last := by
      rcases set_ip_addrs_made gives with ⟨-, -, rfl⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨-, rfl, rfl⟩ | ⟨-, takes⟩, rfl⟩
      · exact over
      · exact over
      · unfold iface.InterfaceOf.configure at takes
        obtain ⟨⟨applied, _⟩, ran, made⟩ := Library.bind_ok_inv takes
        have same := configured ran
        cases applied <;> cases Library.ok_inj made <;> exact same.trans over
    rcases told with ⟨-, rfl, -⟩ | ⟨-, tells⟩
    · exact taken
    · exact (lookups_over_intake p).tell_ip_addrs taken tells
  case applyRoutes waits ran =>
    exact lookups_over_entered over (advance_time_still rfl) ((ite_eq_left waits).trans (StackEffect.apply_routes_ran waits ran).1)
  case setAnyIp ran =>
    obtain ⟨sets, -, -⟩ := StackEffect.set_any_ip_ran ran
    unfold Stack.set_any_ip at sets
    obtain ⟨_, -, copied⟩ := Library.bind_ok_inv sets
    rw [(copied_preserves_layers copied).2.2.2.2.2.1]; exact over
  case joinGroup4 address _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
    exact group (call := .join4 address) took
  case joinGroup6 address _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
    exact group (call := .join6 address) took
  case leaveGroup4 address _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
    exact group (call := .leave4 address) took
  case leaveGroup6 address _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
    exact group (call := .leave6 address) took
  case setReceiveLimit ran => cases Library.ok_inj ((interface_set_receive_limit _ _).symm.trans ran); exact over
  case setReassemblyTimeout ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact over
  case setHardwareAddr ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    unfold Stack.set_hardware_addr at took
    obtain ⟨⟨_, _⟩, -, took⟩ := Library.bind_ok_inv took
    cases Library.ok_inj took; exact over
  case learnNeighbour4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    obtain ⟨_, _, _, -, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran took
    exact over
  all_goals cases sets

/-- So does a new net. -/
theorem lookups_over_start (start : PublicNetStart p before) : before.ifaceState.stack.lookups = .Last := by
  obtain ⟨_, _, _, _, _, _, ran, -, last, -, stack⟩ := iface_new_configured start.ifaceNew
  rw [start.iface]
  exact (congrArg Stack.lookups stack).trans ((configured ran).trans last)

#print axioms lookups_over_start
#print axioms StackGlue.Poll.EgressLoopRun.lookups_over
#print axioms StackGlue.Poll.PublicCall.keeps_lookups_over

end StackAccept
