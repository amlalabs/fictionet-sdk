import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Iface.Full
import StackProofs.Effect.Iface.Quiet
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Effect.Stack.LearnNeighbour4
import StackProofs.Effect.Stack.LinkTook
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollPublicIngressSingleRun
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

/-! # No lookup is put off between two public calls

A call that sends goes on until the lookups put off had their turn (`EgressLoopRun.lookups_over`). No other call puts one
off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open IpLayerTop (MulticastCall)

set_option autoImplicit false

namespace StackAccept

section Loop

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D} {now : time.Instant}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}

/-- A phase that nothing follows leaves no lookup put off. -/
private theorem settled {ended : EgressEnd} {marked changed : Bool}
    (run : ended.settle tcp udp start marked = ok ((changed, false), out)) : out.ifaceState.stack.lookups ≠ .PutOff := by
  cases ended with
  | again => cases Library.ok_inj run
  | quiet =>
    obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨-, is, -⟩ | ⟨-, -, _, -, is, -⟩ | ⟨-, -, -, rfl, -⟩ := StackEffect.quiet_ran ran
    · cases is
    · cases is
    · exact nofun
  | full =>
    obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rw [StackEffect.full_eq] at ran
    obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    split at told
    · obtain ⟨_, -, -, rfl⟩ := StackEffect.link_took_ran told; exact nofun
    · cases Library.ok_inj told; exact nofun

theorem _root_.StackGlue.Poll.EgressLoopRun.lookups_over {isIp udpEmpty before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    out.ifaceState.stack.lookups ≠ .PutOff := by
  obtain ⟨_, _, resume, -, ⟨_, _, _, -, first⟩, rest⟩ := run
  cases resume with
  | false => cases rest; exact settled first
  | true =>
    replace rest : ResumeRun driver now tcp udp isIp _ out := rest
    clear first
    induction rest with
    | stop _ phase => obtain ⟨_, _, _, -, last⟩ := phase; exact settled last
    | again _ _ _ ih => exact ih

end Loop

variable {p : PublicProfile} {before after : p.State}

private theorem configured {R MB : Usize} {a b : Stack R MB} {v4 n4 v6 n6 routing applied}
    (ran : Stack.configure a v4 n4 v6 n6 routing = ok (applied, b)) : b.lookups = a.lookups := by
  unfold Stack.configure at ran
  iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid, _, ran⟩ := Library.bind_ok_inv ran
  cases valid with
  | false => cases Library.ok_inj ran; rfl
  | true =>
    simp only [↓reduceIte] at ran
    iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    iterate 10 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, copied, ran⟩ := Library.bind_ok_inv ran
    rw [StackEffect.sync_link_due_eq] at ran
    split at ran <;>
    · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨-, rfl⟩ := ran
      exact (copied_preserves_layers copied).2.2.2.2.2.1

private theorem entered {s timed cfg : p.Iface} {timestamp eff : time.Instant}
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    cfg.stack.lookups = s.stack.lookups := by
  refine Eq.trans ?_ (congrArg (·.lookups) (iface_advance_time_stack advance))
  split at routes
  · unfold iface.InterfaceOf.routes_due at routes
    obtain ⟨⟨_, _⟩, ran, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    exact configured ran
  · cases Library.ok_inj routes; rfl

private theorem pulled {s s' : p.Iface} {ss ss' : p.Sockets} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase p.tcp p.udp s ss = ok (quiet, s', ss')) : s'.stack.lookups = s.stack.lookups := by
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

private theorem acquiring {R MB : Usize} {a b : Stack R MB} {marks active : Bool}
    (ran : (if marks then Stack.set_acquiring4 a active else ok a) = ok b) : b.lookups = a.lookups := by
  split at ran
  · unfold Stack.set_acquiring4 at ran
    split at ran <;>
    · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran; rfl
  · cases Library.ok_inj ran; rfl

/-- **Every public call** leaves no lookup put off. -/
theorem _root_.StackGlue.Poll.PublicCall.keeps_lookups_over {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) (over : before.ifaceState.stack.lookups ≠ .PutOff) :
    after.ifaceState.stack.lookups ≠ .PutOff := by
  cases sets : call.setsStack with
  | false => rw [PublicCall.leaves_stack sets]; exact over
  | true =>
  have group {call : MulticastCall} {answer : Bool} {next : Stack p.R p.MB}
      (ran : call.run before.ifaceState.stack = ok (answer, next)) : next.lookups ≠ .PutOff := by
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
    obtain ⟨_, _, _, _, _, asked, _, advance, routes, entry, -, receive⟩ := ingress_single_run_iff.1 ran
    have asked_ : asked.ifaceState.stack.lookups ≠ .PutOff := by
      cases entry with
      | matched _ pull | regular _ _ _ pull | acquiring _ _ _ pull =>
        rw [pulled pull, entered advance routes]; exact over
    cases receive with
    | empty => exact asked_
    | frame _ _ enter deliver leave _ pull =>
      rw [pulled pull, acquiring leave, (deliver_frame_keeps_config_gen _ deliver).2, acquiring enter]
      exact asked_
  case pollMaintenance ran =>
    obtain ⟨_, _, _, _, _, advance, routes, -, pull⟩ := poll_maintenance_ran ran
    rw [pulled pull, entered advance routes]; exact over
  case syncSockets => exact over
  case setIpAddrs ran =>
    obtain ⟨gives, -⟩ := StackEffect.set_ip_addrs_ran ran
    rcases set_ip_addrs_made gives with ⟨-, -, rfl⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨-, rfl, rfl⟩ | ⟨-, takes⟩, rfl⟩
    · exact over
    · exact over
    · unfold iface.InterfaceOf.configure at takes
      obtain ⟨⟨applied, _⟩, ran, made⟩ := Library.bind_ok_inv takes
      have same := configured ran
      cases applied <;> cases Library.ok_inj made <;> exact fun off => over (same.symm.trans off)
  case setAnyIp ran =>
    obtain ⟨sets, -, -⟩ := StackEffect.set_any_ip_ran ran
    unfold Stack.set_any_ip at sets
    obtain ⟨_, -, copied⟩ := Library.bind_ok_inv sets
    rw [(copied_preserves_layers copied).2.2.2.2.2.1]; exact over
  case joinGroup4 address _ _ ran => exact group (call := .join4 address) ran
  case joinGroup6 address _ _ ran => exact group (call := .join6 address) ran
  case leaveGroup4 address _ _ ran => exact group (call := .leave4 address) ran
  case leaveGroup6 address _ _ ran => exact group (call := .leave6 address) ran
  case setReceiveLimit ran =>
    unfold Stack.set_receive_limit at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran; exact over
  case setReassemblyTimeout ran =>
    rcases StackEffect.set_reassembly_timeout_cases ran with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact over
  case setHardwareAddr ran =>
    unfold Stack.set_hardware_addr at ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran; exact over
  case learnNeighbour4 ran =>
    obtain ⟨_, _, _, -, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
    exact over
  all_goals cases sets

/-- A new net has put none off. -/
theorem lookups_over_start (start : PublicNetStart p before) : before.ifaceState.stack.lookups ≠ .PutOff := by
  obtain ⟨_, _, _, _, _, ran, -, last, stack⟩ := iface_new_configured start.ifaceNew
  rw [← Library.ok_inj ((StackEffect.set_receive_limit_eq _ _).symm.trans start.limited)]
  exact fun off => nomatch last.symm.trans ((configured ran).symm.trans ((congrArg Stack.lookups stack).symm.trans off))

#print axioms lookups_over_start
#print axioms StackGlue.Poll.EgressLoopRun.lookups_over
#print axioms StackGlue.Poll.PublicCall.keeps_lookups_over

end StackAccept
