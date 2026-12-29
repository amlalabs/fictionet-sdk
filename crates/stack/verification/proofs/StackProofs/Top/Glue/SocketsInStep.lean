import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.Answers
import StackProofs.Effect.Sockets.UdpPullAll
import StackProofs.Top.Glue.PollConfigGenCount
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollPublicPollJoinTurnLimit
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.SocketSync
import StackProofs.Top.Glue.SocketUdpDrains

/-! # The sockets in step with the stack

`SocketsInStep a ss`: the sockets have the configuration the stack counted last. A sync brings it about, and only a
copy of the stack ends it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Kept (Answers)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Walks the body of a call: the sockets in everything it answers have the count `g`. A send of a frame gives
sockets back, and is walked by itself. -/
local syntax "each_answer " term:max : tactic

open iface.egress.InterfaceOf in
local macro_rules | `(tactic| each_answer $g) => `(tactic| repeat' first
  | ((with_reducible refine Answers.ok_of ?_); first | rfl | assumption)
  | ((with_reducible refine Answers.pair ?_); intro _ _ same; try subst same)
  | ((with_reducible refine Answers.bind (P := fun (r : Bool × stackOn! _ _ ×
        sockets.SocketSet _ _ _ _ _ _ _ _ _ _ _ _ × _) =>
        r.2.2.1.config_gen = $g) ?_ ?_)
     focus (first | unfold send_tcp_ip | unfold send_tcp_eth | unfold send_udp_ip | unfold send_udp_eth); each_answer $g; done
     intro _ _)
  | ((with_reducible refine Answers.bind (Answers.ran _) ?_); intro _ _)
  | split
  | dsimp only)

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

section Stack

/-- A frame leaves the count and whose turn the lookups have. -/
theorem deliver_frame_keeps_config_gen {im : IpMemory} {U : Type} (above : Upper U) {before out : stackOn! lm im}
    {u u' : U} {frame : Slice U8} (run : Stack.deliver_frame lm.mem im.mem above before u frame = ok (out, u')) :
    out.config_gen = before.config_gen ∧ out.lookups = before.lookups := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨arrival, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨mid, _⟩, finish, run⟩ := Library.bind_ok_inv run
  obtain ⟨last, deadline, run⟩ := Library.bind_ok_inv run
  rw [← (Library.ok_pair_inj run).1]
  have same_ : last.config_gen = mid.config_gen ∧ last.lookups = mid.lookups := by
    rw [StackEffect.sync_link_due_eq] at deadline
    split at deadline <;> cases Library.ok_inj deadline <;> exact ⟨rfl, rfl⟩
  rw [same_.1, same_.2]
  cases arrival with
  | Done =>
    unfold Stack.link_took at finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    cases Library.ok_inj finish; exact ⟨rfl, rfl⟩
  | Held => obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish; cases Library.ok_inj finish; exact ⟨rfl, rfl⟩
  | Refused => cases Library.ok_inj finish; exact ⟨rfl, rfl⟩
  | Up =>
    obtain ⟨⟨refused, _, _⟩, _, finish⟩ := Library.bind_ok_inv finish
    cases refused with
    | none => cases Library.ok_inj finish; exact ⟨rfl, rfl⟩
    | some =>
      unfold Stack.ip_refused at finish
      obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
      obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
      cases Library.ok_inj finish; exact ⟨rfl, rfl⟩

/-- `sync6` counts exactly where it says so. -/
theorem sync6_counts {a b : stackOn! lm im} {changed : Bool} (run : Stack.sync6 lm.mem im.mem a = ok (changed, b))
    (marked : StackConfigGenMarked a.config_gen) :
    StackConfigGenMarked b.config_gen ∧ (changed = false → b.config_gen = a.config_gen) := by
  unfold Stack.sync6 at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨marked, fun _ => rfl⟩
  · obtain ⟨_, copied, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨stack_copied_config_gen_marked copied, nofun⟩

private theorem set_acquiring4_frame {a b : stackOn! lm im} {active : Bool} (run : Stack.set_acquiring4 lm.mem im.mem a active = ok b) :
    ∃ ip, b = { a with ip } := by
  unfold Stack.set_acquiring4 at run
  split at run <;>
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    exact ⟨_, (Library.ok_inj run).symm⟩

theorem set_acquiring4_keeps_config_gen {a b : stackOn! lm im} {active : Bool}
    (run : Stack.set_acquiring4 lm.mem im.mem a active = ok b) : b.config_gen = a.config_gen := by
  obtain ⟨_, rfl⟩ := set_acquiring4_frame run
  rfl

theorem set_acquiring4_keeps_lookups {a b : stackOn! lm im} {active : Bool}
    (run : Stack.set_acquiring4 lm.mem im.mem a active = ok b) : b.lookups = a.lookups := by
  obtain ⟨_, rfl⟩ := set_acquiring4_frame run
  rfl

end Stack

section Sockets

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

theorem unblocked_keeps_config_gen (run : (socketUpper tcp udp).unblocked ss = ok after) :
    after.config_gen = ss.config_gen := by
  obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_unblocked_ran run
  rfl

theorem failed_v6_keeps_config_gen {now : U64} {hop : U128} (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) :
    after.config_gen = ss.config_gen := by
  obtain ⟨_, _, _, -, -, -, -, same⟩ := socket_failed_v6_eq run
  rw [same]

/-- What a frame hands to the sockets leaves the count. -/
theorem ReceiveUpperRun.keeps_config_gen (run : ReceiveUpperRun (socketUpper tcp udp) ss after) :
    after.config_gen = ss.config_gen := by
  induction run with
  | same => rfl
  | unblock run => exact unblocked_keeps_config_gen run
  | arrive run =>
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp _ _ _ = _ at run
    refine Answers.of_run (Q := fun r => r.2.config_gen = _) ?_ run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive sockets.upper.SocketSet.arrive_udp
      sockets.upper.SocketSet.arrive_udp_cold
    each_answer _
  | learn run =>
    change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp _ = _ at run
    refine Answers.of_run (Q := fun r => r.2.config_gen = _) ?_ run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
    each_answer _
  | trans _ _ first next => exact next.trans first

theorem pull_transports_keeps_config_gen {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp ss now = ok after) : after.config_gen = ss.config_gen := by
  obtain ⟨_, first, rest⟩ := StackEffect.socketSet_pull_transports_iff.mp run
  obtain ⟨_, _, _, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp first
  rcases rest with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem finish_egress_poll_keeps_config_gen {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) :
    after.config_gen = ss.config_gen := by
  refine Answers.of_run (Q := fun r => r.2.config_gen = _) ?_ run
  unfold sockets.upper.SocketSet.finish_egress_poll
  each_answer ss.config_gen

variable {driver : device.Device D} {isIp : Bool} {s s' : ifaceOn! lm im} {now : time.Instant} {dev dev' : D}
  {went : iface.Went}

theorem tcp_step_keeps_config_gen
    (run : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev ss = ok (went, s', dev', after)) :
    after.config_gen = ss.config_gen := by
  refine Answers.of_run (Q := fun r => r.2.2.2.config_gen = _) ?_ run
  unfold iface.egress.InterfaceOf.tcp_step
  each_answer ss.config_gen

theorem udp_step_keeps_config_gen
    (run : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev ss = ok (went, s', dev', after)) :
    after.config_gen = ss.config_gen := by
  refine Answers.of_run (Q := fun r => r.2.2.2.config_gen = _) ?_ run
  unfold iface.egress.InterfaceOf.udp_step
  each_answer ss.config_gen

/-- The sockets have the configuration of the stack. -/
structure SocketsInStep (a : stackOn! lm im) (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop where
  marked : StackConfigGenMarked a.config_gen
  has : facade.needs_config_sync ss.config_gen a.config_gen = ok false

theorem SocketsInStep.same {a b : stackOn! lm im} (held : SocketsInStep a ss) (stack : b.config_gen = a.config_gen)
    (sockets : after.config_gen = ss.config_gen) : SocketsInStep b after :=
  ⟨stack ▸ held.marked, by rw [stack, sockets]; exact held.has⟩

/-- Taking a marked count puts the sockets in step. -/
private theorem in_step_of_set {a : stackOn! lm im} {g : U64} {active : Bool} (marked : StackConfigGenMarked a.config_gen)
    (set : facade.aux_gen_set a.config_gen active = ok g) (same : after.config_gen = g) : SocketsInStep a after := by
  refine ⟨marked, ?_⟩
  rw [same, needs_config_sync_aux_gen_set _ _ _ set, mask_aux_eq_of_has_aux_false marked.2, bne_self_eq_false]

/-- A count that is the stack's own, with no flag. -/
theorem SocketsInStep.equal {a : stackOn! lm im} (marked : StackConfigGenMarked a.config_gen)
    (same : ss.config_gen = a.config_gen) : SocketsInStep a ss :=
  in_step_of_set marked (aux_gen_set_marked marked) same

/-- **A sync** puts the sockets in step. -/
theorem SocketsInStep.sync (marked : StackConfigGenMarked s.stack.config_gen)
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok after) : SocketsInStep s.stack after := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  exact in_step_of_set marked sync.keeps (unblocked_keeps_config_gen (tcp := tcp) (udp := udp) sync.unblocked)

/-- The flag the sockets keep beside the count is not read. -/
theorem SocketsInStep.refresh {a : stackOn! lm im} {active : Bool} (held : SocketsInStep a ss)
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp ss = ok (active, after)) : SocketsInStep a after := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  exact ⟨held.marked, needs_config_sync_of_count held.has (aux_gen_set_keeps_count set)⟩

end Sockets

#print axioms SocketsInStep.sync
#print axioms SocketsInStep.refresh

end StackGlue.Poll
