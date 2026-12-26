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

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every path of a run ends in the fact, which `rfl` reads there. -/
local macro "each_end" run:ident : tactic => `(tactic| repeat first
  | (cases Library.ok_inj $run; rfl)
  | (obtain ⟨_, -, $run⟩ := Library.bind_ok_inv $run; try simp only [Std.uncurry_apply_pair] at $run:ident)
  | split at $run:ident)

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

section Stack

/-- A frame leaves the count and whose turn the lookups have. -/
theorem deliver_frame_keeps_config_gen {R MB : Usize} {U : Type} (above : Upper U) {before out : Stack R MB}
    {u u' : U} {frame : Slice U8} (run : Stack.deliver_frame above before u frame = ok (out, u')) :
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
theorem sync6_counts {a b : Stack R MB} {changed : Bool} (run : Stack.sync6 a = ok (changed, b))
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

theorem set_acquiring4_keeps_config_gen {a b : Stack R MB} {active : Bool} (run : Stack.set_acquiring4 a active = ok b) :
    b.config_gen = a.config_gen := by
  unfold Stack.set_acquiring4 at run
  each_end run

end Stack

section Sockets

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : Socks}

theorem unblocked_keeps_config_gen (run : (socketUpper tcp udp).unblocked ss = ok after) :
    after.config_gen = ss.config_gen := by
  obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_unblocked_ran run
  rfl

theorem failed_v6_keeps_config_gen {now hop : U64} (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) :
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
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
    each_end run
  | learn run =>
    change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp _ = _ at run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
    each_end run
  | trans _ _ first next => exact next.trans first

theorem pull_transports_keeps_config_gen {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp ss now = ok after) : after.config_gen = ss.config_gen := by
  unfold sockets.upper.SocketSet.pull_transports at run
  each_end run

theorem finish_egress_poll_keeps_config_gen {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) :
    after.config_gen = ss.config_gen := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  each_end run

variable {driver : device.Device D} {isIp : Bool} {s s' : iface.InterfaceOf R MB} {now : time.Instant} {dev dev' : D}
  {went : iface.Went}

theorem tcp_step_keeps_config_gen
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev ss = ok (went, s', dev', after)) :
    after.config_gen = ss.config_gen := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  each_end run

theorem udp_step_keeps_config_gen
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev ss = ok (went, s', dev', after)) :
    after.config_gen = ss.config_gen := by
  unfold iface.egress.InterfaceOf.udp_step at run
  each_end run

/-- The sockets have the configuration of the stack. -/
structure SocketsInStep (a : Stack R MB) (ss : Socks) : Prop where
  marked : StackConfigGenMarked a.config_gen
  has : facade.needs_config_sync ss.config_gen a.config_gen = ok false

theorem SocketsInStep.same {a b : Stack R MB} (held : SocketsInStep a ss) (stack : b.config_gen = a.config_gen)
    (sockets : after.config_gen = ss.config_gen) : SocketsInStep b after :=
  ⟨stack ▸ held.marked, by rw [stack, sockets]; exact held.has⟩

/-- Taking a marked count puts the sockets in step. -/
private theorem in_step_of_set {a : Stack R MB} {g : U64} {active : Bool} (marked : StackConfigGenMarked a.config_gen)
    (set : facade.aux_gen_set a.config_gen active = ok g) (same : after.config_gen = g) : SocketsInStep a after := by
  refine ⟨marked, ?_⟩
  rw [same, needs_config_sync_aux_gen_set _ _ _ set, mask_aux_eq_of_has_aux_false marked.2, bne_self_eq_false]

/-- A count that is the stack's own, with no flag. -/
theorem SocketsInStep.equal {a : Stack R MB} (marked : StackConfigGenMarked a.config_gen)
    (same : ss.config_gen = a.config_gen) : SocketsInStep a ss :=
  in_step_of_set marked (aux_gen_set_marked marked) same

/-- **A sync** puts the sockets in step. -/
theorem SocketsInStep.sync (marked : StackConfigGenMarked s.stack.config_gen)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok after) : SocketsInStep s.stack after := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  exact in_step_of_set marked sync.keeps (unblocked_keeps_config_gen (tcp := tcp) (udp := udp) sync.unblocked)

/-- The flag the sockets keep beside the count is not read. -/
theorem SocketsInStep.refresh {a : Stack R MB} {active : Bool} (held : SocketsInStep a ss)
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp ss = ok (active, after)) : SocketsInStep a after := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  refine ⟨held.marked, ?_⟩
  have count := aux_gen_set_keeps_count set
  have has := held.has
  unfold facade.needs_config_sync at has ⊢
  simp only [aux_gen_bit_ok, Std.bind_ok, lift] at has ⊢
  rw [count]
  exact has

end Sockets

#print axioms SocketsInStep.sync
#print axioms SocketsInStep.refresh

end StackGlue.Poll
