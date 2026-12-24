import StackProofs.Acceptance.ProgramCall
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitGroups
import StackProofs.Top.Glue.PollPublicReachedSettingsGroupsKeep
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls
import StackProofs.Top.Glue.PollNetTraceLimitAfterWake
import StackProofs.Top.Glue.PollNetTraceLimitAfterLists
import StackProofs.Top.Glue.PollNetTraceLimitAfterHardware
import StackProofs.Top.Glue.PollNetTraceLimitAfterLearn

/-! # Every public call but the four group calls keeps what the reads of groups answer

`has_group4` and `has_group6` read the two tables of groups and their lengths. Only the joins and the leaves
write them: the polls keep them by the walk of every IP call the stack makes (`groupsKeeper`), the
settings by their own frames, and the other calls return the stack they were given.

Nothing here is a clause of #865. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

private theorem configure_keeps_groups {R MB : Usize} (tables) : ConfigureKeepsIp R MB (GroupsAre tables) :=
  fun _ _ _ _ _ _ _ _ ran held => (stack_configure_keeps_groups ran).trans held

/-- Two stacks with the same tables of groups answer the reads of groups alike. -/
theorem has_group_of_tables {R MB : Usize} {a b : Stack R MB} (same : groupTables a.ip.host = groupTables b.ip.host) :
    (∀ group, Stack.has_group4 a group = Stack.has_group4 b group) ∧
      ∀ group, Stack.has_group6 a group = Stack.has_group6 b group := by
  obtain ⟨groups4, same⟩ := Prod.mk.inj same
  obtain ⟨len4, same⟩ := Prod.mk.inj same
  obtain ⟨groups6, len6⟩ := Prod.mk.inj same
  constructor <;> intro group
  · unfold Stack.has_group4 fictionet_layer_ip.Host.has_group4
    rw [groups4, len4]
  · unfold Stack.has_group6 fictionet_layer_ip.Host.has_group6
    rw [groups6, len6]

variable {p : PublicProfile}

/-- **Every public call but the group calls leaves the tables of the groups joined.** -/
theorem PublicCall.keeps_group_tables {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) (other : ∀ change answer, shownBy call ≠ .group change answer) :
    groupTables after.ifaceState.stack.ip.host = groupTables before.ifaceState.stack.ip.host := by
  have keep := groupsKeeper (R := p.R) (MB := p.MB) (groupTables before.ifaceState.stack.ip.host)
  have configure := configure_keeps_groups (R := p.R) (MB := p.MB) (groupTables before.ifaceState.stack.ip.host)
  cases call
  case poll ran => exact poll_keeps_ip_property keep configure ran rfl
  case pollEgress ran => exact poll_egress_keeps_ip_property keep configure ran rfl
  case pollIngressSingle ran => exact poll_ingress_single_keeps_ip_property keep configure ran rfl
  case pollMaintenance ran => exact poll_maintenance_keeps_ip_property keep configure ran rfl
  case pollAt ran => exact congrArg (fun i : p.Iface => groupTables i.stack.ip.host) (PollAtRead.of_run ran).2
  case pollDelay ran => exact congrArg (fun i : p.Iface => groupTables i.stack.ip.host) (PollDelayRead.of_run ran).2
  case setIpAddrs ran =>
    rcases set_ip_addrs_made ran with ⟨-, -, same⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, configured, same⟩
    · rw [same]
    · have kept := configure.interface configured rfl
      rw [same]
      split <;> exact kept
  case setRoutes ran => exact congrArg (fun s : Stack p.R p.MB => groupTables s.ip.host) (set_routes_frame ran).1
  case setAnyIp ran => exact (stack_set_any_ip_keeps_six_fit ran).2.2.2
  case joinGroup4 => exact absurd rfl (other _ _)
  case joinGroup6 => exact absurd rfl (other _ _)
  case leaveGroup4 => exact absurd rfl (other _ _)
  case leaveGroup6 => exact absurd rfl (other _ _)
  case setReceiveLimit limit next ran =>
    have same : _ = next :=
      Library.ok_inj ((StackEffect.set_receive_limit_eq before.ifaceState.stack limit).symm.trans ran)
    exact (congrArg (fun s : Stack p.R p.MB => groupTables s.ip.host) same).symm
  case setReassemblyTimeout ran =>
    rcases StackEffect.set_reassembly_timeout_cases ran with ⟨-, -, same⟩ | ⟨-, -, same⟩
    · rw [same]; rfl
    · rw [same]
  case setHardwareAddr ran =>
    rcases stack_set_hardware_addr_moves reached ran with ⟨_, -, -, -, -, same, -⟩ | ⟨-, -, same, -⟩
    · have kept := congrArg (fun s : p.State => groupTables s.ifaceState.stack.ip.host) same
      exact kept
    · have kept := congrArg (fun s : p.State => groupTables s.ifaceState.stack.ip.host) same
      exact kept
  case learnNeighbour4 ran =>
    have kept := congrArg (fun s : Stack p.R p.MB => groupTables s.ip.host) (stack_learn_neighbour4_frame ran)
    exact kept
  all_goals rfl

/-- **Every public call but the group calls keeps what `has_group4` and `has_group6` answer.** -/
theorem PublicCall.keeps_groups {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) (other : ∀ change answer, shownBy call ≠ .group change answer) :
    (∀ group, Stack.has_group4 after.ifaceState.stack group = Stack.has_group4 before.ifaceState.stack group) ∧
      ∀ group, Stack.has_group6 after.ifaceState.stack group = Stack.has_group6 before.ifaceState.stack group :=
  has_group_of_tables (PublicCall.keeps_group_tables call reached other)

#print axioms PublicCall.keeps_groups

end StackAccept
