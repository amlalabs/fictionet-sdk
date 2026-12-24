import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixArrive

/-! # No IP call the stack makes outside a group call writes the groups the host joined

Each case reads the tables off `SameSixFit`, proved of the same call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The tables of the groups joined, with their lengths, are `tables`. -/
def GroupsAre (tables : Std.Array U32 8#usize × Usize × Std.Array U128 8#usize × Usize)
    (ip : StackEffect.StackIp R MB) : Prop :=
  groupTables ip.host = tables

theorem SameSixFit.keeps_groups {tables} {a b : StackEffect.StackIp R MB}
    (same : SameSixFit a.host b.host) : IpKept (GroupsAre tables) a b := fun held => same.2.2.2.trans held

/-- Every IP call outside a configuration leaves the groups. -/
theorem groupsKeeper (tables) : IpKeeper (GroupsAre (R := R) (MB := MB) tables) where
  arrive ran := (ip_arrive_keeps_six_fit ran).keeps_groups
  unblocked ran := (ip_unblocked_keeps_six_fit ran).keeps_groups
  lower_progress ran := (ip_lower_progress_keeps_six_fit ran).keeps_groups
  deferred_for ran := (ip_deferred_for_keeps_six_fit ran).keeps_groups
  set_acquiring4 ran := (ip_set_acquiring4_keeps_six_fit ran).keeps_groups
  emit ran := (ip_emit_keeps_six_fit ran).keeps_groups
  unsent ran := (ip_unsent_keeps_six_fit ran).keeps_groups
  want ran := (ip_want_keeps_six_fit ran).keeps_groups
  wrap ran := (ip_wrap_keeps_six_fit ran).keeps_groups
  prepare ran := (ip_prepare_keeps_six_fit ran).keeps_groups
  path_too_big ran := (ip_path_too_big_keeps_six_fit ran).keeps_groups
  refused ran := (ip_refused_keeps_six_fit ran).keeps_groups
  release ran := (ip_release_keeps_six_fit ran).keeps_groups
  take_failed_v6 ran := fun held => (congrArg groupTables (ip_take_failed_v6_keeps_now ran) :).trans held
  path_mtu_clock ran := fun held => (host_path_mtu_clock_keeps_six_fit ran).2.2.2.trans held

#print axioms groupsKeeper

end StackGlue.Poll
