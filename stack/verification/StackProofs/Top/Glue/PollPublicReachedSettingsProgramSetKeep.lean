import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixArrive

/-! # No IP call the stack makes outside a group call and `set_any_ip` writes what the program set of IP

Each case reads it off `SameSixFit`, proved of the same call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What the program set of IP is `set`. -/
def ProgramSetIs (set : Std.Array U32 8#usize × Usize × Std.Array U128 8#usize × Usize × Bool)
    (ip : StackEffect.StackIp R MB) : Prop :=
  programSet ip.host = set

theorem SameSixFit.keeps_program_set {set} {a b : StackEffect.StackIp R MB}
    (same : SameSixFit a.host b.host) : IpKept (ProgramSetIs set) a b := fun held => same.2.2.2.trans held

/-- Every IP call outside a configuration leaves what the program set. -/
theorem programSetKeeper (set) : IpKeeper (ProgramSetIs (R := R) (MB := MB) set) where
  arrive ran := (ip_arrive_keeps_six_fit ran).keeps_program_set
  unblocked ran := (ip_unblocked_keeps_six_fit ran).keeps_program_set
  lower_progress ran := (ip_lower_progress_keeps_six_fit ran).keeps_program_set
  deferred_for ran := (ip_deferred_for_keeps_six_fit ran).keeps_program_set
  set_acquiring4 ran := (ip_set_acquiring4_keeps_six_fit ran).keeps_program_set
  emit ran := (ip_emit_keeps_six_fit ran).keeps_program_set
  unsent ran := (ip_unsent_keeps_six_fit ran).keeps_program_set
  want ran := (ip_want_keeps_six_fit ran).keeps_program_set
  wrap ran := (ip_wrap_keeps_six_fit ran).keeps_program_set
  prepare ran := (ip_prepare_keeps_six_fit ran).keeps_program_set
  path_too_big ran := (ip_path_too_big_keeps_six_fit ran).keeps_program_set
  expire ran := (ip_expire_keeps_six_fit ran).keeps_program_set
  refused ran := (ip_refused_keeps_six_fit ran).keeps_program_set
  release ran := (ip_release_keeps_six_fit ran).keeps_program_set
  take_failed_v6 ran := fun held => (congrArg programSet (ip_take_failed_v6_keeps_now ran) :).trans held
  path_mtu_clock ran := fun held => (host_path_mtu_clock_keeps_six_fit ran).2.2.2.trans held

#print axioms programSetKeeper

end StackGlue.Poll
