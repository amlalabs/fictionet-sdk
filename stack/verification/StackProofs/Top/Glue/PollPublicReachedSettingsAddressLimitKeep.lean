import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixArrive

/-! # No IP call writes the limits on addresses

Each case reads the limits off `SameSixRoom`, proved of the same call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP's own limits on IPv4 and IPv6 addresses. -/
def AddressLimits (limits : Usize × Usize) (ip : StackEffect.StackIp R MB) : Prop :=
  ip.host.address_limits = limits

theorem SameSixRoom.keeps_limits {limits : Usize × Usize} {a b : StackEffect.StackIp R MB}
    (same : SameSixRoom a.host b.host) : IpKept (AddressLimits limits) a b := fun held => same.2.1.trans held

/-- Every IP call outside a configuration leaves the limits. -/
theorem addressLimitsKeeper (limits : Usize × Usize) : IpKeeper (AddressLimits (R := R) (MB := MB) limits) where
  arrive ran := (ip_arrive_keeps_six_fit ran).room.keeps_limits
  unblocked ran := (ip_unblocked_keeps_six_fit ran).room.keeps_limits
  lower_progress ran := (ip_lower_progress_keeps_six_fit ran).room.keeps_limits
  deferred_for ran := (ip_deferred_for_keeps_six_fit ran).room.keeps_limits
  set_acquiring4 ran := (ip_set_acquiring4_keeps_six_fit ran).room.keeps_limits
  emit ran := (ip_emit_keeps_six_fit ran).room.keeps_limits
  unsent ran := (ip_unsent_keeps_six_fit ran).room.keeps_limits
  want ran := (ip_want_keeps_six_fit ran).room.keeps_limits
  wrap ran := (ip_wrap_keeps_six_fit ran).room.keeps_limits
  prepare ran := (ip_prepare_keeps_six_fit ran).room.keeps_limits
  path_too_big ran := (ip_path_too_big_keeps_six_fit ran).room.keeps_limits
  refused ran := (ip_refused_keeps_six_room ran).keeps_limits
  release ran := (ip_release_keeps_six_room ran).keeps_limits
  take_failed_v6 ran := fun held => (congrArg Host.address_limits (ip_take_failed_v6_keeps_now ran)).trans held
  path_mtu_clock ran := fun held => (host_path_mtu_clock_keeps_six_fit ran).2.1.trans held

#print axioms addressLimitsKeeper

end StackGlue.Poll
