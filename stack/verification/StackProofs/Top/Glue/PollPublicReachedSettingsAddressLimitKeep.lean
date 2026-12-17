import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixArrive

/-! # No IP call writes the limits on addresses

Each case reads the limits off `SameSixFit`, proved of the same call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP's own limits on IPv4 and IPv6 addresses. -/
def AddressLimits (limits : Usize × Usize) (ip : StackEffect.StackIp R MB) : Prop :=
  ip.host.address_limits = limits

theorem SameSixFit.keeps_limits {limits : Usize × Usize} {a b : StackEffect.StackIp R MB}
    (same : SameSixFit a.host b.host) : IpKept (AddressLimits limits) a b := fun held => same.2.1.trans held

private theorem deferred_for_limits {limits : Usize × Usize} {s s' : StackEffect.StackIp R MB} {now : U64}
    {retry : layer.Retry}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) s now retry = ok s') : IpKept (AddressLimits limits) s s' := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at ran
  obtain ⟨_, deferred, ran⟩ := Library.bind_ok_inv ran
  have first : IpKept (AddressLimits limits) s _ := (ip_deferred_keeps_six_fit deferred).keeps_limits
  obtain ⟨o, -, ran⟩ := Library.bind_ok_inv ran
  cases o <;> (cases Library.ok_inj ran; exact first)

/-- Every IP call outside a configuration leaves the limits. -/
theorem addressLimitsKeeper (limits : Usize × Usize) : IpKeeper (AddressLimits (R := R) (MB := MB) limits) where
  arrive ran := (ip_arrive_keeps_six_fit ran).keeps_limits
  unblocked ran := (ip_unblocked_keeps_six_fit ran).keeps_limits
  lower_progress ran := (ip_lower_progress_keeps_six_fit ran).keeps_limits
  deferred_for ran := deferred_for_limits ran
  set_acquiring4 ran := (ip_set_acquiring4_keeps_six_fit ran).keeps_limits
  emit ran := (ip_emit_keeps_six_fit ran).keeps_limits
  unsent ran := (ip_unsent_keeps_six_fit ran).keeps_limits
  want ran := (ip_want_keeps_six_fit ran).keeps_limits
  wrap ran := (ip_wrap_keeps_six_fit ran).keeps_limits
  prepare ran := (ip_prepare_keeps_six_fit ran).keeps_limits
  path_too_big ran := (ip_path_too_big_keeps_six_fit ran).keeps_limits
  refused ran := (ip_refused_keeps_six_fit ran).keeps_limits
  release ran := (ip_release_keeps_six_fit ran).keeps_limits
  take_failed_v6 ran := fun held => (congrArg Host.address_limits (ip_take_failed_v6_keeps_now ran)).trans held
  path_mtu_clock ran := fun held => (host_path_mtu_clock_keeps_six_fit ran).2.1.trans held

#print axioms addressLimitsKeeper

end StackGlue.Poll
