import IpLayer.Top.PutOff
import StackProofs.Top.Glue.PollIpNoWait
import StackProofs.Top.Glue.PollIpWantReadback
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeSetGateway4Stages
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls

/-! # On bare IP nothing makes IP wait

Every call of IP but `deferred_for` keeps `IpNoWait`, and Link asks for that one on Ethernet alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerMoves IpLayerTop
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem _root_.IpLayerMoves.DeferralKept.no_wait {before after : StackIp R MB} (kept : DeferralKept before after) :
    IpKept IpNoWait before after := by
  rintro ⟨retry, deferred⟩
  rcases kept with ⟨deferred', retry'⟩ | ⟨deferred', retry'⟩
  · exact ⟨retry'.trans retry, deferred'.trans deferred⟩
  · exact ⟨retry', deferred'⟩

theorem noWaitKeeper : IpKeeper (IpNoWait (R := R) (MB := MB)) where
  arrive ran := (arrive_deferral StackDriven.ipMem_laws ran).no_wait
  unblocked ran := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) _ = _ at ran
    rw [IpEffect.ip_unblocked_effect] at ran
    cases Library.ok_inj ran
    exact fun _ => ⟨rfl, rfl⟩
  lower_progress ran := (ip_lower_progress_moves (now := 0#u64) (learns := False) ran).deferral.no_wait
  set_acquiring4 ran := (set_acquiring4_deferral ran).no_wait
  emit ran := (emit_deferral ran).no_wait
  unsent {_ _ now why} ran := (unsent_deferral (now := now) (why := why) ran).no_wait
  want ran := by
    obtain ⟨_, _, rfl⟩ := ip_want_wake_fields ran
    exact (host_deferral _).no_wait
  wrap ran := (wrap_deferral ran).no_wait
  prepare := IpNoWait.prepare
  expire ran := (ip_expire_moves StackDriven.ipMem_laws ran).deferral.no_wait
  path_too_big ran := (path_too_big_deferral ran).no_wait
  refused ran := (refused_deferral ran).no_wait
  release ran := (release_deferral ran).no_wait
  take_failed_v6 {ip _ _} ran := by
    cases (Library.ok_pair_inj (ran.symm.trans (IpEffect.ip_take_failed_v6_effect (ipMem R MB) ip))).2
    exact fun waits => ⟨waits.retry, waits.deferred⟩
  path_mtu_clock _ := (host_deferral _).no_wait

/-- Bare IP never puts a message off. -/
theorem bare_deferral_keeps (P : StackIp R MB → Prop) : DeferralKeeps .Ip P := fun other => absurd rfl other

theorem configure_no_wait : ConfigureKeepsIp R MB IpNoWait := by
  intro before after _ _ _ _ _ applied ran
  cases applied with
  | false => rw [(stack_configure_native_refused ran).1]; exact .refl _
  | true =>
    obtain ⟨stages⟩ := Stack_configure_native_stages ran
    rw [stages.returned_layers.2.1]
    obtain ⟨_, _, same⟩ := native_configured_readback
      (before := { before with ip := { before.ip with host := stages.routed } })
      (after := { before with ip := stages.configured }) stages.configureIp
    have configured : IpKept IpNoWait before.ip stages.configured := fun waits =>
      ⟨(congrArg (·.retry) same).trans waits.retry, (congrArg (·.deferred_at) same).trans waits.deferred⟩
    obtain ⟨gw⟩ := set_gateway4_stages stages.setGateway
    have gateway : IpKept IpNoWait stages.configured stages.gatewaySet := by
      rw [gw.shape]; exact (host_deferral _).no_wait
    have six := stages.configure6
    unfold Ip.configure6 at six
    obtain ⟨⟨_, _⟩, _, six⟩ := Library.bind_ok_inv six
    exact fun waits => (ip_apply6_moves six).moves.deferral.no_wait
      ⟨(gateway (configured waits)).retry, (gateway (configured waits)).deferred⟩

#print axioms noWaitKeeper
#print axioms configure_no_wait

end StackGlue.Poll
