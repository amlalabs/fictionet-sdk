import IpLayer.Top.PutOff
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls

/-! # On bare IP nothing makes IP wait

Every call of IP but `deferred_for` keeps `NoWait`, and Link asks for that one on Ethernet alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

theorem noWaitKeeper : IpKeeper (im := im) NoWait where
  arrive ran := arrive_no_wait StackDriven.ipMem_laws ran
  unblocked ran _ := unblocked_no_wait (mem := ipMem im) ran
  lower_progress ran := lower_progress_no_wait ran
  set_acquiring4 ran := set_acquiring4_no_wait ran
  emit ran := emit_no_wait ran
  unsent {_ _ now why} ran := unsent_no_wait (now := now) (why := why) ran
  want ran := want_no_wait ran
  wrap ran := wrap_no_wait ran
  inside _ := id
  prepare ran := prepare_no_wait StackDriven.ipMem_laws ran
  expire ran := expire_no_wait StackDriven.ipMem_laws ran
  path_too_big ran := path_too_big_no_wait ran
  refused ran := refused_no_wait ran
  release ran := release_no_wait ran
  take_failed_v6 ran := take_failed_v6_no_wait (mem := ipMem im) ran
  path_mtu_clock _ := id

/-- Bare IP never puts a message off. -/
theorem bare_deferral_keeps (P : StackIp im → Prop) : DeferralKeeps .Ip P := fun other => absurd rfl other

theorem configure_no_wait : ConfigureKeepsIp lm im NoWait := by
  intro before after _ _ _ _ _ applied ran
  cases applied with
  | false => rw [(stack_configure_native_refused ran).1]; exact .refl _
  | true =>
    obtain ⟨stages⟩ := Stack_configure_native_stages ran
    rw [stages.returned_layers.2.1]
    exact fun _ => configure6_no_wait stages.configure6
      (set_gateway4_no_wait stages.setGateway (configured_no_wait stages.configureIp))

#print axioms noWaitKeeper
#print axioms bare_deferral_keeps
#print axioms configure_no_wait

end StackGlue.Poll
