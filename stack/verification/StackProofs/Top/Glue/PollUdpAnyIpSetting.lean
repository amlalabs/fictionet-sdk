import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import FictionetStack.Groups.Stack_set_any_ip
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollConfigGenCount

/-! # `set_any_ip` reaches UDP with the next synchronization

`set_any_ip` changes the stack's copy of the setting at once and counts that copy, so
sockets in step with the stack are out of step after it (`set_any_ip_needs_sync`). The
next poll synchronizes them and UDP takes the setting from the stack's copy
(`set_any_ip_stack_copy`). -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Sockets in step with the stack need a synchronization after `set_any_ip`,
whatever the setting was before. -/
theorem set_any_ip_needs_sync {before after : Stack R MB} {ssGen : U64} {anyIp : Bool}
    (inStep : facade.needs_config_sync ssGen before.config_gen = ok false)
    (ran : Stack.set_any_ip before anyIp = ok after) :
    facade.needs_config_sync ssGen after.config_gen = ok true := by
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
  obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
  obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj passes
  have changed := stack_copied_config_gen_changes ran
  exact needs_config_sync_of_changed inStep changed

/-- The stack's own copy has the new setting after `set_any_ip`, and its
addresses are still ones UDP can have. The next synchronization installs this
copy in UDP. -/
theorem set_any_ip_stack_copy {before after : Stack R MB} {anyIp : Bool}
    (v4 : ∀ i (_ : i < before.ip.host.v4_len.val) (inside : i < before.ip.host.v4.val.length),
      i < 4 → (before.ip.host.v4.val[i]'inside).address ≠ 0#u32 ∧
        fictionet_layer_udp.group4 (before.ip.host.v4.val[i]'inside).address = ok false)
    (v6 : ∀ i (_ : i < before.ip.host.v6_len.val) (inside : i < before.ip.host.v6.val.length),
      i < 4 → fictionet_layer_udp.group6 (before.ip.host.v6.val[i]'inside).address = ok false)
    (ran : Stack.set_any_ip before anyIp = ok after) :
    StackUdpSourcesValid after ∧ (addressListsOf after.addresses).any_ip = anyIp := by
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
  obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨one, first, passes⟩ := Library.bind_ok_inv passes
  obtain ⟨two, second, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj passes
  have a := native_revalidate_owed_host_frame
    (before := { before with ip := { before.ip with host :=
      { before.ip.host with config := { before.ip.host.config with any_ip := anyIp } } } })
    (after := { before with ip := { before.ip with host := one } }) first
  have b := native_revalidate_owed_host_frame (before := { before with ip := { before.ip with host := one } })
    (after := { before with ip := { before.ip with host := two } }) second
  dsimp only at a b
  have host : two = { before.ip.host with
      icmp := two.icmp, config := { before.ip.host.config with any_ip := anyIp } } := by
    rw [b, a]
  have same4 : two.v4 = before.ip.host.v4 := by rw [host]
  have same6 : two.v6 = before.ip.host.v6 := by rw [host]
  have len4 : two.v4_len = before.ip.host.v4_len := by rw [host]
  have len6 : two.v6_len = before.ip.host.v6_len := by rw [host]
  have setting : two.config.any_ip = anyIp := by rw [host]
  have read := stack_copied_udp_address_validity
    (st := { before with ip := { before.ip with host := two } }) (st' := after)
    (by simpa only [same4, len4] using v4) (by simpa only [same6, len6] using v6) ran
  exact ⟨read.1, read.2.trans setting⟩

#print axioms set_any_ip_needs_sync
#print axioms set_any_ip_stack_copy

end StackGlue.Poll
