import StackProofs.Top.Glue.PollNativeSixFitOps
import IpLayer.Top.Multicast.JoinGroup6
import FictionetStack

/-! # The group calls and `set_any_ip` leave IP's limits on addresses -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize}

private theorem emit_igmp_report_limits {host host' : StackIpHost R MB} {group answer}
    (ran : Host.emit_igmp_report (ipMem R MB) host group = ok (answer, host')) :
    host'.address_limits = host.address_limits := by
  unfold Host.emit_igmp_report at ran
  iterate 1 pop ran
  obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).2; rfl
  | some _ =>
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    cases o with
    | none => cases (Library.ok_pair_inj ran).2; rfl
    | some _ =>
      simp only [Std.uncurry_apply_pair] at ran
      pop ran; pop ran
      cases (Library.ok_pair_inj ran).2; rfl

private theorem emit_igmp_leave_limits {host host' : StackIpHost R MB} {group answer}
    (ran : Host.emit_igmp_leave (ipMem R MB) host group = ok (answer, host')) :
    host'.address_limits = host.address_limits := by
  unfold Host.emit_igmp_leave at ran
  iterate 1 pop ran
  obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).2; rfl
  | some _ =>
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    cases o with
    | none => cases (Library.ok_pair_inj ran).2; rfl
    | some _ =>
      simp only [Std.uncurry_apply_pair] at ran
      pop ran; pop ran
      cases (Library.ok_pair_inj ran).2; rfl

private theorem emit_mld_report_limits {host host' : StackIpHost R MB} {group join answer}
    (ran : Host.emit_mld_report (ipMem R MB) host group join = ok (answer, host')) :
    host'.address_limits = host.address_limits := by
  unfold Host.emit_mld_report at ran
  iterate 2 pop ran
  obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).2; rfl
  | some _ =>
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    cases o with
    | none => cases (Library.ok_pair_inj ran).2; rfl
    | some _ =>
      simp only [Std.uncurry_apply_pair] at ran
      pop ran; pop ran
      cases (Library.ok_pair_inj ran).2; rfl

theorem stack_join_group4_keeps_address_limits {before after : Stack R MB} {group answer}
    (ran : Stack.join_group4 before group = ok (answer, after)) :
    after.ip.host.address_limits = before.ip.host.address_limits := by
  unfold Stack.join_group4 at ran
  obtain ⟨⟨_, _⟩, changed, ran⟩ := Library.bind_ok_inv ran
  unfold Host.join_group4 at changed
  pop changed; pop changed
  cases (Library.ok_pair_inj changed).2
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    have kept := emit_igmp_report_limits told
    exact kept
  · cases (Library.ok_pair_inj ran).2; rfl

theorem stack_leave_group4_keeps_address_limits {before after : Stack R MB} {group answer}
    (ran : Stack.leave_group4 before group = ok (answer, after)) :
    after.ip.host.address_limits = before.ip.host.address_limits := by
  unfold Stack.leave_group4 at ran
  obtain ⟨⟨_, _⟩, changed, ran⟩ := Library.bind_ok_inv ran
  unfold Host.leave_group4 at changed
  pop changed; pop changed
  cases (Library.ok_pair_inj changed).2
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    have kept := emit_igmp_leave_limits told
    exact kept
  · cases (Library.ok_pair_inj ran).2; rfl

theorem stack_join_group6_keeps_address_limits {before after : Stack R MB} {group answer}
    (ran : Stack.join_group6 before group = ok (answer, after)) :
    after.ip.host.address_limits = before.ip.host.address_limits := by
  unfold Stack.join_group6 at ran
  obtain ⟨⟨_, _⟩, changed, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, rfl⟩ := (IpLayerMulticast.host_join_group6_run changed).others
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    have kept := emit_mld_report_limits told
    exact kept
  · cases (Library.ok_pair_inj ran).2; rfl

theorem stack_leave_group6_keeps_address_limits {before after : Stack R MB} {group answer}
    (ran : Stack.leave_group6 before group = ok (answer, after)) :
    after.ip.host.address_limits = before.ip.host.address_limits := by
  unfold Stack.leave_group6 at ran
  obtain ⟨⟨_, _⟩, changed, ran⟩ := Library.bind_ok_inv ran
  unfold Host.leave_group6 at changed
  pop changed; pop changed
  cases (Library.ok_pair_inj changed).2
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    have kept := emit_mld_report_limits told
    exact kept
  · cases (Library.ok_pair_inj ran).2; rfl

/-- `set_any_ip` writes the setting, and else leaves what `SameSixFit` compares. -/
theorem stack_set_any_ip_six_fit {before after : Stack R MB} {any_ip : Bool}
    (ran : Stack.set_any_ip before any_ip = ok after) :
    SameSixFit { before.ip.host with config := { before.ip.host.config with any_ip } } after.ip.host := by
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
  obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨host, four, passes⟩ := Library.bind_ok_inv passes
  obtain ⟨host1, six, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj passes
  have first := (native_revalidate_owed_keeps_six_fit
    (before := { before with ip := { before.ip with host :=
      { before.ip.host with config := { before.ip.host.config with any_ip } } } })
    (after := { before with ip := { before.ip with host } }) four)
  have second := (native_revalidate_owed_keeps_six_fit (before := { before with ip := { before.ip with host } })
    (after := { before with ip := { before.ip with host := host1 } }) six)
  unfold Stack.copied at ran
  iterate 8 pop ran
  cases Library.ok_inj ran
  exact SameSixFit.trans (h₂ := host) first second

theorem stack_set_any_ip_keeps_address_limits {before after : Stack R MB} {any_ip : Bool}
    (ran : Stack.set_any_ip before any_ip = ok after) :
    after.ip.host.address_limits = before.ip.host.address_limits :=
  (stack_set_any_ip_six_fit ran).2.1

#print axioms stack_join_group4_keeps_address_limits
#print axioms stack_leave_group4_keeps_address_limits
#print axioms stack_join_group6_keeps_address_limits
#print axioms stack_leave_group6_keeps_address_limits
#print axioms stack_set_any_ip_keeps_address_limits

end StackGlue.Poll
