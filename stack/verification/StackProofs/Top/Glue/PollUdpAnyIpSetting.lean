import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateAnyIp

/-! # `set_any_ip` reaches the sockets only with the next synchronization

Today `set_any_ip` changes the stack's copy of the setting at once and UDP's
copy not at all: the stamp the sockets compare does not change, so no poll
synchronizes them (`set_any_ip_leaves_sockets`). UDP gets the setting with the
next synchronization, which an address change brings
(`set_any_ip_stack_copy`: that synchronization copies it from the stack).
Until then UDP may hold a source IP does not, or refuse one IP would take. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- On sockets in step with the interface, the synchronization after
`set_any_ip` alone does nothing: the very same sockets come back, so every
check UDP made and its copy of `any_ip` stay. -/
theorem set_any_ip_leaves_sockets (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {s : iface.InterfaceOf R MB} {after : Stack R MB}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {anyIp : Bool}
    (fresh : Stack.copied s.stack = ok s.stack)
    (inStep : facade.needs_config_sync ss.config_gen s.stack.config_gen = ok false)
    (ran : Stack.set_any_ip s.stack anyIp = ok after) :
    iface.InterfaceOf.sync_sockets tcp udp { s with stack := after } ss = ok ss := by
  have stamp := (stack_set_any_ip_keeps_stamp fresh ran).1
  unfold iface.InterfaceOf.sync_sockets Stack.impl.config_gen
  simp only [Std.bind_ok, stamp, inStep, Bool.false_eq_true, ↓reduceIte]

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
  unfold Stack.set_any_ip at ran
  obtain ⟨one, first, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨two, second, ran⟩ := Library.bind_ok_inv ran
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

#print axioms set_any_ip_leaves_sockets
#print axioms set_any_ip_stack_copy

end StackGlue.Poll
