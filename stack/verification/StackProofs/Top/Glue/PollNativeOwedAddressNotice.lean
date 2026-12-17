import StackProofs.Effect.Stack.DrainNotice
import StackProofs.Effect.Tx.Memory
import FictionetLayerIp.Groups.Ip_address6_loop0

/-! Exact native address-notice stages before an optional IPv6 owed recheck. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_packets
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The fields returned by the translated address update loops. -/
def nativeAddressScanFields (six : Configured6) (changed : Bool) :=
  (six.addresses, six.len, six.assigned, six.deprecated, six.gateway, six.router, six.changes, changed)

/-- The actual address update loop, including a deprecation or preference
update, determines the staged fields and whether IP applies them. -/
inductive NativeOwedAddressScan (before staged : Configured6) (changed : Bool) : AddressReport → Prop where
  | assigned (address : U128)
      (run : Ip.address6_loop0 address before false 0#usize = ok (nativeAddressScanFields staged changed)) :
      NativeOwedAddressScan before staged changed (.Assigned address)
  | duplicate (address : U128) (disabled : Bool)
      (run : Ip.address6_loop1 address before false 0#usize = ok (nativeAddressScanFields staged changed)) :
      NativeOwedAddressScan before staged changed (.Duplicate address disabled)
  | invalid (address : U128)
      (run : Ip.address6_loop2 address before false 0#usize = ok (nativeAddressScanFields staged changed)) :
      NativeOwedAddressScan before staged changed (.Invalid address)
  | deprecated (address : U128)
      (run : Ip.deprecate6_loop address true before false 0#usize = ok (nativeAddressScanFields staged changed)) :
      NativeOwedAddressScan before staged changed (.Deprecated address)
  | preferred (address : U128)
      (run : Ip.deprecate6_loop address false before false 0#usize = ok (nativeAddressScanFields staged changed)) :
      NativeOwedAddressScan before staged changed (.Preferred address)

/-- The pre-apply state replaces only the configured IPv6 record. A quiet
return keeps the same physical owed ring. -/
inductive NativeOwedAddressApply (before after : StackIp R MB) (now : U64) (six : Configured6) : Bool → Prop where
  | quiet (returned : after = { before with host := { before.host with six } }) :
      NativeOwedAddressApply before after now six false
  | apply6 (run : Ip.apply6 (ipMem R MB) { before with host := { before.host with six } } now = ok after) :
      NativeOwedAddressApply before after now six true

theorem NativeOwedAddressApply.quiet_ring {before after : StackIp R MB} {now : U64} {six : Configured6}
    (quiet : NativeOwedAddressApply before after now six false) :
    after.host.icmp = before.host.icmp := by
  cases quiet with
  | quiet returned => rw [returned]

private theorem nativeAddressApplyBranches {before after : StackIp R MB} {now : U64} {six : Configured6}
    {changed : Bool}
    (run : (if changed then Ip.apply6 (ipMem R MB) { before with host := { before.host with six } } now
      else ok { before with host := { before.host with six } }) = ok after) :
    NativeOwedAddressApply before after now six changed := by
  cases changed with
  | false => exact .quiet (Library.ok_inj run).symm
  | true => exact .apply6 run

private theorem nativeDeprecateStages {before after : StackIp R MB} {now : U64}
    {address : U128} {deprecated : Bool}
    (run : Ip.deprecate6 (ipMem R MB) before now address deprecated = ok after) :
    ∃ six changed,
      Ip.deprecate6_loop address deprecated before.host.six false 0#usize =
        ok (nativeAddressScanFields six changed) ∧ NativeOwedAddressApply before after now six changed := by
  unfold Ip.deprecate6 at run
  obtain ⟨⟨addresses, len, assigned, dep, gw, router, generation, changed⟩, scan, run⟩ :=
    Library.bind_ok_inv run
  exact ⟨⟨addresses, len, assigned, dep, gw, router, generation⟩, changed, scan, nativeAddressApplyBranches run⟩

/-- Invert the literal address callback, without any premises on the
configured addresses, the routing table, or the owed ring. -/
theorem native_ip_address6_stages {before after : StackIp R MB} {now : U64} {report : AddressReport}
    (run : Ip.address6 (ipMem R MB) before now report = ok after) :
    ∃ six changed, NativeOwedAddressScan before.host.six six changed report ∧
      NativeOwedAddressApply before after now six changed := by
  unfold Ip.address6 at run
  cases report with
  | Assigned address =>
    obtain ⟨⟨addresses, len, assigned, dep, gw, router, generation, changed⟩, scan, run⟩ :=
      Library.bind_ok_inv run
    exact ⟨⟨addresses, len, assigned, dep, gw, router, generation⟩, changed,
      .assigned address scan, nativeAddressApplyBranches run⟩
  | Duplicate address disabled =>
    obtain ⟨⟨addresses, len, assigned, dep, gw, router, generation, changed⟩, scan, run⟩ :=
      Library.bind_ok_inv run
    exact ⟨⟨addresses, len, assigned, dep, gw, router, generation⟩, changed,
      .duplicate address disabled scan, nativeAddressApplyBranches run⟩
  | Invalid address =>
    obtain ⟨⟨addresses, len, assigned, dep, gw, router, generation, changed⟩, scan, run⟩ :=
      Library.bind_ok_inv run
    exact ⟨⟨addresses, len, assigned, dep, gw, router, generation⟩, changed, .invalid address scan,
      nativeAddressApplyBranches run⟩
  | Deprecated address =>
    obtain ⟨six, changed, scan, staged⟩ := nativeDeprecateStages run
    exact ⟨six, changed, .deprecated address scan, staged⟩
  | Preferred address =>
    obtain ⟨six, changed, scan, staged⟩ := nativeDeprecateStages run
    exact ⟨six, changed, .preferred address scan, staged⟩

/-- Delivering an address notice preserves the post-callback host across
the actual lower-progress call. The recheck, if entered, is the one from
this same native address callback. -/
theorem native_link_address_notice {before delivered : StackIp R MB} {now : U64}
    {report : AddressReport} {taken : Bool}
    (run : deliver_link_up_notice before now (.Address report) = ok (taken, delivered)) :
    taken = true ∧ ∃ addressed six changed,
      Ip.address6 (ipMem R MB) before (Machines.callNow now) report = ok addressed ∧
      NativeOwedAddressScan before.host.six six changed report ∧
      NativeOwedAddressApply before addressed (Machines.callNow now) six changed ∧
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (ipMem R MB) addressed = ok delivered ∧
      delivered.host = addressed.host ∧ delivered.reasm = addressed.reasm := by
  rw [StackDifftest.deliver_address_eq] at run
  obtain ⟨addressed, reported, run⟩ := Library.bind_ok_inv run
  obtain ⟨after, progress, run⟩ := Library.bind_ok_inv run
  obtain ⟨answer, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨six, changed, scan, applied⟩ := native_ip_address6_stages reported
  obtain ⟨framed, frame, host, reasm⟩ := StackDifftest.lower_progress_frame addressed
  cases Library.ok_inj (progress.symm.trans frame)
  exact ⟨answer.symm, addressed, six, changed, reported, scan, applied, progress, host, reasm⟩

#print axioms NativeOwedAddressApply.quiet_ring
#print axioms native_ip_address6_stages
#print axioms native_link_address_notice

end StackGlue.Poll
