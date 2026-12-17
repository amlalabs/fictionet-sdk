import StackProofs.Top.Glue.PollEntryIpNativeCapApply6
import IpLayer.Effect.Address6Marks

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerSix IpLayerSend IpLayerQueue IpLayerWire
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- An explicitly given native Assigned input marks every matching configured
place. A newly marked place forces the actual apply6 operation, with its exact
capacity prefix and ICMP revalidation, for either value of the native MTU. -/
theorem native_address6_assigned_changes
    {R MB : Usize} (s : StackDriven.IpState R MB) (now : U64) (address : U128)
    (laws : MemLaws (ipMem R MB))
    (small : s.host.six.len.val ≤ 8)
    (valid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (unassigned : ∃ j, j < s.host.six.len.val ∧
      (s.host.six.addresses.val[j]?.map (·.address)) = some address ∧
      s.host.six.assigned.val[j]? = some false)
    (fs : List StackBoundary.Frame) (owed : Owes (ipMem R MB) s.host.icmp fs)
    (count : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ (assigned : Array Bool 8#usize) (after : StackDriven.IpState R MB),
      Ip.address6 (ipMem R MB) s now (.Assigned address) = ok after ∧
      (∀ j, assigned.val[j]? = if j < s.host.six.len.val ∧
        (s.host.six.addresses.val[j]?.map (·.address)) = some address then some true
        else s.host.six.assigned.val[j]?) ∧
      Apply6StaticTruncPost
        { s with host := { s.host with six := { s.host.six with assigned } } }
        now (liveRoutes6 s) fs after := by
  obtain ⟨assigned, changed, scan⟩ :=
    address6_loop0_ok address _ s.host.six false 0#usize small rfl
  have changedTrue : changed = true := by
    cases changed
    · exfalso
      obtain ⟨_, _, unchanged⟩ :=
        address6_loop0_unchanged address _ s.host.six false 0#usize small rfl _ _ _ _ _ _ _ scan
      obtain ⟨j, jLt, addressMatches, wasFalse⟩ := unassigned
      have addressBound : j < s.host.six.addresses.val.length := by
        rw [s.host.six.addresses.property]
        simpa using jLt.trans_le small
      have assignedBound : j < s.host.six.assigned.val.length := by
        rw [s.host.six.assigned.property]
        simpa using jLt.trans_le small
      rw [List.getElem?_eq_getElem addressBound] at addressMatches
      rw [List.getElem?_eq_getElem assignedBound] at wasFalse
      have wasTrue := unchanged j jLt (Nat.zero_le _) (Option.some.inj addressMatches)
      exact Bool.noConfusion (wasTrue.symm.trans (Option.some.inj wasFalse))
    · rfl
  obtain ⟨marks, _⟩ :=
    address6_loop0_marks address _ s.host.six false 0#usize small rfl _ _ _ _ _ _ _ _ scan
  let marked : StackDriven.IpState R MB :=
    { s with host := { s.host with six := { s.host.six with assigned } } }
  obtain ⟨after, post⟩ :=
    apply6_static_trunc_spec marked now (liveRoutes6 s) laws small valid rfl fs owed count
  refine ⟨assigned, after, ?_, ?_, post⟩
  · simp only [Ip.address6, scan, bind_ok, changedTrue]
    exact post.run
  · intro j
    simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.zero_le, true_and] using marks j

#print axioms native_address6_assigned_changes

end StackGlue.Poll
