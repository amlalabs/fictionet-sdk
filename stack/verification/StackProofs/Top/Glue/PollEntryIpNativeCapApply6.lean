import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6

/-! Standalone native component witnesses of `Ip.apply6`: five configured IPv6 addresses
that fit, five that do not (the four places take the preferred before the deprecated, which
refutes `SixRel.held_assigned`), and one at a low MTU under a synthetic `Assigned` notice
(which refutes `RoutedConfigOk.mtu_ge` without its guard). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Standalone native component capacity witnesses -/

section StandaloneCapacityWitnesses

variable {R MB : Usize}

/-- Standalone native component witness (distinct from a link-reached execution):
with 5 configured IPv6 entries and at most 4 assigned, native `Ip.apply6`
installs every assigned entry without truncation even though `six.len = 5 > 4`. -/
theorem standalone_apply6_six_len_five_four_assigned_fits
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (ipMem R MB))
    (hLen5 : s.host.six.len = 5#usize)
    (hLim4 : 4 ≤ s.host.address_limits.2.val)
    (hAtMost4 : (assignedFrom s.host.six 0).length ≤ 4)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take 5,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : liveRoutes6 s = r6) (fs : List StackBoundary.Frame)
    (howed : Owes (ipMem R MB) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticPost s now r6 fs s' := by
  have hsmall : s.host.six.len.val ≤ 8 := by rw [hLen5]; decide
  have hCap : stackV6Cap s = 4 := by unfold stackV6Cap; omega
  exact apply6_static_of_assigned_le s now r6 hlaws hsmall (by rw [hCap]; exact hAtMost4)
    (by rw [hLen5]; exact hvalid) hr6 fs howed hcnt

/-- Standalone native component witness (distinct from a link-reached execution):
when 5 configured IPv6 entries are all marked assigned (e.g., 5 configured slots
holding preferred and deprecated entries), native `Ip.apply6` succeeds, installs
the exact preferred-then-deprecated 4-slot prefix `(assignedFrom s.host.six 0).take 4`,
and no `SixRel` (which demands untruncated `v.held = v.assigned`) can hold of the
post-state. -/
theorem standalone_apply6_five_assigned_truncates_and_refutes_sixRel
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (ipMem R MB))
    (hsmall : s.host.six.len.val ≤ 8)
    (hLim4 : 4 ≤ s.host.address_limits.2.val)
    (hFive : 5 ≤ (assignedFrom s.host.six 0).length)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : liveRoutes6 s = r6) (fs : List StackBoundary.Frame)
    (howed : Owes (ipMem R MB) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticTruncPost s now r6 fs s' ∧
      s'.host.v6_len.val = 4 ∧
      s'.host.v6.val.take 4 = (assignedFrom s.host.six 0).take 4 ∧
      s'.host.v6.val.take 4 ≠ assignedFrom s.host.six 0 ∧
      ¬ ∃ (v : Whole.Six), SixRel s'.host.six ⟨s'.host.v6.val.take 4, configuredCidrs s'.host.six⟩
          s'.host.config.gateway6 v := by
  obtain ⟨s', post⟩ := apply6_static_trunc_spec s now r6 hlaws hsmall hvalid hr6 fs howed hcnt
  have hCap : stackV6Cap s = 4 := by unfold stackV6Cap; omega
  obtain ⟨s6', hRef, _, hLenEq, hTake⟩ := post.addresses
  have hs6Eq : s6' = s'.host.v6.to_slice := Result.ok_injective hRef.symm
  subst hs6Eq
  have hInstLen : (installedAssigned6 s s.host.six).length = 4 := by
    unfold installedAssigned6; rw [hCap, List.length_take]; omega
  have hV6Len : s'.host.v6_len.val = 4 := hLenEq.trans hInstLen
  have hTake4 : s'.host.v6.val.take 4 = (assignedFrom s.host.six 0).take 4 := by
    have h1 : s'.host.v6.val.take s'.host.v6_len.val = installedAssigned6 s s.host.six := by
      simpa [Array.val_to_slice] using hTake
    rw [hV6Len, installedAssigned6, hCap] at h1
    exact h1
  have hNe : s'.host.v6.val.take 4 ≠ assignedFrom s.host.six 0 := by
    intro hEq
    have hL := congrArg List.length hEq
    rw [hTake4, List.length_take] at hL
    omega
  refine ⟨s', post, hV6Len, hTake4, hNe, ?_⟩
  rintro ⟨v, hSix⟩
  have hShape := post.shape
  have hSameAssigned : assignedFrom s'.host.six 0 = assignedFrom s.host.six 0 := by
    have h6 : s'.host.six = { s.host.six with changes := s'.host.six.changes } := by
      rw [hShape]
    rw [h6]; rfl
  have hAssEq : v.assigned = (assignedFrom s.host.six 0).map cidr6Of := by
    rw [← hSameAssigned]
    exact assigned_configuredOf s'.host.six v hSix.configured
  have hHeldEq := hSix.held
  rw [hSix.held_assigned, hAssEq] at hHeldEq
  have hLenCont := congrArg List.length hHeldEq
  simp only [List.length_map, hTake4, List.length_take] at hLenCont
  omega

/-- Standalone native component witness (distinct from a link-reached execution):
if a low-MTU IP state (`mtu < 1280`) holds a configured IPv6 address and is fed
a synthetic (link-unreachable) `Assigned` notice so that `assignedFrom six1 0`
becomes nonempty, native `Ip.apply6` installs at least one address into `v6`,
refuting the unguarded `RoutedConfigOk.mtu_ge` condition. -/
theorem standalone_apply6_low_mtu_synthetic_assigned_refutes_nativeConfigOk
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (ipMem R MB))
    (hsmall : s.host.six.len.val ≤ 8)
    (hLimPos : 1 ≤ s.host.address_limits.2.val)
    (hLow : s.host.config.mtu.val < 1280)
    (hNonEmpty : assignedFrom s.host.six 0 ≠ [])
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : liveRoutes6 s = r6) (fs : List StackBoundary.Frame)
    (howed : Owes (ipMem R MB) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticTruncPost s now r6 fs s' ∧
      1 ≤ s'.host.v6_len.val ∧
      ∀ e4 g4 g6, ¬ RoutedConfigOk s'.host.config e4 ⟨installedAssigned6 s s.host.six, configuredCidrs s.host.six⟩
          g4 g6 := by
  obtain ⟨s', post⟩ := apply6_static_trunc_spec s now r6 hlaws hsmall hvalid hr6 fs howed hcnt
  obtain ⟨_, _, _, hLenEq, _⟩ := post.addresses
  have hCapPos : 1 ≤ stackV6Cap s := by unfold stackV6Cap; omega
  have hAssPos : 1 ≤ (assignedFrom s.host.six 0).length := by
    cases hA : assignedFrom s.host.six 0 with
    | nil => exact absurd hA hNonEmpty
    | cons _ _ => simp
  have hInstPos : 1 ≤ (installedAssigned6 s s.host.six).length := by
    unfold installedAssigned6; rw [List.length_take]; omega
  have hInstNe : installedAssigned6 s s.host.six ≠ [] := by
    intro hNil; rw [hNil] at hInstPos; simp at hInstPos
  refine ⟨s', post, by omega, ?_⟩
  intro e4 g4 g6 hOk
  have hMtu := hOk.mtu_ge
  simp only [hInstNe, ↓reduceIte] at hMtu
  have hSameMtu : s'.host.config.mtu = s.host.config.mtu := by rw [post.shape]
  rw [hSameMtu] at hMtu
  omega

end StandaloneCapacityWitnesses

end StackGlue.Poll
