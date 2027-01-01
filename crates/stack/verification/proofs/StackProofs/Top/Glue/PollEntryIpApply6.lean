import IpLayer.Top.Configure6.Answers
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import IpLayer.Lemmas.Reconfig.Inv
import IpLayer.Top.Routed.Paths6
import StackProofs.Top.Glue.PollEntryIpConfiguredState

/-! Native `Ip.apply6` for every configured IPv6 table of at most eight
valid entries, whether or not the addresses fit: `apply6` installs the assigned addresses,
the preferred before the deprecated, as many as there are places for
(`installedAssigned6`), keeps the owed messages that the returned host's own reading keeps,
with `any_ip` on or off, and leaves the multicast groups alone. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section TruncatedApply6

variable {im : IpMemory}

/-- Exact native IPv6 held-table capacity on `StackDriven.IpState`: the array of 4 places
bounded by `s.host.address_limits.2`. -/
def stackV6Cap (s : StackDriven.IpState im) : Nat :=
  min 4 s.host.address_limits.2.val

/-- Exact IPv6 CIDR list installed by native `Ip.apply6`: preferred assigned
addresses first, then deprecated assigned addresses, each in configured order,
truncated to `stackV6Cap s`. -/
def installedAssigned6 (s : StackDriven.IpState im) (six : Configured6) : List Cidr6 :=
  (assignedFrom six 0).take (stackV6Cap s)

theorem installedAssigned6_length_le_cap (s : StackDriven.IpState im) (six : Configured6) :
    (installedAssigned6 s six).length ≤ stackV6Cap s := by
  unfold installedAssigned6
  exact List.length_take_le _ _

theorem installedAssigned6_eq_assignedFrom {s : StackDriven.IpState im} {six : Configured6}
    (hFit : (assignedFrom six 0).length ≤ stackV6Cap s) :
    installedAssigned6 s six = assignedFrom six 0 :=
  List.take_of_length_le hFit

theorem mem_installedAssigned6 {s : StackDriven.IpState im} {six : Configured6} {e : Cidr6}
    (h : e ∈ installedAssigned6 s six) :
    e ∈ six.addresses.val.take six.len.val :=
  mem_assignedFrom (List.mem_of_mem_take h)

theorem installedAssigned6_nil_of_assignedFrom_nil {s : StackDriven.IpState im} {six : Configured6}
    (h : assignedFrom six 0 = []) : installedAssigned6 s six = [] := by
  simp [installedAssigned6, h]

/-- Postcondition of native `Ip.apply6` without `SixFitBounds`, recording the
exact preferred-then-deprecated held prefix `installedAssigned6 s s.host.six`,
the owed messages the returned host's reading keeps, with `any_ip` on or off, and
unchanged multicast membership tables. -/
structure Apply6StaticTruncPost
    (s : StackDriven.IpState im) (now : U64) (r6 : List routes.Route6)
    (fs : List StackBoundary.Frame) (s' : StackDriven.IpState im) : Prop where
  run : Ip.apply6 (ipMem im) s now = ok s'
  shape : s' = { s with host :=
    { s.host with
      v6 := s'.host.v6
      v6_len := s'.host.v6_len
      config := { s.host.config with gateway6 := gatewayOf s.host.six }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX
      icmp := s'.host.icmp
      six := { s.host.six with changes := s'.host.six.changes } } }
  addresses : ∃ s6',
    (ipMem im).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s'.host.v6 = ok s6' ∧
    s'.host.v6_len.val ≤ s6'.length ∧
    s'.host.v6_len.val = (installedAssigned6 s s.host.six).length ∧
    s6'.val.take s'.host.v6_len.val = installedAssigned6 s s.host.six
  count : s'.host.icmp.count = s.host.icmp.count
  most : s'.host.icmp.most = s.host.icmp.most
  size : s'.host.icmp.size = s.host.icmp.size
  owes : Owes (ipMem im) s'.host.icmp
    (recheckAll ((ipAdmissionView s'.host).recheck .V6 (core.cmp.impls.OrdU64.max now s.host.now)) fs)
  routes : triedRoutes6 s = r6

/-- `Apply6StaticTruncPost` keeps both IPv4 and IPv6 multicast membership tables
untouched. -/
theorem Apply6StaticTruncPost.groups_unchanged
    {s s' : StackDriven.IpState im} {now : U64} {r6 : List routes.Route6}
    {fs : List StackBoundary.Frame} (post : Apply6StaticTruncPost s now r6 fs s') :
    s'.host.groups4 = s.host.groups4 ∧ s'.host.groups4_len = s.host.groups4_len ∧
    s'.host.groups6 = s.host.groups6 ∧ s'.host.groups6_len = s.host.groups6_len := by
  have hS := post.shape
  exact ⟨by rw [hS], by rw [hS], by rw [hS], by rw [hS]⟩

/-- **Unconditional native `Ip.apply6` specification (zero `SixFitBounds`)**:
for every `s.host.six.len ≤ 8` and valid configured IPv6 entries, `Ip.apply6`
installs preferred assigned entries first, then deprecated assigned entries,
each in configured order, truncated at `min 4 s.host.address_limits.2`, and
keeps the owed messages that the returned host's own reading keeps. -/
theorem apply6_static_trunc_spec
    (s : StackDriven.IpState im) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (ipMem im))
    (hsmall : s.host.six.len.val ≤ 8)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : triedRoutes6 s = r6) (fs : List StackBoundary.Frame)
    (howed : Owes (ipMem im) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticTruncPost s now r6 fs s' := by
  obtain ⟨s', post⟩ := apply6_answers (ipMem im) hlaws s now hsmall (places := s.host.v6.to_slice) rfl
    (fun host => (ipAdmissionView host).recheck .V6 (core.cmp.impls.OrdU64.max now s.host.now))
    (fun host held _ read fits => IpAdmissionReads6.checks (view := ipAdmissionView host)
      ⟨rfl, rfl, ⟨held, read, fits, by
          obtain rfl : host.v6.to_slice = held := Result.ok_injective read
          simp [ipAdmissionView]⟩,
        ⟨host.routes6.to_slice, rfl, by simp [ipAdmissionView]⟩⟩ _)
    fs howed hcnt
  have four : s.host.v6.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
  rw [four] at post
  have taken : installedSix s.host.six (min 4 s.host.address_limits.2.val) = installedAssigned6 s s.host.six := by
    rw [installedSix, List.filter_eq_self (p := addsSix) |>.mpr fun e inside => decide_eq_true (hvalid e (mem_assignedFrom inside))]
    rfl
  obtain ⟨held, read, length, addresses⟩ := post.addresses
  rw [taken] at addresses
  have fits : s'.host.v6_len.val ≤ held.length := by rw [length]; exact post.room.trans (Nat.min_le_left _ _)
  have changes := congrArg (fun state : StackDriven.IpState im => state.host.six.changes) post.frame
  have networks : configuredCidrs s'.host.six = configuredCidrs s.host.six :=
    (congrArg (fun state : StackDriven.IpState im => configuredCidrs state.host.six) post.frame).trans rfl
  have duplicates : duplicateCidrs s'.host.six = duplicateCidrs s.host.six :=
    (congrArg (fun state : StackDriven.IpState im => duplicateCidrs state.host.six) post.frame).trans rfl
  have view : ipAdmissionView { s'.host with icmp := s.host.icmp, six := s.host.six } = ipAdmissionView s'.host := by
    simp only [ipAdmissionView, networks, duplicates]; rfl
  have owes := post.owes
  beta_reduce at owes
  rw [view] at owes
  exact ⟨s', {
    run := post.run
    shape := by rw [show s'.host.six.changes = _ from changes]; exact post.frame
    addresses := ⟨held, read, fits, by
      rw [← addresses, List.length_take]; exact (Nat.min_eq_left fits).symm, addresses⟩
    count := post.count, most := post.most, size := post.size, owes := owes, routes := hr6 }⟩

/-- Postcondition of `Ip.apply6` when every assigned address has a place. -/
structure Apply6StaticPost
    (s : StackDriven.IpState im) (now : U64) (r6 : List routes.Route6)
    (fs : List StackBoundary.Frame) (s' : StackDriven.IpState im) : Prop
    extends Apply6StaticTruncPost s now r6 fs s' where
  whole : installedAssigned6 s s.host.six = assignedFrom s.host.six 0

/-- `Ip.apply6` when the assigned addresses fit, even with five to eight configured. -/
theorem apply6_static_of_assigned_le
    (s : StackDriven.IpState im) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (ipMem im))
    (hsmall : s.host.six.len.val ≤ 8)
    (hFit : (assignedFrom s.host.six 0).length ≤ stackV6Cap s)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : triedRoutes6 s = r6) (fs : List StackBoundary.Frame)
    (howed : Owes (ipMem im) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticPost s now r6 fs s' := by
  obtain ⟨s', post⟩ := apply6_static_trunc_spec s now r6 hlaws hsmall hvalid hr6 fs howed hcnt
  exact ⟨s', post, installedAssigned6_eq_assignedFrom hFit⟩

end TruncatedApply6

#print axioms apply6_static_trunc_spec
#print axioms apply6_static_of_assigned_le

end StackGlue.Poll
