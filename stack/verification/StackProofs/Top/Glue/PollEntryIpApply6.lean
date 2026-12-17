import StackProofs.Top.Glue.PollEntryIpConfiguredPaths6
import StackProofs.Top.Glue.PollEntryIpConfigureSix
import StackProofs.Top.Glue.PollNativeIpAdmissionPass
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import IpLayer.Lemmas.Reconfig.Inv

/-! Native `Host.hold6` and `Ip.apply6` for every configured IPv6 table of at most eight
valid entries, whether or not the addresses fit: `apply6` installs the assigned addresses,
the preferred before the deprecated, as many as there are places for
(`installedAssigned6`), keeps the owed messages that the returned host's own reading keeps,
with `any_ip` on or off, and leaves the multicast groups alone. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Native `Host.add6` full-table no-op and truncated `Host.hold6` -/

section TruncatedHold6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Truncated loop specification for `Host.hold6_loop`: for ANY `host.six.len ≤ 8`
and valid entries (no `SixFitBounds`), installs the prefix of
`holdFrom host.six dep at` that fits within `v6CapOf host s6`. -/
theorem hold6_loop_trunc_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem) (dep : Bool) :
    ∀ (fuel : Nat) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize) (s6 : Slice Cidr6),
      host.six.len.val ≤ 8 →
      host.six.len.val - «at».val = fuel →
      «at».val ≤ host.six.len.val →
      (∀ e ∈ host.six.addresses.val.take host.six.len.val, e.«prefix».val ≤ 128 ∧
        e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) →
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 →
      host.v6_len.val ≤ v6CapOf host s6 →
      ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6),
        Host.hold6_loop mem host dep «at» =
          Host.hold6_loop mem { host with v6 := v6', v6_len := n } dep host.six.len ∧
        mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧
        s6'.length = s6.length ∧
        n.val = host.v6_len.val + min (v6CapOf host s6 - host.v6_len.val) (holdFrom host.six dep «at».val).length ∧
        n.val ≤ v6CapOf host s6 ∧
        s6'.val.take n.val =
          s6.val.take host.v6_len.val ++
            (holdFrom host.six dep «at».val).take (v6CapOf host s6 - host.v6_len.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro host i s6 small rest hle valid hs6 hleCap
    have hi : i = host.six.len := by scalar_tac
    subst hi
    refine ⟨host.v6, host.v6_len, s6, rfl, hs6, rfl, ?_, hleCap, ?_⟩
    · rw [holdFrom_end _ _ _ (le_refl _)]; simp
    · rw [holdFrom_end _ _ _ (le_refl _)]; simp
  | succ fuel ih =>
    intro host i s6 small rest hle valid hs6 hleCap
    have hlt : i.val < host.six.len.val := by omega
    rw [Host.hold6_loop, ite_eq_left (by scalar_tac)]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec host.six.assigned i (by scalar_tac))
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Array.index_usize_spec host.six.deprecated i (by scalar_tac))
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec host.six.addresses i (by scalar_tac))
    have hA : host.six.addresses.val.length = 8 := host.six.addresses.property
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn : next.val = i.val + 1 := by scalar_tac
    rw [hb, bind_ok, hd, bind_ok]
    have hstep := holdFrom_step host.six dep i.val hlt small
    have hbe : (host.six.assigned.val[i.val]'(by have h8 := host.six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)) = b := by
      rw [hbv]
    have hde : (host.six.deprecated.val[i.val]'(by have h8 := host.six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)) = d := by
      rw [hdv]
    rw [hbe, hde] at hstep
    by_cases hcond : (b && decide (d = dep)) = true
    · simp only [hcond, ↓reduceIte] at hstep
      have hcvalid : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
          c.address.val ≠ 1 := by
        apply valid
        have m := List.getElem_mem (l := host.six.addresses.val.take host.six.len.val) (n := i.val)
          (by simp only [List.length_take]; omega)
        rw [List.getElem_take] at m; rw [hcv]; exact m
      have hce : (host.six.addresses.val[i.val]'(by have h8 := host.six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)) = c := by
        rw [hcv]
      rw [hce] at hstep
      by_cases hroom : host.v6_len.val < v6CapOf host s6
      · have hAr : host.v6_len.val < s6.length := lt_of_lt_of_le hroom (Nat.min_le_left _ _)
        have hLi : host.v6_len.val < host.address_limits.2.val := lt_of_lt_of_le hroom (Nat.min_le_right _ _)
        obtain ⟨v6a, na, s6a, hadd, hna, hs6a, hlena, htakea⟩ :=
          add6_adds mem hlaws host c hcvalid s6 hs6 hAr hLi
        simp only [hcond, ↓reduceIte, hc, bind_ok, hadd, hnext]
        have hCapEq : v6CapOf { host with v6 := v6a, v6_len := na } s6a = v6CapOf host s6 := by
          simp [v6CapOf, hlena]
        obtain ⟨v6', n, s6', run, r1, r2, r3, r3b, r4⟩ :=
          ih { host with v6 := v6a, v6_len := na } next s6a small
            (by change host.six.len.val - next.val = fuel; omega)
            (by change next.val ≤ host.six.len.val; omega)
            valid hs6a (by rw [hCapEq]; change na.val ≤ _; omega)
        refine ⟨v6', n, s6', ?_, r1, r2.trans hlena, ?_, ?_, ?_⟩
        · simp only [uncurry_apply_pair, bind_ok]; exact run
        · rw [r3, hCapEq, hstep, hn]
          change na.val + min (v6CapOf host s6 - na.val) (holdFrom host.six dep (i.val + 1)).length = _
          simp only [List.singleton_append, List.length_cons]
          omega
        · rw [← hCapEq]; exact r3b
        · rw [r4, hCapEq, hstep, hn]
          change s6a.val.take na.val ++ (holdFrom host.six dep (i.val + 1)).take (v6CapOf host s6 - na.val) = _
          rw [htakea]
          have hSub : v6CapOf host s6 - host.v6_len.val = (v6CapOf host s6 - na.val) + 1 := by omega
          rw [hSub, List.singleton_append, List.take_succ_cons, List.append_assoc, List.singleton_append]
      · have hFull : v6CapOf host s6 ≤ host.v6_len.val := Nat.le_of_not_lt hroom
        have hZero : v6CapOf host s6 - host.v6_len.val = 0 := by omega
        obtain ⟨v6a, hadd, hs6a⟩ := add6_full_noop mem hlaws host c hcvalid s6 hs6 hFull
        simp only [hcond, ↓reduceIte, hc, bind_ok, hadd, hnext]
        obtain ⟨v6', n, s6', run, r1, r2, r3, r3b, r4⟩ :=
          ih { host with v6 := v6a } next s6 small
            (by change host.six.len.val - next.val = fuel; omega)
            (by change next.val ≤ host.six.len.val; omega)
            valid hs6a hleCap
        refine ⟨v6', n, s6', ?_, r1, r2, ?_, r3b, ?_⟩
        · simp only [uncurry_apply_pair, bind_ok]; exact run
        · have r3' : n.val = host.v6_len.val + min (v6CapOf host s6 - host.v6_len.val)
              (holdFrom host.six dep next.val).length := r3
          rw [hZero] at r3' ⊢; simpa using r3'
        · have r4' : s6'.val.take n.val = s6.val.take host.v6_len.val ++
              (holdFrom host.six dep next.val).take (v6CapOf host s6 - host.v6_len.val) := r4
          rw [hZero] at r4' ⊢; simpa using r4'
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_ok, hnext]
      obtain ⟨v6', n, s6', run, r1, r2, r3, r3b, r4⟩ :=
        ih host next s6 small (by omega) (by omega) valid hs6 hleCap
      refine ⟨v6', n, s6', run, r1, r2, ?_, r3b, ?_⟩
      · rw [hstep, List.nil_append, ← hn]; exact r3
      · rw [hstep, List.nil_append, ← hn]; exact r4

/-- Unconditional truncated specification for `Host.hold6`: installs the exact
prefix of `holdFrom host.six dep 0` fitting within `v6CapOf host s6`, preserving
all other host fields (including `groups4`/`groups6` multicast memberships). -/
theorem hold6_trunc_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem) (dep : Bool) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (small : host.six.len.val ≤ 8)
    (valid : ∀ e ∈ host.six.addresses.val.take host.six.len.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hleCap : host.v6_len.val ≤ v6CapOf host s6) :
    ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6),
      Host.hold6 mem host dep = ok { host with v6 := v6', v6_len := n } ∧
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧
      s6'.length = s6.length ∧
      n.val = host.v6_len.val + min (v6CapOf host s6 - host.v6_len.val) (holdFrom host.six dep 0).length ∧
      n.val ≤ v6CapOf host s6 ∧
      s6'.val.take n.val =
        s6.val.take host.v6_len.val ++
          (holdFrom host.six dep 0).take (v6CapOf host s6 - host.v6_len.val) := by
  obtain ⟨v6', n, s6', loop, r1, r2, r3, r3b, r4⟩ :=
    hold6_loop_trunc_spec mem hlaws dep _ host 0#usize s6 small rfl (Nat.zero_le _) valid hs6 hleCap
  refine ⟨v6', n, s6', ?_, r1, r2, r3, r3b, r4⟩
  unfold Host.hold6
  rw [loop, Host.hold6_loop, ite_eq_right (by scalar_tac)]
  simp only [bind_ok]; rfl

end TruncatedHold6

/-! ## Section 2: Unconditional `Ip.apply6` specification (zero `SixFitBounds`) -/

section TruncatedApply6

variable {R MB : Usize}

/-- Exact native IPv6 held-table capacity on `StackDriven.IpState`: the 4-slot
`IpArena` array bounded by `s.host.address_limits.2`. -/
def stackV6Cap (s : StackDriven.IpState R MB) : Nat :=
  min 4 s.host.address_limits.2.val

/-- Exact IPv6 CIDR list installed by native `Ip.apply6`: preferred assigned
addresses first, then deprecated assigned addresses, each in configured order,
truncated to `stackV6Cap s`. -/
def installedAssigned6 (s : StackDriven.IpState R MB) (six : Configured6) : List Cidr6 :=
  (assignedFrom six 0).take (stackV6Cap s)

theorem installedAssigned6_length_le_cap (s : StackDriven.IpState R MB) (six : Configured6) :
    (installedAssigned6 s six).length ≤ stackV6Cap s := by
  unfold installedAssigned6
  exact List.length_take_le _ _

theorem installedAssigned6_length_le_four (s : StackDriven.IpState R MB) (six : Configured6) :
    (installedAssigned6 s six).length ≤ 4 :=
  (installedAssigned6_length_le_cap s six).trans (Nat.min_le_left _ _)

theorem installedAssigned6_eq_assignedFrom {s : StackDriven.IpState R MB} {six : Configured6}
    (hFit : (assignedFrom six 0).length ≤ stackV6Cap s) :
    installedAssigned6 s six = assignedFrom six 0 :=
  List.take_of_length_le hFit

theorem mem_installedAssigned6 {s : StackDriven.IpState R MB} {six : Configured6} {e : Cidr6}
    (h : e ∈ installedAssigned6 s six) :
    e ∈ six.addresses.val.take six.len.val :=
  mem_assignedFrom (List.mem_of_mem_take h)

theorem installedAssigned6_nil_of_assignedFrom_nil {s : StackDriven.IpState R MB} {six : Configured6}
    (h : assignedFrom six 0 = []) : installedAssigned6 s six = [] := by
  simp [installedAssigned6, h]

/-- Postcondition of native `Ip.apply6` without `SixFitBounds`, recording the
exact preferred-then-deprecated held prefix `installedAssigned6 s s.host.six`,
the owed messages the returned host's reading keeps, with `any_ip` on or off, and
unchanged multicast membership tables. -/
structure Apply6StaticTruncPost
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (fs : List StackBoundary.Frame) (s' : StackDriven.IpState R MB) : Prop where
  run : Ip.apply6 (ipMem R MB) s now = ok s'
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
    (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s'.host.v6 = ok s6' ∧
    s'.host.v6_len.val ≤ s6'.length ∧
    s'.host.v6_len.val = (installedAssigned6 s s.host.six).length ∧
    s6'.val.take s'.host.v6_len.val = installedAssigned6 s s.host.six
  count : s'.host.icmp.count = s.host.icmp.count
  size : s'.host.icmp.size = s.host.icmp.size
  owes : Owes (ipMem R MB) s'.host.icmp
    (fs.filterMap ((ipAdmissionView s'.host).recheck .V6 (core.cmp.impls.OrdU64.max now s.host.now)))
  routes : liveRoutes6 s = r6

/-- `Apply6StaticTruncPost` keeps both IPv4 and IPv6 multicast membership tables
untouched. -/
theorem Apply6StaticTruncPost.groups_unchanged
    {s s' : StackDriven.IpState R MB} {now : U64} {r6 : List routes.Route6}
    {fs : List StackBoundary.Frame} (post : Apply6StaticTruncPost s now r6 fs s') :
    s'.host.groups4 = s.host.groups4 ∧ s'.host.groups4_len = s.host.groups4_len ∧
    s'.host.groups6 = s.host.groups6 ∧ s'.host.groups6_len = s.host.groups6_len := by
  have hS := post.shape
  exact ⟨by rw [hS], by rw [hS], by rw [hS], by rw [hS]⟩

/-- The run of `Ip.apply6` up to its recheck: the host `held` with the addresses, router and
IPv6 next hop of the new table, and the owed messages of before. -/
private theorem apply6_held (s : StackDriven.IpState R MB) (now : U64)
    (hlaws : MemLaws (ipMem R MB)) (hsmall : s.host.six.len.val ≤ 8)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) :
    ∃ held : StackDifftest.StackHost R MB,
      held = { s.host with
        v6 := held.v6, v6_len := held.v6_len
        config := { s.host.config with gateway6 := gatewayOf s.host.six }
        last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX } ∧
      held.v6_len.val ≤ 4 ∧ held.v6_len.val = (installedAssigned6 s s.host.six).length ∧
      held.v6.val.take held.v6_len.val = installedAssigned6 s s.host.six ∧
      Ip.apply6 (ipMem R MB) s now = (do
        let rechecked ← if s.host.icmp.len != 0#usize then
          Host.revalidate_owed (ipMem R MB) held now .V6 else ok held
        ok { s with host := { rechecked with six := { rechecked.six with
          changes := core.num.U64.wrapping_add rechecked.six.changes 1#u64 } } }) := by
  let mem := ipMem R MB
  have hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s.host.v6.to_slice := rfl
  have hLen4 : s.host.v6.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
  have hCap0 : v6CapOf ({ s.host with v6_len := 0#usize }) s.host.v6.to_slice = stackV6Cap s := by
    simp [v6CapOf, stackV6Cap]
  obtain ⟨v6a, na, s6a, loopA, a1, a2, a3, a3b, a4⟩ := hold6_trunc_spec mem hlaws false
    ({ s.host with v6_len := 0#usize }) s.host.v6.to_slice hsmall hvalid hs6 (by show 0 ≤ _; exact Nat.zero_le _)
  dsimp only at a3 a3b a4
  rw [hCap0] at a3 a3b a4
  simp only [show ((0#usize : Usize).val) = 0 from rfl, Nat.zero_add, Nat.sub_zero,
    List.take_zero, List.nil_append] at a3 a4
  have hCapA : v6CapOf { s.host with v6 := v6a, v6_len := na } s6a = stackV6Cap s := by
    simp [v6CapOf, stackV6Cap, a2]
  obtain ⟨v6', n, s6', loopB, r1, r2b, r3b, r3c, r4b⟩ := hold6_trunc_spec mem hlaws true
    { s.host with v6 := v6a, v6_len := na } s6a hsmall hvalid a1 (by rw [hCapA]; exact a3b)
  dsimp only at r3b r3c r4b
  rw [hCapA] at r3b r3c r4b
  have r2 : s6'.length = 4 := r2b.trans (a2.trans hLen4)
  have r3 : n.val ≤ s6'.length := by
    rw [r2]
    exact r3c.trans (Nat.min_le_left _ _)
  have hTakeApp : (holdFrom s.host.six false 0).take (stackV6Cap s) ++
      (holdFrom s.host.six true 0).take (stackV6Cap s - na.val) =
      installedAssigned6 s s.host.six := by
    unfold installedAssigned6 assignedFrom
    rw [List.take_append, a3]
    have hSubEq : stackV6Cap s - min (stackV6Cap s) (holdFrom s.host.six false 0).length =
        stackV6Cap s - (holdFrom s.host.six false 0).length := by omega
    rw [hSubEq]
  have r4 : s6'.val.take n.val = installedAssigned6 s s.host.six := by
    rw [r4b, a4, hTakeApp]
  have rnLen : n.val = (installedAssigned6 s s.host.six).length := by
    have hEq := congrArg List.length r4
    rw [List.length_take, Nat.min_eq_left (by simpa [Slice.length] using r3)] at hEq
    exact hEq
  let hA :=
    { s.host with
      v6 := v6', v6_len := n
      config := { s.host.config with gateway6 := gatewayOf s.host.six }
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  have hgw : (if s.host.six.gateway != 0#u128 then ok s.host.six.gateway else ok s.host.six.router :
      Result U128) = ok (gatewayOf s.host.six) := by unfold gatewayOf; split <;> rfl
  have view : s6' = v6'.to_slice := Result.ok_injective r1.symm
  subst view
  refine ⟨hA, rfl, r3.trans r2.le, rnLen, by simpa [Array.val_to_slice] using r4, ?_⟩
  unfold Ip.apply6; rw [loopA, bind_ok, loopB, bind_ok]
  by_cases hz : s.host.icmp.len = 0#usize
  · simp only [bind_ok, hgw, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift]; rfl
  · have hz' : (s.host.icmp.len != 0#usize) = true := by simpa using hz
    simp only [bind_ok, hgw, hz', ↓reduceIte, lift]; rfl

/-- **Unconditional native `Ip.apply6` specification (zero `SixFitBounds`)**:
for every `s.host.six.len ≤ 8` and valid configured IPv6 entries, `Ip.apply6`
installs preferred assigned entries first, then deprecated assigned entries,
each in configured order, truncated at `min 4 s.host.address_limits.2`, and
keeps the owed messages that the returned host's own reading keeps. -/
theorem apply6_static_trunc_spec
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (ipMem R MB))
    (hsmall : s.host.six.len.val ≤ 8)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : liveRoutes6 s = r6) (fs : List StackBoundary.Frame)
    (howed : Owes (ipMem R MB) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticTruncPost s now r6 fs s' := by
  obtain ⟨held, shape, fits, count, addresses, run⟩ := apply6_held s now hlaws hsmall hvalid
  have ring : held.icmp = s.host.icmp := by rw [shape]
  have clock : held.now = s.host.now := by rw [shape]
  have four : held.v6.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
  obtain ⟨rechecked, frame, countEq, sizeEq, owes, checked⟩ : ∃ rechecked : StackDifftest.StackHost R MB,
      rechecked = { held with icmp := rechecked.icmp } ∧ rechecked.icmp.count = s.host.icmp.count ∧
      rechecked.icmp.size = s.host.icmp.size ∧
      Owes (ipMem R MB) rechecked.icmp
        (fs.filterMap ((ipAdmissionView held).recheck .V6 (core.cmp.impls.OrdU64.max now s.host.now))) ∧
      (if s.host.icmp.len != 0#usize then Host.revalidate_owed (ipMem R MB) held now .V6 else ok held) =
        ok rechecked := by
    by_cases none_ : s.host.icmp.len = 0#usize
    · have empty : fs = [] := List.eq_nil_of_length_eq_zero (by rw [howed.frames_len, none_]; rfl)
      subst empty
      exact ⟨held, rfl, by rw [ring], by rw [ring], by rw [ring]; exact howed, by simp [none_]⟩
    · have reads : IpAdmissionReads6 (ipMem R MB) held (ipAdmissionView held) :=
        ⟨rfl, rfl, ⟨held.v6.to_slice, rfl, by rw [four]; exact fits, by simp [ipAdmissionView]⟩,
          ⟨held.routes6.to_slice, rfl, by simp [ipAdmissionView]⟩⟩
      obtain ⟨after, run, frame, countEq, sizeEq, -, owes⟩ := native_revalidate_owed_checked (ipMem R MB) hlaws
        held now .V6 _ (reads.checks _) fs (by rw [ring]; exact howed) (by rw [ring]; exact hcnt)
      refine ⟨after, frame, by rw [countEq, ring], by rw [sizeEq, ring], by rw [← clock]; exact owes, ?_⟩
      rw [ite_eq_left (by simpa using none_)]; exact run
  refine ⟨{ s with host := { rechecked with six := { rechecked.six with
      changes := core.num.U64.wrapping_add rechecked.six.changes 1#u64 } } },
    { run := by rw [run, checked, bind_ok], shape := ?_, addresses := ?_, count := countEq, size := sizeEq
      owes := ?_, routes := hr6 }⟩
  · generalize rechecked.icmp = ringAfter at frame
    subst frame; rw [shape]
  · refine ⟨held.v6.to_slice, ?_, ?_, ?_, ?_⟩
    · show _ = _; rw [frame]; rfl
    · show rechecked.v6_len.val ≤ _; rw [frame, four]; exact fits
    · show rechecked.v6_len.val = _; rw [frame]; exact count
    · show _ = _; rw [frame]; simpa [Array.val_to_slice] using addresses
  · have same : ipAdmissionView { rechecked with six := { rechecked.six with
        changes := core.num.U64.wrapping_add rechecked.six.changes 1#u64 } } = ipAdmissionView held := by
      rw [frame]; rfl
    show Owes _ rechecked.icmp (fs.filterMap ((ipAdmissionView _).recheck _ _))
    rw [same]; exact owes

/-- Postcondition of `Ip.apply6` when every assigned address has a place. -/
structure Apply6StaticPost
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (fs : List StackBoundary.Frame) (s' : StackDriven.IpState R MB) : Prop
    extends Apply6StaticTruncPost s now r6 fs s' where
  whole : installedAssigned6 s s.host.six = assignedFrom s.host.six 0

/-- `Ip.apply6` when the assigned addresses fit, even with five to eight configured. -/
theorem apply6_static_of_assigned_le
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (ipMem R MB))
    (hsmall : s.host.six.len.val ≤ 8)
    (hFit : (assignedFrom s.host.six 0).length ≤ stackV6Cap s)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : liveRoutes6 s = r6) (fs : List StackBoundary.Frame)
    (howed : Owes (ipMem R MB) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticPost s now r6 fs s' := by
  obtain ⟨s', post⟩ := apply6_static_trunc_spec s now r6 hlaws hsmall hvalid hr6 fs howed hcnt
  exact ⟨s', post, installedAssigned6_eq_assignedFrom hFit⟩

end TruncatedApply6

#print axioms apply6_static_trunc_spec
#print axioms apply6_static_of_assigned_le

end StackGlue.Poll
