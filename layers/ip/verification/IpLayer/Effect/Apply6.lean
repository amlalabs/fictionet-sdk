import IpLayer.Effect.Apply6Loop
import IpLayer.Step.DropTo

/-! # `Ip::apply6`: IP's IPv6 addresses and default router from the configured table

`apply6_spec`: IP holds the configured addresses the link reported unique, the preferred ones
before the deprecated ones, each in the order configured (`assignedFrom`), its IPv6 gateway is the configured router, else the one the link
named (`gatewayOf`), the route it looked up last is forgotten, and the messages it owes are
revalidated against the new addresses and gateway (`revalidate_frame6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerDropTo

set_option autoImplicit false

namespace IpLayerSix

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The IPv6 gateway `Ip::apply6` sets: the configured router, else the one the link named. -/
def gatewayOf (six : Configured6) : U128 := if six.gateway != 0#u128 then six.gateway else six.router

/-- What `Ip::apply6` leaves: IP holds the configured addresses the link reported unique, the
preferred ones before the deprecated ones, each in the order configured, its IPv6 gateway is `gatewayOf`, the route it looked up last is forgotten, the
owed messages are revalidated (`revalidate_frame6`), and the count of changes moves on. -/
structure Apply6Post (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (fs : List StackBoundary.Frame)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : Ip.apply6 mem s now = ok s'
  shape : s' = { s with host :=
    { s.host with
      v6 := s'.host.v6
      v6_len := s'.host.v6_len
      config := { s.host.config with gateway6 := gatewayOf s.host.six }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX
      icmp := s'.host.icmp
      six := { s.host.six with changes := s'.host.six.changes } } }
  addresses : ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s'.host.v6 = ok s6' ∧
    s'.host.v6_len.val ≤ s6'.length ∧ s6'.val.take s'.host.v6_len.val = assignedFrom s.host.six 0 ∧
    ∀ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 → s6'.length = s6.length
  count : s'.host.icmp.count = s.host.icmp.count
  size : s'.host.icmp.size = s.host.icmp.size
  owes : Owes mem s'.host.icmp (fs.filterMap (revalidate_frame6 (gatewayOf s.host.six) (assignedFrom s.host.six 0)))

theorem apply6_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (small : s.host.six.len.val ≤ 8)
    (fit : SixFit mem s.host) (s6 : Slice Cidr6)
    (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6)
    (noStatic : s.host.routes6_len = 0#usize) (anyOff : s.host.config.any_ip = false)
    (fs : List StackBoundary.Frame) (owed : Owes mem s.host.icmp fs)
    (countBound : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6Post mem s now fs s' := by
  have hlens := assignedFrom_length_le s.host.six small
  obtain ⟨v6a, na, s6a, loopA, a1, a2, a3, a4⟩ := hold6_spec mem hlaws false
    ({ s.host with v6_len := 0#usize } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) s6 small fit.valid
    (by show 0 + (holdFrom s.host.six false 0).length ≤ s.host.six.len.val; omega)
    fit.limit hs6 (fit.arena s6 hs6)
  dsimp only at a3 a4
  simp only [show ((0#usize : Usize).val) = 0 from rfl, Nat.zero_add, List.take_zero,
    List.nil_append] at a3 a4
  obtain ⟨v6', n, s6', loopB, r1, r2b, r3b, r4b⟩ := hold6_spec mem hlaws true
    ({ ({ s.host with v6_len := 0#usize } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) with
      v6 := v6a, v6_len := na } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) s6a small fit.valid
    (by show na.val + (holdFrom s.host.six true 0).length ≤ s.host.six.len.val; omega)
    fit.limit a1 (by rw [a2]; exact fit.arena s6 hs6)
  dsimp only at r3b r4b
  have r2 : s6'.length = s6.length := r2b.trans a2
  have r3 : n.val ≤ s6'.length := by
    have := fit.arena s6 hs6
    rw [r2, r3b, a3]; omega
  have r4 : s6'.val.take n.val = assignedFrom s.host.six 0 := by
    rw [r4b, a4]
    rfl
  let hA : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
    { s.host with
      v6 := v6'
      v6_len := n
      config := { s.host.config with gateway6 := gatewayOf s.host.six }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX }
  have hgw : (if s.host.six.gateway != 0#u128 then ok s.host.six.gateway else ok s.host.six.router :
      Result U128) = ok (gatewayOf s.host.six) := by
    unfold gatewayOf; split <;> rfl
  by_cases hz : s.host.icmp.len = 0#usize
  · have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by rw [owed.frames_len, hz]; rfl)
    subst hfs
    refine ⟨{ s with host := { hA with six := { hA.six with
      changes := core.num.U64.wrapping_add s.host.six.changes 1#u64 } } },
      { run := ?_, shape := rfl, addresses := ⟨s6', r1, r3, r4, fun s6x hx => by
          rw [hs6, Result.ok.injEq] at hx; subst hx; exact r2⟩, count := rfl, size := rfl,
        owes := owed }⟩
    unfold Ip.apply6
    rw [loopA, bind_ok, loopB, bind_ok]
    simp only [bind_ok, hgw, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift]
    rfl
  · obtain ⟨updated, R⟩ := revalidate_owed6_spec mem hlaws hA now s6' r1 r3 noStatic anyOff fs owed countBound
    refine ⟨{ s with host := { updated with six := { updated.six with
      changes := core.num.U64.wrapping_add s.host.six.changes 1#u64 } } },
      { run := ?_, shape := ?_, addresses := ?_, count := R.count_eq, size := R.size_eq,
        owes := by rw [← r4]; exact R.owes }⟩
    · unfold Ip.apply6
      rw [loopA, bind_ok, loopB, bind_ok]
      have hz' : (s.host.icmp.len != 0#usize) = true := by simpa using hz
      simp only [bind_ok, hgw, hz', ↓reduceIte, lift]
      rw [R.revalidate_eq]
      simp only [bind_ok]
      have h6 : updated.six = s.host.six := by rw [R.icmp_only]
      rw [h6]
    · have hu := R.icmp_only
      generalize updated.icmp = ic at hu
      subst hu
      rfl
    · have hu := R.icmp_only
      refine ⟨s6', ?_, ?_, ?_, ?_⟩
      · show mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref updated.v6 = ok s6'
        rw [hu]; exact r1
      · show updated.v6_len.val ≤ s6'.length
        rw [hu]; exact r3
      · show s6'.val.take updated.v6_len.val = _
        rw [hu]; exact r4
      · intro s6x hx
        rw [hs6, Result.ok.injEq] at hx; subst hx; exact r2

end IpLayerSix
