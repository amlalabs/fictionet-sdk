import FictionetLayerIp.Groups.Ip_route_ends
import IpLayer.Effect.Ip.Wake

/-! # What `route_ends` answers -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- It returns when the route tables can be read. -/
theorem route_ends_returns (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {table4 : Slice routes.Route4} {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok table6) (now : U64) :
    ∃ ends, Ip.route_ends mem s now = ok ends := by
  obtain ⟨_, first, _⟩ := IpEffect.route_end_effect mem s.host read4 read6
  unfold Ip.route_ends
  simp only [Machines.call_time_eq, lift, Std.bind_ok, first]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Without a static route none ends. -/
theorem route_ends_none (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (routes4 : s.host.routes4_len = 0#usize) (routes6 : s.host.routes6_len = 0#usize) (now : U64) :
    Ip.route_ends mem s now = ok false := by
  unfold Ip.route_ends
  simp only [Machines.call_time_eq, lift, Std.bind_ok, (IpEffect.no_routes_iff s.host).mpr ⟨routes4, routes6⟩, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]

/-- It answers no: every route that has not ended at IP's clock ends after the time of the call. -/
theorem route_ends_no {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {table4 : Slice routes.Route4} {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref ip.host.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref ip.host.routes6 = ok table6)
    (run : Ip.route_ends mem ip now = ok false) {ends : Nat} (listed : ends ∈ IpEffect.routeEnds ip.host table4 table6)
    (after : ip.host.now.val < ends) : (Machines.callNow now).val < ends := by
  unfold Ip.route_ends at run
  rw [Machines.call_time_eq, Std.bind_ok, lift, Std.bind_ok] at run
  split at run
  · split at run
    · obtain ⟨_, first, value⟩ := IpEffect.route_end_effect mem ip.host read4 read6
      rw [first, Std.bind_ok, ok.injEq, decide_eq_false_iff_not, UScalar.le_equiv, value,
        IpEffect.routeEnd_read read4 read6] at run
      exact (not_le.mp run).trans_le (IpEffect.firstEnd_le listed after)
    · rename_i early
      rw [gt_iff_lt, UScalar.lt_equiv] at early
      omega
  · rename_i none_
    have none_ : ip.host.routes4_len.val ||| ip.host.routes6_len.val = 0 := by
      simpa using congrArg UScalar.val (not_not.mp (mt bne_iff_ne.mpr none_))
    obtain ⟨zero4, zero6⟩ := Nat.or_eq_zero_iff.mp none_
    simp [IpEffect.routeEnds, zero4, zero6] at listed

#print axioms route_ends_returns
#print axioms route_ends_no
#print axioms route_ends_none

end IpLayerTop
