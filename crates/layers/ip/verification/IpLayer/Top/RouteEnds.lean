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

#print axioms route_ends_returns
#print axioms route_ends_none

end IpLayerTop
