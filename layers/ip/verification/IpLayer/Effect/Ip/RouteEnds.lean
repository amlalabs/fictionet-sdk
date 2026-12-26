import FictionetLayerIp.Groups.Ip_route_ends
import IpLayer.Effect.Host.RouteEnd

/-! # `Ip::route_ends`: whether a call takes the clock past the end of a static route -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- It answers no: every route that has not ended at IP's clock ends after the time of the call. -/
theorem route_ends_no {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {table4 : Slice routes.Route4}
    {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref ip.host.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref ip.host.routes6 = ok table6)
    (run : Ip.route_ends mem ip now = ok false) {ends : Nat} (listed : ends ∈ routeEnds ip.host table4 table6)
    (after : ip.host.now.val < ends) : (Machines.callNow now).val < ends := by
  unfold Ip.route_ends at run
  rw [Machines.call_time_eq, Std.bind_ok, lift, Std.bind_ok] at run
  split at run
  · split at run
    · obtain ⟨_, first, value⟩ := route_end_effect mem ip.host read4 read6
      rw [first, Std.bind_ok, ok.injEq, decide_eq_false_iff_not, UScalar.le_equiv, value, routeEnd_read read4 read6] at run
      exact (not_le.mp run).trans_le (firstEnd_le listed after)
    · rename_i early
      rw [gt_iff_lt, UScalar.lt_equiv] at early
      omega
  · rename_i none_
    have none_ : ip.host.routes4_len.val ||| ip.host.routes6_len.val = 0 := by
      simpa using congrArg UScalar.val (not_not.mp (mt bne_iff_ne.mpr none_))
    obtain ⟨zero4, zero6⟩ := Nat.or_eq_zero_iff.mp none_
    simp [routeEnds, zero4, zero6] at listed

#print axioms route_ends_no

end IpEffect
