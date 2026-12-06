import FictionetLayerIp

/-! Insertion checks both the address or route limit and the arena length. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem add_route4_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entry : routes.Route4) :
    Host.add_route4 mem host entry = (do
      let (places, back) ← mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut host.routes4
      if (host.routes4_len >= Slice.len places) || (host.routes4_len >= host.route_limits.fst) then
        ok (false, { host with routes4 := back places })
      else
        let updated ← Slice.update places host.routes4_len entry
        let count ← host.routes4_len + 1#usize
        ok (true, { host with routes4 := back updated, routes4_len := count,
                              last4 := (0#u32, none), last4_until := core.num.U64.MAX })) := by
  unfold Host.add_route4
  rfl

end IpEffect
