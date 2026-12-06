import FictionetLayerIp

/-! Insertion checks both the address or route limit and the arena length. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem add_route6_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entry : routes.Route6) :
    Host.add_route6 mem host entry = (do
      let (places, back) ← mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut host.routes6
      if (host.routes6_len >= Slice.len places) || (host.routes6_len >= host.route_limits.snd) then
        ok (false, { host with routes6 := back places })
      else
        let updated ← Slice.update places host.routes6_len entry
        let count ← host.routes6_len + 1#usize
        ok (true, { host with routes6 := back updated, routes6_len := count,
                              last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX })) := by
  unfold Host.add_route6
  rfl

end IpEffect
