import FictionetLayerIp

/-! Insertion checks both the address or route limit and the arena length. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem add4_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entry : Cidr4) :
    Host.add4 mem host entry = (do
      let (places, back) ← mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut host.v4
      if (host.v4_len >= Slice.len places) || (host.v4_len >= host.address_limits.fst) then
        ok (false, { host with v4 := back places })
      else
        let updated ← Slice.update places host.v4_len entry
        let count ← host.v4_len + 1#usize
        ok (true, { host with v4 := back updated, v4_len := count })) := by
  unfold Host.add4
  rfl

end IpEffect
