import FictionetLayerIp

/-! Insertion checks `Ip.addrs_valid` on the new address, then the address limit and the arena
length. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem add6_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entry : Cidr6) :
    Host.add6 mem host entry = (do
      let valid ← Ip.addrs_valid mem (Array.to_slice (Std.Array.empty Cidr4))
        (Array.to_slice (Array.make 1#usize [entry]))
      if valid then
        let (places, back) ← mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut host.v6
        if (host.v6_len >= Slice.len places) || (host.v6_len >= host.address_limits.snd) then
          ok (false, { host with v6 := back places })
        else
          let updated ← Slice.update places host.v6_len entry
          let count ← host.v6_len + 1#usize
          ok (true, { host with v6 := back updated, v6_len := count })
      else ok (false, host)) := by
  unfold Host.add6
  simp only [lift, bind_ok]
  try rfl

end IpEffect
