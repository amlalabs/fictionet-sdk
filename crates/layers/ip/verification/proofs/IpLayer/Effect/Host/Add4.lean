import FictionetLayerIp

/-! Insertion checks the address limit, the arena length and `Ip.addrs_valid` on the addresses held
with the new one after them. An address added empties the kept next hop. -/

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
        let kept ← Slice.index_usize places host.v4_len
        let updated ← Slice.update places host.v4_len entry
        let after ← host.v4_len + 1#usize
        let held ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)
          updated { «end» := after }
        let valid ← Ip.addrs_valid mem held (Array.to_slice (Std.Array.empty Cidr6))
        if valid then
          ok (true, { host with
            v4 := back updated, v4_len := after, last4 := (0#u32, none), last4_until := core.num.U64.MAX })
        else
          let restored ← Slice.update updated host.v4_len kept
          ok (false, { host with v4 := back restored })) := by
  unfold Host.add4
  simp only [lift, bind_ok]
  try rfl

end IpEffect
