import IpLayer.Effect.Host.AnyIp

/-! # `any_ip_ours4` and `any_ip_ours6`: which addresses `any_ip` takes in

A valid unicast address whose longest-prefix unexpired static route leads to an
address the host holds, with `any_ip` on (`any_ip_ours4_rfc`, `any_ip_ours6_rfc`);
nothing with `any_ip` off (`any_ip_ours4_off`, `any_ip_ours6_off`), as in the host
`Ip::build` makes (`IpLayerHost.ConfigOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerRoutes

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IPv4 `any_ip` acceptance (`v4.Host.any_ip_ours4`): accepts a valid unicast
destination iff `any_ip` is enabled and its longest-prefix unexpired static
route points to one of this host's own IPv4 addresses. -/
theorem any_ip_ours4_rfc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s4 : Slice Cidr4) (sr4 : Slice routes.Route4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hsr4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok sr4)
    (hle4 : h.v4_len.val ≤ s4.length) (dst : U32) :
    ∃ b, v4.Host.any_ip_ours4 mem h dst = ok b ∧
      AnyIpAccepts4 h.config.any_ip
        ((s4.val.take h.v4_len.val).map (fun c => c.address.bv))
        ((sr4.val.take h.routes4_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val false b :=
  IpEffect.any_ip_ours4_accepts mem h s4 sr4 hs4 hsr4 hle4 dst

/-- IPv6 `any_ip` acceptance (`v6.Host.any_ip_ours6`): accepts a valid unicast
destination iff `any_ip` is enabled and its longest-prefix unexpired static
route points to one of this node's own IPv6 addresses. -/
theorem any_ip_ours6_rfc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (sr6 : Slice routes.Route6)
    (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hsr6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok sr6)
    (hle6 : h.v6_len.val ≤ s6.length) (dst : U128) :
    ∃ b, v6.Host.any_ip_ours6 mem h dst = ok b ∧
      AnyIpAccepts6 h.config.any_ip
        ((s6.val.take h.v6_len.val).map (fun c => c.address.bv))
        ((sr6.val.take h.routes6_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val b :=
  IpEffect.any_ip_ours6_accepts mem h s6 sr6 hs6 hsr6 hle6 dst

end IpLayerRoutes

namespace IpLayerAnyIpOff
variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

theorem any_ip_ours4_off (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U32)
    (off : h.config.any_ip = false) : v4.Host.any_ip_ours4 mem h a = ok false :=
  IpEffect.any_ip_ours4_closed mem h a off

theorem any_ip_ours6_off (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U128)
    (off : h.config.any_ip = false) : v6.Host.any_ip_ours6 mem h a = ok false :=
  IpEffect.any_ip_ours6_closed mem h a off

end IpLayerAnyIpOff
