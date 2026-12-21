import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk

/-! `Host::holds4` read against the addresses of the configured host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerRoutes

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Host::holds4` tells whether the address is one of the host's own. -/
theorem holds4_local (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {e4 : List Cidr4} {s4 : Slice Cidr4}
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (fits : host.v4_len.val ≤ s4.length) (same : s4.val.take host.v4_len.val = e4)
    (c : Config) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (address : U32) :
    Host.holds4 mem host address = ok ((hostOf c e4 e6 g4 g6).local4 (natBytes 4 address.val)) := by
  obtain ⟨held, run, meaning⟩ := ok_of_spec (holds4_spec mem host s4 readAddresses fits address)
  rw [run]
  refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  rw [meaning, same, local4_hostOf_iff, List.any_eq_true]
  exact ⟨fun ⟨cidr, inside, is⟩ => ⟨cidr, inside, congrArg UScalar.val (of_decide_eq_true is)⟩,
    fun ⟨cidr, inside, is⟩ => ⟨cidr, inside, decide_eq_true (UScalar.eq_of_val_eq is)⟩⟩

end IpLayerRoutes

#print axioms IpLayerRoutes.holds4_local
