import FictionetLayerIp
import IpLayer.Top.Admission.Reads
import StackProofs.Top.Glue.PollNativeIpAdmissionView

/-! A place of the IPv6 address table below its count holds an address the node sends from. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {view : IpAdmissionView}

/-- A place of the address table below its count holds an address the node sends from. -/
theorem _root_.IpLayerTop.IpAdmissionReads.holds6_of_place (reads : IpAdmissionReads mem host view)
    {slice : Slice Cidr6} {at_ : Usize} {cidr : Cidr6}
    (read : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok slice)
    (active : at_ < host.v6_len) (found : Slice.index_usize slice at_ = ok cidr) :
    view.holds6 cidr.address = true := by
  obtain ⟨_, ran, fits, same⟩ := reads.addresses6
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  have below : at_.val < host.v6_len.val := active
  have inside : at_.val < slice.val.length := Nat.lt_of_lt_of_le below fits
  obtain ⟨_, again, value⟩ := ok_of_spec (Slice.index_usize_spec slice at_ inside)
  obtain rfl := Library.ok_inj (found.symm.trans again)
  have member : cidr ∈ view.addresses6.held := by
    rw [same, value]
    exact List.mem_iff_getElem.mpr ⟨at_.val, by rw [List.length_take]; omega, by
      rw [List.getElem_take]⟩
  exact List.any_eq_true.mpr ⟨cidr, member, decide_eq_true rfl⟩

end StackGlue.Poll
