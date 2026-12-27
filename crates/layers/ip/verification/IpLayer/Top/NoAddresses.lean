import IpLayer.Lemmas.Host.AddrsValid

/-! # A host with no address yet: `Ip::addrs_valid` takes two empty lists -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem no_addresses_valid (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {addrs4 : Slice Cidr4} {addrs6 : Slice Cidr6} (none4 : addrs4.val = []) (none6 : addrs6.val = []) :
    Ip.addrs_valid mem addrs4 addrs6 = ok true := by
  obtain ⟨valid, run, reads⟩ := Library.ok_of_spec (IpLayerHost.addrs_valid_spec mem addrs4 addrs6)
  rw [run, reads.mpr (by simp [none4, none6])]

end IpLayerTop
