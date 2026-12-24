import UdpLayer.Lemmas.Sim.HostAddress
import UdpLayer.Top.Address

/-! # None of the host's addresses is the unspecified one

`hostAddress_not_zero`: `0.0.0.0` and `::` are never among the addresses UDP has as the host's, with
`any_ip` on or off (RFC 1122 3.2.1.3 (a), RFC 4291 2.5.2). -/

open Aeneas Aeneas.Std fictionet_layer_udp UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

theorem hostAddress_not_zero {c : Cfg} {a : Udp.Host.Address} (held : a ∈ hostAddressesOf c) :
    a.zero = false := by
  obtain ⟨native, rfl⟩ := mem_hostAddressesOf_native held
  cases native with
  | V4 o =>
    refine (toAddress_v4_zero o).trans (beq_eq_false_iff_ne.2 ?_)
    rcases (mem_hostAddressesOf_v4 c o).1 held with ⟨set, agree⟩ | ⟨number, -⟩
    · exact agree ▸ set
    · exact number
  | V6 o =>
    refine (toAddress_v6_zero o).trans (beq_eq_false_iff_ne.2 ?_)
    rcases (mem_hostAddressesOf_v6 c o).1 held with ⟨set, agree⟩ | ⟨number, -⟩
    · exact agree ▸ set
    · exact number

end UdpLayerTop
