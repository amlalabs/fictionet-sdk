import FictionetLayerUdp.Groups.connected_unicast
import UdpLayer.Lemmas.Rfc.Sources

/-! # `connected::unicast`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

/-- An address it takes is no multicast and no limited broadcast address. -/
theorem unicast_not_group {address : fictionet_core.addresses.Address}
    (single : connected.unicast address = ok true) : (toAddress address).groupAddress = false := by
  unfold connected.unicast at single
  cases address with
  | V4 bytes =>
    obtain ⟨group, answers, is⟩ := group_spec (.V4 bytes)
    obtain ⟨top, shifted, reads⟩ := group4_shift (core.num.U32.from_be_bytes bytes)
    simp only [lift, bind_ok, group4_eq, reads, shifted] at answers single
    grind
  | V6 bytes =>
    obtain ⟨first, rest, octets, -⟩ := v6_head bytes
    obtain ⟨_, _, single⟩ := Library.bind_ok_inv single
    split at single
    · obtain ⟨read, reads, single⟩ := Library.bind_ok_inv single
      have high := Library.ok_inj single
      obtain ⟨_, same_read, value⟩ := Library.ok_of_spec
        (Array.index_usize_spec bytes 0#usize (by scalar_tac))
      cases Library.ok_inj (reads.symm.trans same_read)
      simp_all [toAddress, Udp.Host.Address.groupAddress, Udp.Host.Address.multicast,
        Udp.Host.Address.limitedBroadcast]
    · cases Library.ok_inj single

end UdpEffect
