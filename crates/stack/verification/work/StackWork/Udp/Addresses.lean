import UdpLayer.Inv.Sim

/-! # The host's address lists under the layer's invariant

`addrLen c` is the longest of the configuration's address lists; under
`Sim`, each list the memory's address list hands back is no longer. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace StackWork.Udp

/-- The longest of the configuration's address lists. -/
def addrLen (c : Cfg) : Nat := max c.addrs.v4.length c.addrs.v6.length

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem addr4_le {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) :
    ∀ sl, mem.AddressListInst.ipv4 s.addresses = ok sl → (Slice.len sl).val ≤ addrLen c := by
  intro sl h
  rw [hs.config.addresses.ipv4, ok.injEq] at h
  subst h
  rw [Slice.len_val]
  unfold addrLen
  omega

theorem addr6_le {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) :
    ∀ sl, mem.AddressListInst.ipv6 s.addresses = ok sl → (Slice.len sl).val ≤ addrLen c := by
  intro sl h
  rw [hs.config.addresses.ipv6, ok.injEq] at h
  subst h
  rw [Slice.len_val]
  unfold addrLen
  omega

end StackWork.Udp
