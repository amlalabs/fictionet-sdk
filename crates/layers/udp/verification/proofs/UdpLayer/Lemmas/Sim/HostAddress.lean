import UdpLayer.Effect.Resolved
import UdpLayer.Effect.SourceOk
import UdpLayer.Effect.SameFamily
import UdpLayer.Lemmas.Sim.Bind

/-! # One of the host's addresses as a send's source

`hostAddress_source`: an address the layer's own copy has as the host's, with
`any_ip` on there or off, resolves to itself, passes the source check, and is
a source `sendable` accepts. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerSim

/-- The host's addresses depend on the two sources and the address lists only. -/
theorem hostAddressesOf_congr {c c' : Cfg} (s4 : c'.s4 = c.s4) (s6 : c'.s6 = c.s6) (addrs : c'.addrs = c.addrs) :
    hostAddressesOf c' = hostAddressesOf c := by
  simp only [hostAddressesOf, listedAddressesOf, s4, s6, addrs]

/-- Each of the host's addresses is a native address, read as `rfc/udp`'s. -/
theorem mem_hostAddressesOf_native {c : Cfg} {a : Udp.Host.Address} (held : a ∈ hostAddressesOf c) :
    ∃ native, a = toAddress native := by
  have listed : a ∈ listedAddressesOf c → ∃ native, a = toAddress native := by
    intro member
    simp only [listedAddressesOf, List.mem_append, List.mem_map] at member
    rcases member with ((member | member) | ⟨x, -, e⟩) | ⟨x, -, e⟩
    · split at member
      · cases member
      · exact ⟨_, List.mem_singleton.1 member⟩
    · split at member
      · cases member
      · exact ⟨_, List.mem_singleton.1 member⟩
    · exact ⟨_, e.symm⟩
    · exact ⟨_, e.symm⟩
  unfold hostAddressesOf at held
  split at held
  · exact listed held
  · rcases List.mem_append.1 held with member | member
    · exact listed member
    · obtain ⟨native, -, e⟩ := List.mem_map.1 member
      exact ⟨native, e.symm⟩

/-- Two addresses of one IP version are of one family. -/
theorem same_family_of_sameIp {l r : fictionet_core.addresses.Address} {addrs : Udp.IpAddrs} (between : SameIp l r addrs) :
    same_family l r = ok true := by
  cases l <;> cases r <;> first | rfl | (cases addrs <;> simp [SameIp] at between)

/-- A source among the host's addresses, of the remote's family: it resolves to
itself, the check answers `Held`, and it is the interface's or another of the
host's. -/
theorem hostAddress_source {c : Cfg} (ok_ : CfgOk c) {l r : fictionet_core.addresses.Address}
    (family : same_family l r = ok true) (held : toAddress l ∈ hostAddressesOf c) :
    resolved l c.s4 c.s6 = ok l ∧ UdpEffect.checkOf c.s4 c.s6 c.addrs l = .Held ∧
      (source_ok l r c.s4 c.s6 = ok true ∨ OtherAddr c.addrs l r) := by
  have holds := (holdsOf_iff_mem_hostAddressesOf ok_ l).mpr held
  cases l with
  | V4 u =>
    cases r with
    | V6 _ => simp [UdpEffect.same_family_spec, toAddress, Udp.Host.Address.sameFamily,
        Udp.Host.Address.isV4] at family
    | V4 v =>
      have nonzero : core.num.U32.from_be_bytes u ≠ 0#u32 := by
        rcases (mem_hostAddressesOf_v4 c u).mp held with ⟨h, e⟩ | ⟨h, -⟩
        · rw [e]; exact h
        · exact h
      refine ⟨UdpEffect.resolved_specified4 _ _ nonzero,
        by simp only [UdpEffect.checkOf, UdpEffect.checkHeld, nonzero, ↓reduceIte, holds],
        (mem_hostAddressesOf_v4_unicast ok_ u).mp held |>.imp_left fun ⟨h, e⟩ => ?_⟩
      obtain ⟨b, run, passes⟩ := UdpEffect.source_ok_v4 u v c.s4 c.s6
      rw [run, passes.2 ⟨h, ok_.s4_not_group h, Or.inr e⟩]
  | V6 u =>
    cases r with
    | V4 _ => simp [UdpEffect.same_family_spec, toAddress, Udp.Host.Address.sameFamily,
        Udp.Host.Address.isV4] at family
    | V6 v =>
      have nonzero : core.num.U128.from_be_bytes u ≠ 0#u128 := by
        rcases (mem_hostAddressesOf_v6 c u).mp held with ⟨h, e⟩ | ⟨h, -⟩
        · rw [e]; exact h
        · exact h
      refine ⟨UdpEffect.resolved_specified6 _ _ nonzero,
        by simp only [UdpEffect.checkOf, UdpEffect.checkHeld, nonzero, ↓reduceIte, holds],
        (mem_hostAddressesOf_v6_unicast ok_ u).mp held |>.imp_left fun ⟨h, e⟩ => ?_⟩
      obtain ⟨b, run, passes⟩ := UdpEffect.source_ok_v6 u v c.s4 c.s6
      rw [run, passes.2 ⟨h, ok_.s6_not_group h, Or.inr e⟩]

#print axioms hostAddress_source

end UdpLayerSim
