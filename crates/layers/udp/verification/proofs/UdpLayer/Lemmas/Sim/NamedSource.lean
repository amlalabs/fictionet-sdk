import UdpLayer.Lemmas.Queue
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Lemmas.Sim.Bind

/-! # A source that names an address, and its check -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

/-- Each of the host's addresses names one. -/
theorem namedSource_of_host {c : Cfg} (ok_ : CfgOk c) {l : fictionet_core.addresses.Address}
    (host : toAddress l ∈ hostAddressesOf c) : namedSource l = true := by
  cases l with
  | V4 u =>
    rcases (mem_hostAddressesOf_v4_unicast ok_ u).1 host with ⟨set, is⟩ | ⟨set, single, _⟩
    · have single := ok_.s4_not_group set
      rw [UdpEffect.group4_eq] at single
      simp [namedSource, is, set, Library.ok_inj single]
    · simp [namedSource, set, single]
  | V6 u =>
    rcases (mem_hostAddressesOf_v6_unicast ok_ u).1 host with ⟨set, is⟩ | ⟨set, single, _⟩
    · have single := ok_.s6_not_group set
      rw [UdpEffect.group6_eq] at single
      simp [namedSource, is, set, Library.ok_inj single]
    · simp [namedSource, set, single]

/-- An address that is named is not the unspecified one. -/
theorem namedSource_not_zero {l : fictionet_core.addresses.Address} (names : namedSource l = true) :
    (toAddress l).zero = false := by
  cases l <;> simp only [namedSource, Bool.and_eq_true, bne_iff_ne, ne_eq] at names
  · exact toAddress_v4_not_zero _ names.1
  · exact toAddress_v6_not_zero _ names.1

/-- The source check holds a named address only when it is the host's. -/
theorem host_of_checkOf {c : Cfg} (ok_ : CfgOk c) {l : fictionet_core.addresses.Address} (names : namedSource l = true)
    (held : UdpEffect.checkOf c.s4 c.s6 c.addrs l = .Held) : toAddress l ∈ hostAddressesOf c := by
  refine (holdsOf_iff_mem_hostAddressesOf ok_ l).1 ?_
  cases l <;> simp only [namedSource, Bool.and_eq_true, bne_iff_ne, ne_eq] at names <;>
    simpa [UdpEffect.checkOf, UdpEffect.checkHeld, names.1] using held

/-- A check repeated holds a source only when the check does. -/
theorem checked_of_recheckOf {l : fictionet_core.addresses.Address} {previous checked : SourceCheck}
    (held : recheckOf l previous checked = .Held) : checked = .Held := by
  cases previous <;> cases checked <;> simp_all [recheckOf] <;> split at held <;> cases held

/-- A check repeated for an unspecified source is the check. -/
theorem recheckOf_zero {l : fictionet_core.addresses.Address} (zero : (toAddress l).zero = true)
    (previous checked : SourceCheck) : recheckOf l previous checked = checked := by
  have unnamed : namedSource l = false := Bool.eq_false_iff.2 fun names => by simp [namedSource_not_zero names] at zero
  cases previous <;> cases checked <;> simp [recheckOf, unnamed]

end UdpLayerSim
