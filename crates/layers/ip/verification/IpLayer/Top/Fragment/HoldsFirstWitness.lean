import IpLayer.Inv.Reasm

/-! Two fragments of the same 8 octets with different data: the datagram has the data of the first, and one with
the data of the second is not it. -/

open IpLayerReassemble FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop.HoldsFirstWitness

def came (octet : UInt8) : Fragment := { start := 0, bytes := List.replicate 8 octet, more := false, ecn := 0 }

theorem first_kept : ReassemblesFirst [came 1, came 2] 8 (List.replicate 8 1) := by
  refine ⟨rfl, fun pos byte held => ⟨came 1, ?_⟩⟩
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp held
  have small : pos < 8 := by simpa using inside
  interval_cases pos <;> cases held <;> exact ⟨rfl, rfl⟩

theorem later_not_kept : ¬ ReassemblesFirst [came 1, came 2] 8 (List.replicate 8 2) := by
  rintro ⟨_, all⟩
  obtain ⟨f, first, octet⟩ := all 0 2 rfl
  cases first
  cases octet

end IpLayerTop.HoldsFirstWitness
