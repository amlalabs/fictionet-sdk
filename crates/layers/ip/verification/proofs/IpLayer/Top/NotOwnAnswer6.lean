import IpLayer.Effect.Host.Testing6
import IpLayer.Inv.Six

/-! # What IP answers an IPv6 send from an address that is not the host's

RFC 1122 section 3.2.1.3: a host sends from its own addresses only, so the send is refused. RFC 4862
section 5.4: an address whose uniqueness is still tested may become one of them, so a send from that
address waits. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The answer to a send from `address`, which the host neither holds nor takes datagrams for: later
while the link tests that address, else refused. -/
def notOwnAnswer6 (six : Configured6) (address : U128) :
    fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal :=
  if IpEffect.stillTested six address then .Later else .Never .Arguments

/-- An address the native table still tests is a tentative one of the RFC's table. -/
private theorem tentative_of_stillTested {six : Configured6} {address : U128}
    (tested : IpEffect.stillTested six address = true) :
    ∃ place ∈ configuredOf six, place.cidr.1 = natBytes 16 address.val ∧ place.assigned = false := by
  obtain ⟨i, inside, entry, here, named, unassigned⟩ := IpEffect.stillTested_place tested
  refine ⟨_, List.mem_map_of_mem (List.mem_of_getElem? (i := i)
    (a := (entry, false, six.deprecated.val[i]!, six.duplicate.val[i]!)) ?_),
    by simp only [cidr6Of, named], rfl⟩
  simp only [placesOf, List.getElem?_zip_eq_some, List.getElem?_take, inside, ↓reduceIte]
  exact ⟨here, unassigned, by grind, by grind⟩

/-- The send waits only for an address of the RFC's table that is still tentative. -/
theorem notOwnAnswer6_cases (six : Configured6) (address : U128) :
    (notOwnAnswer6 six address = .Later ∧
      ∃ place ∈ configuredOf six, place.cidr.1 = natBytes 16 address.val ∧ place.assigned = false) ∨
    notOwnAnswer6 six address = .Never .Arguments := by
  unfold notOwnAnswer6
  cases tested : IpEffect.stillTested six address with
  | true => exact .inl ⟨rfl, tentative_of_stillTested tested⟩
  | false => exact .inr rfl

/-- The send never gets a header. -/
theorem notOwnAnswer6_ne_now {six : Configured6} {address : U128}
    {header : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)} :
    notOwnAnswer6 six address ≠ .Now header := by
  rcases notOwnAnswer6_cases six address with ⟨answer, _⟩ | answer <;> rw [answer] <;> intro same <;> cases same

#print axioms notOwnAnswer6_cases
#print axioms notOwnAnswer6_ne_now

end IpLayerTop
