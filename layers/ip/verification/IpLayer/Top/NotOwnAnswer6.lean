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
  unfold IpEffect.stillTested at tested
  cases found : (IpEffect.configuredFrom six 0).find? (fun place => place.1.address = address) with
  | none => simp [found] at tested
  | some place =>
    rw [found] at tested
    have named : place.1.address = address := by simpa using List.find?_some found
    have member := List.mem_of_find?_eq_some found
    obtain ⟨i, inside, at_⟩ := List.mem_iff_getElem.mp member
    have sizes : six.addresses.val.length = 8 ∧ six.assigned.val.length = 8 ∧ six.deprecated.val.length = 8 := by simp
    simp only [IpEffect.configuredFrom, List.drop_zero, List.length_take, List.length_zip, List.getElem_take,
      List.getElem_zip] at inside at_
    have room : i < (placesOf six).length := by
      simp only [placesOf, List.length_zip, List.length_take]; omega
    refine ⟨_, List.mem_map_of_mem (List.getElem_mem room), ?_, ?_⟩
    · simp only [placesOf, List.getElem_zip, List.getElem_take, cidr6Of]
      rw [← named, ← at_]
    · simp only [placesOf, List.getElem_zip, List.getElem_take]
      rw [← at_] at tested
      simpa using tested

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
