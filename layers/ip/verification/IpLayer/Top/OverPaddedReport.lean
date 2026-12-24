import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Lemmas.V6.Field.DecodeFragmentProps
import IpLayer.Top.Form.Taken

/-! # No message goes for an unknown option the RFC lets the host be silent about

An unknown option of action 01 has no message, and one of action 11 has none when its packet is for a group
(RFC 8200 4.2). So the host that refuses such a packet owes nothing. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerWire IpLayerV6

set_option autoImplicit false

namespace IpLayerTop

/-- **A host that refuses a packet for such an option owes no message.** `near`: a message can point to the option. -/
theorem reject6_unowed {wide cfg : HostConfig} {ch : Choices} {now : Nat} {past : List Nat} {p : List UInt8} {group : Bool}
    {e : Ipv6Error} {owe : Option StackBoundary.Frame} {other : Prop}
    (rejected : Reject6From wide cfg ch now past p group e owe ∨ (owe = none ∧ other))
    (silent : ∃ at_ action, e = .optionUnrecognized at_ action ∧ (action = 1 ∨ action = 3 ∧ multicast6 (destination6 p) = true))
    (near : ∀ code pointer, e.report = .parameterProblem code pointer → pointer < 2 ^ 32) : owe = none := by
  rcases rejected with ⟨-, report, ⟨wrong, -, -, -, -, response⟩, same⟩ | ⟨none_, -⟩
  swap
  · exact none_
  cases owe with
  | none => rfl
  | some frame =>
    exfalso
    cases report with
    | none => exact same
    | some made =>
      obtain ⟨out, message⟩ := made
      obtain ⟨-, long, -, forbidden, -, ⟨-, shape⟩, -⟩ := response
      obtain ⟨at_, action, rfl, rfl | ⟨rfl, multicast⟩⟩ := silent
      · exact shape
      · have near := near 2 at_ rfl
        obtain ⟨quote, rfl⟩ : ∃ quote, message = .parameterProblem (BitVec.ofNat 8 2) (BitVec.ofNat 32 at_) quote := shape
        refine forbidden (.inr (.inr (.inl ⟨?_, .inl ?_⟩)))
        · have octet := ipv6HasError_optionUnrec_action _ _ _ _ wrong
          simp only [decide_eq_false_iff_not, not_and]
          intro _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt near, octet]
          decide
        · rwa [destination6_eq _ long, multicast6_natBytes _ (show v6Dst p < 2 ^ 128 from beNat_lt p 24 16)] at multicast

#print axioms reject6_unowed

end IpLayerTop
