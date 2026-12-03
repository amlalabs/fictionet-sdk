import Link.Witnesses.Fixtures
import StackBoundary

section

namespace Link
namespace Arp
end Arp
namespace Eth
end Eth
namespace Eth
end Eth
namespace Nd
namespace AuthenticationExamples
example : ∃ proto suffix result, (proto = 50 ∨ proto = 51) ∧ suffix <:+ ([58] : Bytes)
    ∧ unrelatedProvider.openSecurity [58] proto suffix = some result := by
  exact ⟨50, [], (58, []), Or.inl rfl, List.nil_suffix, rfl⟩

example : ¬ Opened (Link.Nd.ExtensionChain.upper (layer := unrelatedProvider)
    (packet := [58]) (icmp := [58]) (sending := false) true) := Opened.not_upper

example : Opened ahChain := .security ahChain (Or.inr rfl)

example : Opened nestedChain := .security nestedChain (Or.inl rfl)

example : Opened optionsChain :=
  .options true 60 optionsHeader ahHeader ahHeader 0 none (Or.inr rfl)
    (by decide) (by decide) (fun _ => Link.Nd.optionsSkip_replicate_zero 6) (ahTail (optionsHeader ++ ahHeader) false)
    (.security _ (Or.inr rfl))

example : Opened routingChain :=
  .routing true optionsHeader ahHeader ahHeader 0 none none (by decide) (fun _ => by decide)
    (by decide) (ahTail (optionsHeader ++ ahHeader) false) (.security _ (Or.inr rfl))

/-- Authentication changes only the short remaining lifetime branch of
RFC 4862 section 5.5.3 paragraph e. It never bypasses the other branches. -/
example : updatedValid 0 (some 3600000) (.seconds 0) true = some 0 ∧
    updatedValid 0 (some 3600000) (.seconds 0) false = some 3600000 ∧
    updatedValid 0 (some 10000000) (.seconds 0) true = some 7200000 ∧
    updatedValid 0 none (.seconds 0) true = some 7200000 := by decide

end AuthenticationExamples

#print axioms Opened.next_ne_upper
#print axioms AuthenticationExamples.ahChain
#print axioms AuthenticationExamples.nestedChain

end Nd
end Link

#print axioms Link.Eth.tagged_not_up
#print axioms Link.Eth.untagged_up

end

section

namespace Link
namespace Nd
namespace Host
end Host
end Nd
namespace Arp
end Arp
namespace Nd.Host.Checks
/-- A solicitation from the unspecified source before any was sent finds a
duplicate; with loopback, the node's own looped-back solicitation does
not. -/
example : (dadOnNs false unspecified ⟨0, 0⟩).2 = .duplicate := by decide
example : (dadOnNs true unspecified ⟨1, 0⟩).2 = .pending := by decide
example : (dadOnNs true unspecified ⟨1, 1⟩).2 = .duplicate := by decide

/-- RFC 7527 4.2: with Enhanced DAD, the node's own nonce marks its own
solicitation; another nonce, or none, is another node's test. -/
example : dadOnNsNonce unspecified (some 7) [7] = .pending := by decide
example : dadOnNsNonce unspecified (some 8) [7] = .duplicate := by decide
example : dadOnNsNonce unspecified none [7] = .duplicate := by decide

/-- RFC 4862 5.5.3 e): an unauthenticated short lifetime cannot cut a long
remaining one below two hours. -/
example : updatedValid 0 (some 10000000) (.seconds 0) false = some twoHours := by decide

end Nd.Host.Checks
end Link

end

section

namespace Link.Model
end Link.Model
namespace Link.HostModel
open Nd Nd.Host
/-! ### The do-nothing station does not meet the rules -/

/-- RFC 826: a station that answers nothing does not process Y's request. -/
theorem arp_must_answer (tbl : Arp.Table) : ¬ Arp.Receives station [] yAsks tbl none := by
  rintro ⟨⟨hln, pln, adds⟩, h⟩
  have answers : (Arp.receive station ⟨hln, pln, adds⟩ [] yAsks).2 = some xAnswers := by
    cases hln <;> cases pln <;> cases adds <;> decide
  rw [h] at answers
  cases answers

/-- IEEE 802.3 clause 4.2.4.1.1 a): every station recognizes some frame,
its own, so a station that takes no frame meets no recognition. -/
theorem must_recognize (r : Eth.Recognition) : ¬ ∀ dst, ¬ r.Recognizes dst :=
  fun h => h r.station r.recognizes_station

/-- RFC 1122 section 2.3.3: an IPv4 frame to X goes to IP; handing IP
nothing does not meet the rule. -/
theorem must_hand_up (data : Bytes) :
    ¬ Eth.HandsUp xRecognition ⟨xMac, yMac, none, .typed Eth.etherTypeIPv4 data⟩ none := by
  intro h
  have own : xRecognition.Recognizes xMac := xRecognition.recognizes_station
  have sent : ¬ Eth.OwnMulticast xRecognition ⟨xMac, yMac, none, .typed Eth.etherTypeIPv4 data⟩ := by
    rintro ⟨hs, -, -⟩
    exact absurd hs (show yMac ≠ xMac by decide)
  simp only [Eth.HandsUp, own, sent, not_false_eq_true, and_self, ↓reduceIte,
    Eth.HandsUpClient] at h
  cases h

end Link.HostModel

end
