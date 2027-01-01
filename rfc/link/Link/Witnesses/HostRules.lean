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

end Nd
end Link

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

/-- Sibling RFC 7527 / Linux enhanced-DAD witnesses: matching loopback after
a probe was sent is `.pending`; different nonce, absent nonce, pre-send match,
zero nonce, and absent/exhausted local nonce are `.duplicate`; unicast source
is `.pending`; NA remains `.duplicate`. -/
example : dadOnNsNonce unspecified (some 0x112233445566) (some 0x112233445566) 1 = .pending := by decide
example : dadOnNsNonce unspecified (some 0x112233445567) (some 0x112233445566) 1 = .duplicate := by decide
example : dadOnNsNonce unspecified none (some 0x112233445566) 1 = .duplicate := by decide
example : dadOnNsNonce unspecified (some 0x112233445566) (some 0x112233445566) 0 = .duplicate := by decide
example : dadOnNsNonce unspecified (some 0) (some 0) 1 = .duplicate := by decide
example : dadOnNsNonce unspecified (some 0x112233445566) none 1 = .duplicate := by decide
example : dadOnNsNonce #v[0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] none none 0 = .pending := by decide
example : dadOnNa ⟨1, 0⟩ = .duplicate := by decide

/-- Typed six-octet Nonce observation: recognizes a six-octet Nonce option,
takes the first Nonce option when repeated, and returns `none` for zero or
longer bodies (RFC 3971 section 5.3.2) without marking them malformed. -/
example : firstNonceSix [.unrecognized optNonce [0x11, 0x22, 0x33, 0x44, 0x55, 0x66]] =
    some 0x112233445566 := by decide
example : firstNonceSix
    [.unrecognized optNonce [0x11, 0x22, 0x33, 0x44, 0x55, 0x66],
     .unrecognized optNonce [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]] =
    some 0x112233445566 := by decide
example : firstNonceSix [.unrecognized optNonce [0, 0, 0, 0, 0, 0]] = none := by decide
example : firstNonceSix [.unrecognized optNonce (List.replicate 14 0x42)] = none := by decide
example : firstNonceSix [] = none := by decide
example : firstNonceSix [.unrecognized optNonce (nonceRawOption 0x112233445566).body] =
    some 0x112233445566 := by decide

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
  simp only [Eth.HandsUp, own, sent, not_false_eq_true, ↓reduceIte,
    Eth.HandsUpClient] at h
  cases h

/-! ### ARP merge lock time with gratuitous-ARP override -/

private def yEntry : Arp.Entry := ⟨0x0800, Examples.yIp, yMac.toList⟩
private def yMoved : Arp.Entry := ⟨0x0800, Examples.yIp, zMac.toList⟩
private def yNewMacReply : Arp.Packet :=
  ⟨1, 0x0800, 2, zMac.toList, Examples.yIp, xMac.toList, Examples.xIp⟩
private def yGarpMoved : Arp.Packet :=
  ⟨1, 0x0800, 1, zMac.toList, Examples.yIp, List.replicate 6 0, Examples.yIp⟩
private def ySameMacReply : Arp.Packet :=
  ⟨1, 0x0800, 2, yMac.toList, Examples.yIp, xMac.toList, Examples.xIp⟩

private def yMovedAsk : Arp.Packet :=
  ⟨1, 0x0800, 1, zMac.toList, Examples.yIp, List.replicate 6 0, Examples.xIp⟩
private def yMovedAskOther : Arp.Packet :=
  ⟨1, 0x0800, 1, zMac.toList, Examples.yIp, List.replicate 6 0, [10, 0, 0, 77]⟩
private def yReplyToItself : Arp.Packet :=
  ⟨1, 0x0800, 2, zMac.toList, Examples.yIp, xMac.toList, Examples.yIp⟩

/-- Y's pair, last merged at `merged`; its hardware address changed at
`changed`. -/
private def yRow (merged changed : Nat) (confirmed : Bool) : Arp.Entry × Arp.Times :=
  (yEntry, ⟨merged, changed, confirmed⟩)

/-- Inside the 1 s lock window, a reply carrying a different hardware address
does not replace the cached entry (while RFC 826's `receive` replaces it). At
1,000 ms, on a gratuitous ARP inside the window, or on the same hardware
address, the entry updates. -/
example :
    Arp.receive station ⟨true, true, true⟩ [yEntry] yNewMacReply = ([yMoved], none) ∧
    Arp.receiveWithLock 1000 999 station ⟨true, true, true⟩ [yRow 0 0 true] yNewMacReply =
      ([yRow 0 0 true], none) ∧
    Arp.receiveWithLock 1000 1000 station ⟨true, true, true⟩ [yRow 0 0 true] yNewMacReply =
      ([(yMoved, ⟨1000, 1000, true⟩)], none) ∧
    Arp.receiveWithLock 1000 999 station ⟨true, true, true⟩ [yRow 0 0 true] yGarpMoved =
      ([(yMoved, ⟨999, 999, false⟩)], none) ∧
    Arp.receiveWithLock 1000 500 station ⟨true, true, true⟩ [yRow 0 0 true] ySameMacReply =
      ([yRow 500 0 true], none) := by
  decide

/-- A pair heard again does not start the lock time again, but for the first
reply that confirms it. -/
example :
    (Arp.receiveWithLock 1000 1000 station ⟨true, true, true⟩ [yRow 900 0 true] yNewMacReply).1 =
      [(yMoved, ⟨1000, 1000, true⟩)] ∧
    (Arp.receiveWithLock 1000 900 station ⟨true, true, true⟩ [yRow 0 0 false] ySameMacReply).1 =
      [yRow 900 900 true] ∧
    (Arp.receiveWithLock 1000 1400 station ⟨true, true, true⟩ [yRow 900 900 true] yNewMacReply).1 =
      [yRow 900 900 true] := by
  decide

/-- A request for the station's own address is not locked out; one for
another's is, and so is a reply to the sender's own protocol address at another
hardware address. -/
example :
    (Arp.receiveWithLock 1000 400 station ⟨true, true, true⟩ [yRow 0 0 false] yMovedAsk).1 =
      [(yMoved, ⟨400, 400, false⟩)] ∧
    (Arp.receiveWithLock 1000 400 station ⟨true, true, true⟩ [yRow 0 0 false] yMovedAskOther).1 =
      [yRow 0 0 false] ∧
    (Arp.receiveWithLock 1000 400 station ⟨true, true, true⟩ [yRow 0 0 false] yReplyToItself).1 =
      [yRow 0 0 false] := by
  decide

/-! ### ARP sender hardware address filter -/

private def bcastSenderAsk : Arp.Packet :=
  ⟨1, 0x0800, 1, Eth.broadcast.toList, Examples.yIp, List.replicate 6 0, Examples.xIp⟩
private def mcastSenderAsk : Arp.Packet :=
  ⟨1, 0x0800, 1, [0x01, 0, 0x5e, 0, 0, 1], Examples.yIp, List.replicate 6 0, Examples.xIp⟩
private def zeroSenderAsk : Arp.Packet :=
  ⟨1, 0x0800, 1, List.replicate 6 0, Examples.yIp, List.replicate 6 0, Examples.xIp⟩
private def ownSenderAsk : Arp.Packet :=
  ⟨1, 0x0800, 1, xMac.toList, Examples.yIp, List.replicate 6 0, Examples.xIp⟩

/-- Under the sender filter profile clause, broadcast, multicast, all-zero, and
the station's own sender hardware addresses are neither learned nor answered
(while RFC 826's `receive` learns and answers a broadcast sender); a valid
individual peer request is still learned and answered. -/
example :
    (Arp.receive station ⟨true, true, true⟩ [] bcastSenderAsk).2.isSome = true ∧
    Arp.receiveFiltered station ⟨true, true, true⟩ [] bcastSenderAsk = ([], none) ∧
    Arp.receiveFiltered station ⟨true, true, true⟩ [] mcastSenderAsk = ([], none) ∧
    Arp.receiveFiltered station ⟨true, true, true⟩ [] zeroSenderAsk = ([], none) ∧
    Arp.receiveFiltered station ⟨true, true, true⟩ [] ownSenderAsk = ([], none) ∧
    Arp.receiveFiltered station ⟨true, true, true⟩ [] yAsks = (tableAfter, some xAnswers) := by
  decide

end Link.HostModel

end
