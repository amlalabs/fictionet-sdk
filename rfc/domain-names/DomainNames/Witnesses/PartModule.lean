module

public import DomainNames.Facts.Part
public import WirePrelude

section

@[expose] public section

namespace DomainNames
open Wire
example : preferredName (text "A.ISI.EDU") = true ∧
    preferredName (text "XX.LCS.MIT.EDU") = true ∧
    preferredName (text "SRI-NIC.ARPA") = true := by decide +kernel

example : preferredLabel (text "3com") = false ∧ hostLabel (text "3com") = true ∧
    preferredName (text " ") = true ∧ hostName (text " ") = false := by decide +kernel

example : caseEqual (text "foo.example.net.") (text "Foo.ExamplE.net.") = true ∧
    caseEqual [byte 221] [byte 253] = false ∧
    sameName [[byte 97, byte 46, byte 98]] [[byte 97], [byte 98]] = false := by decide +kernel

example : nameValid [] = true ∧ uncompressed [] = some [byte 0] ∧
    labelValid [byte 0, byte 255] = true ∧ nameValid [[]] = false := by decide +kernel

example : labelValid (List.replicate 63 (byte 97)) = true ∧
    labelValid (List.replicate 64 (byte 97)) = false := by decide +kernel

example : hostName (List.replicate 63 (byte 97)) = true := by decide +kernel

example : nameValid [List.replicate 63 (byte 97), List.replicate 63 (byte 97),
      List.replicate 63 (byte 97), List.replicate 61 (byte 97)] = true ∧
    nameValid [List.replicate 63 (byte 97), List.replicate 63 (byte 97),
      List.replicate 63 (byte 97), List.replicate 62 (byte 97)] = false := by decide +kernel

example : sniHostName (text "example.com") = true ∧
    sniHostName (text "xn--bcher-kva.example") = true ∧
    sniHostName (text "example.com.") = false ∧ sniHostName (text "192.0.2.1") = false ∧
    sniHostName (text "[2001:db8::1]") = false ∧ sniHostName [] = false ∧
    sniHostName (text "-a.example") = false ∧ hostName (text "a..b") = false := by decide +kernel

example : sniListValid [⟨byte 0, text "example.com"⟩] = true ∧
    sniListValid [⟨byte 0, text "a"⟩, ⟨byte 0, text "b"⟩] = false ∧
    sniListValid [] = false := by decide +kernel

example : caseEqual (text "WWW.Example.Com") (text "www.example.com") = true := by decide +kernel

example : httpHost (text "www.example.org") = true ∧
    httpHost (text "[2001:db8::1]:443") = true ∧
    httpHost (text "a_b:80") = true ∧ httpHost (text "a%2Eb:") = true ∧
    httpHost [] = true ∧ httpUriHost [] = false ∧
    httpHost (text "user@example.org") = false ∧
    httpHost (text "example.org/path") = false ∧
    httpHost (text "[::1]junk") = false ∧ httpHost (text "[:::]") = false ∧
    regName (text "a%0") = false := by decide +kernel

example : ipv6 (text "::ffff:192.0.2.1") = true ∧
    ipv6 (text "192.0.2.1::") = false ∧
    ipLiteral (text "[v1.a:b]") = true ∧ ipLiteral (text "[v1.%41]") = false := by decide +kernel

example : sameRegName .percentNormalized (text "%65XAMPLE.org") (text "example.org") = true ∧
    sameRegName .percentNormalized (text "a%2Fb") (text "a/b") = false ∧
    sameRegName .caseOnly (text "%65xample.org") (text "example.org") = false := by decide +kernel

example : WildcardPosition wholeLeftmost (labels (text "*.example.com")) = true ∧
    WildcardPosition wholeLeftmost (labels (text "bar.*.example.net")) = false ∧
    WildcardPosition wholeLeftmost (labels (text "baz*.example.net")) = false ∧
    WildcardPosition { wholeLeftmost with partialLabel := true }
      (labels (text "baz*.example.net")) = true ∧
    WildcardPosition { wholeLeftmost with partialLabel := true }
      (labels (text "xn--b*.example.net")) = false := by decide +kernel

example : StarExpansion (text "baz*") (text "baz1") :=
  StarExpansion.single (text "baz") [] (text "1") (by decide +kernel) (by decide +kernel)

example : StarExpansion (text "*baz") (text "foobaz") :=
  StarExpansion.single [] (text "baz") (text "foo") (by decide +kernel) (by decide +kernel)

example : StarExpansion (text "b*z") (text "buzz") :=
  StarExpansion.single (text "b") (text "z") (text "uz") (by decide +kernel) (by decide +kernel)

/-- RFC 6125 section 6.4.4: even an unsupported SRV identifier blocks a
matching CN; no supported application-specific identifier is needed. -/
example : dnsIdMatch wholeLeftmost (text "WWW.Example.Com") (text "www.example.com") ∧
    ¬ commonNameMatch wholeLeftmost true ⟨false, true, false, false⟩
      (text "WWW.Example.Com") (text "www.example.com") := by
  exact ⟨exact_dnsId_example, no_commonName_with_srvId _ _ _ _ _ _ _⟩

/-- RFC 6125 section 6.4.4: absence of blocking identifiers permits the
configured fallback, including when only unsupported application types exist. -/
example : commonNameMatch wholeLeftmost true ⟨false, false, false, false⟩
    (text "WWW.Example.Com") (text "www.example.com") := by
  exact ⟨rfl, rfl, exact_dnsId_example⟩

example : ¬ commonNameMatch wholeLeftmost false ⟨false, false, false, false⟩
    (text "WWW.Example.Com") (text "www.example.com") := by
  simp [commonNameMatch]

#print axioms caseEqual_refl
#print axioms sameName_refl
#print axioms StarExpansion.identity
#print axioms StarExpansion.single
#print axioms wildcard_dnsId_example
#print axioms wildcard_does_not_span_labels
#print axioms oversized_wildcard_rejected
#print axioms wildcard_does_not_match_parent
#print axioms no_commonName_with_dnsId
#print axioms no_commonName_with_srvId
#print axioms no_commonName_with_uriId
#print axioms no_commonName_with_supported_applicationId
#print axioms exact_dnsId_example

end DomainNames

end
