import Asn1.Witnesses.Fixtures
import Charsets.Iso2022
import Charsets.PrepFacts
import Charsets.Repertoire
import X509.Witnesses.Fixtures

section

namespace X509Spec
open Classical
export Asn1Spec (digits2 digits4 utf8Encode Oid StringKind Node Node.prim Node.cons Node.tag Node.encode Node.encodeAll Node.IsDer Tag Tag.univ
  Tag.ctx TagClass SetOfOrder lexLe)
export Charsets.Iso2022 (held)
noncomputable section
/-- RFC 5280 Appendix C.1: serial seventeen, RSA exponent 65537, and
validity from April 30, 2004 to April 30, 2005 at 14:25:34 UTC. -/
example : (intDer 17).encode = [0x02, 0x01, 0x11] ∧
    (intDer 65537).encode = [0x02, 0x03, 0x01, 0x00, 0x01] ∧
    (Validity.der ⟨.utc ⟨2004, 4, 30, 14, 25, 34, []⟩,
      .utc ⟨2005, 4, 30, 14, 25, 34, []⟩⟩).encode =
      [0x30, 0x1E, 0x17, 0x0D] ++ "040430142534Z".toUTF8.toList ++
      [0x17, 0x0D] ++ "050430142534Z".toUTF8.toList := by
  decide +kernel

/-- RFC 5280 Appendix C.1: critical keyCertSign/cRLSign and CA constraints. -/
example :
    (Extension.der ⟨oidKeyUsage, true,
      (ExtValue.keyUsage [false, false, false, false, false, true, true]).der.encode⟩).encode =
      [0x30, 0x0E, 0x06, 0x03, 0x55, 0x1D, 0x0F, 0x01, 0x01, 0xFF,
       0x04, 0x04, 0x03, 0x02, 0x01, 0x06] ∧
    (Extension.der ⟨oidBasicConstraints, true,
      (ExtValue.basicConstraints true none).der.encode⟩).encode =
      [0x30, 0x0F, 0x06, 0x03, 0x55, 0x1D, 0x13, 0x01, 0x01, 0xFF,
       0x04, 0x05, 0x30, 0x03, 0x01, 0x01, 0xFF] := by
  decide +kernel

/-- RFC 5280 Appendix C.2: the mailbox SAN in the RSA end-entity example. -/
example : (ExtValue.subjectAltName [.rfc822Name "end.entity@example.com".toUTF8.toList]).der.encode =
    [0x30, 0x18, 0x81, 0x16] ++ "end.entity@example.com".toUTF8.toList := by
  decide +kernel

/-- RFC 5280 Appendix C.3: subject and issuer URI SANs in the DSA example. -/
example :
    (ExtValue.subjectAltName [.uniformResourceIdentifier
      "http://www.example.com/users/DSAendentity.html".toUTF8.toList]).der.encode =
      [0x30, 0x30, 0x86, 0x2E] ++ "http://www.example.com/users/DSAendentity.html".toUTF8.toList ∧
    (ExtValue.issuerAltName [.uniformResourceIdentifier
      "http://www.example.com".toUTF8.toList]).der.encode =
      [0x30, 0x18, 0x86, 0x16] ++ "http://www.example.com".toUTF8.toList := by
  decide +kernel

/-- RFC 5280 section 4.2.1.10: 192.0.2.0/24 as address and mask octets. -/
example :
    (GeneralName.iPAddress [192, 0, 2, 0, 255, 255, 255, 0]).der.encode =
      [0x87, 0x08, 192, 0, 2, 0, 255, 255, 255, 0] := by
  decide +kernel

end
namespace MailExamples
end MailExamples
end X509Spec

end

section

namespace X509Spec.Path.Examples
/-- The TLS contract is satisfiable: a one-certificate client path,
presented as the exact DER of its leaf, authenticates against a store
holding its issuer's key. -/
theorem tls_client_authenticated (U : Charsets.Idna.Ucd) :
    ∃ (policy : Config) (store : TlsCertificate.TrustStore) (time : DateTime) (entries : List Bytes)
      (result : Result), TlsCertificate.Authenticated U policy store time .client entries result := by
  obtain ⟨result, ok, _⟩ := accepts_at_notAfter
  have noExtensions (v : ExtValue) : ¬ leaf.HasV v := by
    rintro ⟨_, _, member, _⟩
    simp [Parsed.pairs, leaf] at member
  refine ⟨config, ⟨[anchor], []⟩, day 2, [leaf.encode], result, anchor, candidate,
    ⟨List.mem_singleton_self _, [], rfl, rfl, by simp [candidate]⟩, validate_ok_iff.mp ok, trivial,
    fun bs has => absurd has (noExtensions _), fun purposes has => absurd has (noExtensions _)⟩

/-- No path built from the leaf alone authenticates under `revokedConfig`,
for any peer and at any time: every such path ends at a target whose
encoding is the leaf's, and the status source reports that target revoked. -/
theorem revoked_leaf_unauthenticated (U : Charsets.Idna.Ucd) (time : DateTime)
    (peer : TlsCertificate.Peer) :
    ¬ ∃ result, TlsCertificate.Authenticated U revokedConfig ⟨[anchor], []⟩ time peer
      [leaf.encode] result := by
  rintro ⟨result, _, path, ⟨_, rest, entries, _, inStore⟩, ⟨_, processed⟩, _, _⟩
  obtain ⟨same, restNil⟩ := List.cons.inj entries
  subst restNil
  obtain ⟨intermediates, target⟩ := path
  cases intermediates with
  | cons ca _ =>
    rcases inStore ca (List.mem_cons_self ..) with absent | absent <;> simp at absent
  | nil =>
    cases processed with
    | target basic _ =>
      have status := basic.2.2.2.2.1
      simp only [Parsed.encode] at same
      simp [revocationOk, revokedConfig, Parsed.encode, ← same] at status

theorem ignores_issuer_alt_name (U : Charsets.Idna.Ucd) :
    ¬ (TlsCertificate.Peer.serverDns "www.example.com".toUTF8.toList).matches U
      (withExtensions leaf [.issuerAltName [.dNSName dnsName]]) := by
  rintro ⟨_, _, _, _, _, _, ⟨names, ⟨_, extension, member, _⟩, _⟩, _⟩
  have different : ExtnContent.known (ExtValue.issuerAltName [.dNSName dnsName]) ≠
      ExtnContent.known (ExtValue.subjectAltName names) := by simp
  exact different (congrArg Prod.snd (List.mem_singleton.mp member).symm)

theorem empty_permitted_subtree_rejects_target :
    let restricted := { config with permitted := fun form => if form = .dNSName then some [] else none }
    ¬ namesAllowed restricted (initialState config anchor candidate) dnsLeaf true := by
  intro restricted allowed
  rcases allowed with ⟨_, impossible⟩ | ⟨initial, _⟩
  · cases impossible
  · have present : dnsLeaf.ConstrainedName (.dNSName dnsName) := Or.inr (Or.inl dnsLeafName)
    obtain ⟨subtree, absent, _⟩ := initial.1 _ present [] rfl
    exact List.not_mem_nil absent

theorem path_length_zero_rejects_non_self_issued_ca :
    let state := { initialState config anchor candidate with remaining := 0 }
    let ca := withExtensions leaf [.basicConstraints true none]
    checkIntermediate config state ca = .error .pathLength := by
  intro state ca
  have mapping : mappingsOk ca := by
    simp [mappingsOk, policyMappings, extensionValues, ca, withExtensions]
  have authorized : caAuthorized config ca :=
    Or.inl ⟨rfl, none, false, _, List.mem_singleton_self _, rfl⟩
  have cannotContinue : ¬ pathLengthOk config state ca := by
    rintro (selfIssued | remaining)
    · obtain ⟨_, matchName⟩ := selfIssued
      have matchRdn := matchName 0 (by decide)
      obtain ⟨_, attrs⟩ := matchRdn
      obtain ⟨found, member, _, same⟩ := attrs _ (List.mem_singleton_self _)
      change found ∈ [⟨oidDomainComponent, Str.der ⟨.ia5, [108]⟩⟩] at member
      obtain rfl := List.mem_singleton.mp member
      change NameMatching.valueMatch matching oidDomainComponent
        (Str.der ⟨.ia5, [114]⟩) (Str.der ⟨.ia5, [108]⟩) at same
      unfold NameMatching.valueMatch at same
      rw [ite_eq_left (Or.inl rfl)] at same
      obtain ⟨issuer, subject, issuerDer, subjectDer, equal⟩ := same
      have issuerBytes : [114] = issuer := congrArg Str.content (Str.der_injective issuerDer)
      have subjectBytes : [108] = subject := congrArg Str.content (Str.der_injective subjectDer)
      subst issuer
      subst subject
      have mismatch : ¬ CiEq (Bytes.codes [114]) (Bytes.codes [108]) := by
        simp [CiEq, Bytes.codes, foldCase, isUpper]
      exact mismatch equal
    · exact Nat.not_lt_zero _ remaining
  simp [checkIntermediate, mapping, authorized, cannotContinue]

/-- The example's signature policy accepts only the Ed25519 identifier. -/
theorem config_signature_oid {alg key tbs signature}
    (accepted : config.signature alg key tbs signature) : alg.algorithm = ⟨[1, 3, 101, 112]⟩ :=
  accepted.1

/-- RFC 8446 section 4.4.2.4 with RFC 5280 section 6: the path of
`accepts_at_notAfter` authenticates the leaf, sent alone, as a TLS client
certificate when the example anchor is in the trust store. -/
theorem tls_client_leaf_authenticated (U : Charsets.Idna.Ucd) :
    ∃ result, TlsCertificate.Authenticated U config ⟨[anchor], []⟩ (day 2) .client
      [leaf.encode] result := by
  obtain ⟨result, validated, _⟩ := accepts_at_notAfter
  refine ⟨result, anchor, candidate, ⟨List.mem_singleton_self _, [], rfl, rfl, ?_⟩,
    validate_ok_iff.mp validated, trivial, ?_, ?_⟩
  · intro ca member
    simp [candidate] at member
  · intro bs has
    simp [candidate, leaf, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs] at has
  · intro purposes has
    simp [candidate, leaf, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs] at has


/-- RFC 8446 section 4.4.2.4 with RFC 5280 section 6 and RFC 6125: the
server leaf, sent alone, authenticates as the TLS server at 192.0.2.1 when
the example anchor is in the trust store: a valid path from the anchor, a
subjectAltName with that address, and no key usage or extended key usage
that forbids signing for server authentication. -/
theorem tls_server_leaf_authenticated (U : Charsets.Idna.Ucd) :
    ∃ result, TlsCertificate.Authenticated U serverConfig ⟨[anchor], []⟩ (day 2)
      (.serverIp serverAddress) [serverLeaf.encode] result := by
  obtain ⟨result, validated⟩ := server_accepts
  refine ⟨result, anchor, serverCandidate, ⟨List.mem_singleton_self _, [], rfl, rfl, ?_⟩,
    validate_ok_iff.mp validated, ⟨Or.inl rfl, [.iPAddress serverAddress],
      ⟨false, ⟨oidSubjectAltName, false, serverAltName.der.encode⟩,
        by change _ ∈ serverLeaf.pairs; rw [serverPairs]; exact List.mem_singleton_self _, rfl⟩,
      List.mem_singleton_self _⟩, ?_, ?_⟩
  · intro ca member
    simp [serverCandidate] at member
  · intro bs has
    cases serverHasV has
  · intro purposes has
    cases serverHasV has

end X509Spec.Path.Examples

end
