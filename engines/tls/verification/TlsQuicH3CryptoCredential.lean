import TlsQuicH3CryptoSignature

namespace TlsEngine.QuicExample.H3.Credential

open X509Spec X509Spec.Path

def publicOctets : Tls.Bytes := asTls CryptoSpec.ed25519Test1Pub

def publicBits : List Bool := publicOctets.flatMap Asn1Spec.octetBits

def leaf : Parsed :=
  { Examples.serverLeaf with cert :=
    { Examples.serverLeaf.cert with tbsCertificate :=
      { Examples.serverLeaf.tbs with subjectPublicKeyInfo :=
        { Examples.serverLeaf.tbs.subjectPublicKeyInfo with subjectPublicKey := publicBits } } } }

def policy : X509Spec.Path.Config :=
  { Examples.serverConfig with
    signature := fun alg key tbs signature =>
      tbs = leaf.tbs.der.encode ∧
      Examples.serverConfig.signature alg key Examples.serverLeaf.tbs.der.encode signature
    revocation := .requireGood fun atTime issuer publicKey signedCert =>
      if signedCert.der.encode = leaf.encode then
        match Examples.serverConfig.revocation with
        | .requireGood status => status atTime issuer publicKey Examples.serverLeaf.cert
        | .unchecked => .unknown
      else .unknown }

set_option maxRecDepth 10000

theorem leaf_syntax : leaf.cert.Syntax := by
  obtain ⟨o1, o2, o3, n1, n2, t1, t2, ext, wf⟩ := Examples.serverLeafSyntax
  refine ⟨o1, o2, o3, n1, n2, t1, t2, ext, ?_⟩
  cases wf with
  | cons _ children _ =>
    have oldTbs := children Examples.serverLeaf.tbs.der (by simp [Parsed.tbs])
    have alg := children Examples.serverLeaf.cert.signatureAlgorithm.der
      (by simp)
    have sig := children (bitsDer Examples.serverLeaf.cert.signatureValue)
      (by simp)
    cases oldTbs with
    | cons _ fields _ =>
      change ∀ d ∈ [Der.cons (tC 0) [intDer 2], intDer 1,
        Examples.serverLeaf.tbs.signature.der, Examples.serverLeaf.tbs.issuer.der,
        Examples.serverLeaf.tbs.validity.der, Examples.serverLeaf.tbs.subject.der,
        Examples.serverLeaf.tbs.subjectPublicKeyInfo.der,
        Der.cons (tC 3) [seqDer (Examples.serverLeaf.extensions.map Extension.der)]], d.WF at fields
      have oldKey := fields Examples.serverLeaf.tbs.subjectPublicKeyInfo.der (by simp)
      have keyAlg : Examples.serverLeaf.tbs.subjectPublicKeyInfo.algorithm.der.WF := by
        cases oldKey with
        | cons _ keyFields _ => exact keyFields _ (by simp)
      have keyBits : (bitsDer publicBits).WF :=
        Der.WF.prim (by unfold LengthEncodable; decide +kernel) (fun _ => ⟨publicBits, rfl⟩)
      have newKey : leaf.tbs.subjectPublicKeyInfo.der.WF :=
        Der.WF.cons (by unfold LengthEncodable; decide +kernel) (by
          intro d member
          change d ∈ [Examples.serverLeaf.tbs.subjectPublicKeyInfo.algorithm.der,
            bitsDer publicBits] at member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact keyAlg
          · exact keyBits)
          (by simp [ConsOk, tU, universalConstructed])
      apply Der.WF.cons (by unfold LengthEncodable; decide +kernel) ?_
        (by simp [ConsOk, tU, universalConstructed])
      change ∀ d ∈ [leaf.tbs.der, Examples.serverLeaf.cert.signatureAlgorithm.der,
        bitsDer Examples.serverLeaf.cert.signatureValue], d.WF
      intro d member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · apply Der.WF.cons (by unfold LengthEncodable; decide +kernel) ?_
          (by simp [ConsOk, tU, universalConstructed])
        change ∀ d ∈ [Der.cons (tC 0) [intDer 2], intDer 1,
          Examples.serverLeaf.tbs.signature.der, Examples.serverLeaf.tbs.issuer.der,
          Examples.serverLeaf.tbs.validity.der, Examples.serverLeaf.tbs.subject.der,
          leaf.tbs.subjectPublicKeyInfo.der,
          Der.cons (tC 3) [seqDer (Examples.serverLeaf.extensions.map Extension.der)]], d.WF
        intro d member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact newKey | exact fields _ (by simp)
      · exact alg
      · exact sig

#print axioms leaf_syntax

noncomputable def result : Result :=
  targetResult policy (initialState policy Examples.anchor ⟨[], leaf⟩) leaf
    (certificatePolicies policy (initialState policy Examples.anchor ⟨[], leaf⟩) leaf true)

theorem leaf_validates :
    Validates policy Examples.anchor (Examples.day 2) ⟨[], leaf⟩ result := by
  obtain ⟨result, accepted⟩ := Examples.server_accepts
  have old := validate_ok_iff.mp accepted
  obtain ⟨inputs, processed⟩ := old
  change Processes Examples.serverConfig (Examples.day 2)
    (initialState Examples.serverConfig Examples.anchor ⟨[], Examples.serverLeaf⟩)
    ⟨[], Examples.serverLeaf⟩ result at processed
  cases processed with
  | target basic target =>
    refine ⟨⟨inputs.1, by simp [Candidate.certificates], ?_⟩,
      Processes.target ?_ target⟩
    · simp [Candidate.certificates, Examples.anchor, TrustAnchor.encoding]
    · obtain ⟨cert, issuer, signed, time, status, names, explicit⟩ := basic
      refine ⟨⟨⟨leaf_syntax, cert.1.2⟩, cert.2.1, ?_⟩, issuer,
        ⟨signed.1, rfl, signed.2⟩, time, ?_, names, explicit⟩
      · intro rule
        have oldRule := cert.2.2 rule
        cases rule <;> exact oldRule
      · change (if leaf.cert.der.encode = leaf.encode then _ else _) = RevocationStatus.good
        simp only [Parsed.encode, ↓reduceIte]
        exact status

#print axioms leaf_validates

theorem leaf_authenticated :
    TlsCertificate.Authenticated policy quicStore (Examples.day 2)
      (.serverIp Examples.serverAddress) [leaf.encode] result := by
  refine ⟨Examples.anchor, ⟨[], leaf⟩,
    ⟨List.mem_singleton_self _, [], rfl, rfl, by simp⟩, leaf_validates, ?_, ?_⟩
  · refine ⟨Or.inl rfl, [.iPAddress Examples.serverAddress],
      ⟨false, ⟨oidSubjectAltName, false, Examples.serverAltName.der.encode⟩,
        List.mem_singleton_self _, rfl⟩, List.mem_singleton_self _⟩
  · constructor
    · intro bs has
      obtain ⟨_, e, member, _⟩ := has
      change (e, ExtnContent.known (.keyUsage bs)) ∈
        [(⟨oidSubjectAltName, false, Examples.serverAltName.der.encode⟩,
          ExtnContent.known Examples.serverAltName)] at member
      simp [Examples.serverAltName] at member
    · intro purposes has
      obtain ⟨_, e, member, _⟩ := has
      change (e, ExtnContent.known (.extKeyUsage purposes)) ∈
        [(⟨oidSubjectAltName, false, Examples.serverAltName.der.encode⟩,
          ExtnContent.known Examples.serverAltName)] at member
      simp [Examples.serverAltName] at member

#print axioms leaf_authenticated

theorem public_key_octets :
    (bitContent leaf.tbs.subjectPublicKeyInfo.subjectPublicKey).drop 1 =
      asTls (CryptoSpec.ed25519PublicKey h3SigningSeed) := by
  rw [h3Signing_publicKey]
  decide +kernel

#print axioms public_key_octets

open Classical in
noncomputable def service (time : DateTime) (peer : TlsCertificate.Peer) (entries : List Bytes) :
    Except Failure Result :=
  if TlsCertificate.Authenticated policy quicStore time peer entries result then .ok result
  else HandshakeExample.x509Service policy quicStore time peer entries

theorem service_accepted :
    service (Examples.day 2) (.serverIp Examples.serverAddress) [leaf.encode] = .ok result := by
  simp only [service, leaf_authenticated, ↓reduceIte]

theorem result_public_key : result.publicKey = leaf.tbs.subjectPublicKeyInfo := rfl

theorem service_ok : TlsCertificate.ServiceOk policy quicStore service where
  sound time peer entries found checked := by
    unfold service at checked
    split at checked
    · cases checked
      assumption
    · exact (HandshakeExample.x509Service_ok policy quicStore).sound _ _ _ _ checked
  complete time peer entries found := by
    unfold service
    split
    · exact ⟨result, rfl⟩
    · exact (HandshakeExample.x509Service_ok policy quicStore).complete _ _ _ found
  failure time peer entries failure checked := by
    unfold service at checked
    split at checked
    · cases checked
    · exact (HandshakeExample.x509Service_ok policy quicStore).failure _ _ _ _ checked

#print axioms service_accepted
#print axioms result_public_key
#print axioms service_ok

end TlsEngine.QuicExample.H3.Credential
