import Asn1ProtoSpec
import X509ProtoSpec
import KeysProtoSpec
import TlsProtoSpec

/-! DER wire agreement. Conversions preserve classes, tag numbers, primitive
contents and constructed children. This does not equate format-specific
certificate validation with private-key validation. -/

namespace CertificateAgreement

def x509Class : X509Spec.TagClass → Asn1Spec.TagClass
  | .universal => .universal
  | .application => .application
  | .context => .contextSpecific
  | .priv => .«private»

def keysClass : Keys.TagClass → Asn1Spec.TagClass
  | .universal => .universal
  | .application => .application
  | .contextSpecific => .contextSpecific
  | .private_ => .«private»

def x509Tag (t : X509Spec.Tag) : Asn1Spec.Tag := ⟨x509Class t.cls, t.num⟩

theorem x509_base128 (n : Nat) : Asn1Spec.base128 n = X509Spec.base128 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Asn1Spec.base128, X509Spec.base128]
      by_cases small : n < 128
      · rw [ite_eq_left small, dite_eq_left small]
      · rw [ite_eq_right small, dite_eq_right small, ih (n / 128) (by omega)]

theorem keys_base128 (n : Nat) : Asn1Spec.base128 n = Keys.base128 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Asn1Spec.base128, Keys.base128]
      by_cases small : n < 128
      · rw [ite_eq_left small, dite_eq_left small]
      · rw [ite_eq_right small, dite_eq_right small, ih (n / 128) (by omega)]

theorem x509_base256 (n : Nat) : Asn1Spec.base256 n = X509Spec.be256 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Asn1Spec.base256, X509Spec.be256]
      by_cases small : n < 256
      · rw [ite_eq_left small, dite_eq_left small]
      · rw [ite_eq_right small, dite_eq_right small, ih (n / 256) (by omega)]

theorem keys_base256 (n : Nat) : Asn1Spec.base256 n = Keys.base256 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Asn1Spec.base256, Keys.base256]
      by_cases small : n < 256
      · rw [ite_eq_left small, dite_eq_left small]
      · rw [ite_eq_right small, dite_eq_right small, ih (n / 256) (by omega)]

theorem x509_continuation (digits : List Nat) :
    Asn1Spec.markContinuation digits = (X509Spec.setHigh digits).map UInt8.ofNat := by
  induction digits with
  | nil => rfl
  | cons d digits ih => cases digits <;> simp [Asn1Spec.markContinuation, X509Spec.setHigh, ih]

theorem keys_continuation (digits : List Nat) :
    Asn1Spec.markContinuation digits = Keys.continued digits := by
  induction digits with
  | nil => rfl
  | cons d digits ih => cases digits <;> simp [Asn1Spec.markContinuation, Keys.continued, ih]

theorem x509_identifier (tag : X509Spec.Tag) (constructed : Bool) :
    Asn1Spec.identifierOctets (x509Tag tag) constructed =
      (X509Spec.identOctets tag constructed).map UInt8.ofNat := by
  have cls : (x509Class tag.cls).bits * 64 = tag.cls.bits := by cases tag.cls <;> rfl
  simp only [Asn1Spec.identifierOctets, x509Tag, cls, X509Spec.identOctets]
  split <;> simp [x509_base128, x509_continuation]

theorem keys_identifier (cls : Keys.TagClass) (tag : Nat) (constructed : Bool) :
    Asn1Spec.identifierOctets ⟨keysClass cls, tag⟩ constructed = Keys.encodeTag cls constructed tag := by
  have bits : (keysClass cls).bits = cls.bits := by cases cls <;> rfl
  simp only [Asn1Spec.identifierOctets, Keys.encodeTag, bits]
  split <;> simp [keys_base128, keys_continuation]

theorem x509_length (n : Nat) :
    Asn1Spec.lengthOctets n = (X509Spec.lengthOctets n).map UInt8.ofNat := by
  simp only [Asn1Spec.lengthOctets, X509Spec.lengthOctets, ← x509_base256]
  by_cases small : n ≤ 127 <;> simp [small, show (n < 128 ↔ n ≤ 127) by omega]

theorem keys_length (n : Nat) :
    Keys.derLength n = if (Asn1Spec.base256 n).length ≤ 126 then some (Asn1Spec.lengthOctets n) else none := by
  simp only [Keys.derLength, Asn1Spec.lengthOctets, ← keys_base256]
  by_cases small : n < 128
  · have digits : Asn1Spec.base256 n = [n] := by rw [Asn1Spec.base256, ite_eq_left (by omega)]
    simp [small, digits, show n ≤ 127 by omega]
  · have large : ¬ n ≤ 127 := by omega
    simp [small, large]

theorem keys_length_output (n : Nat) (bytes : List UInt8) (emitted : Keys.derLength n = some bytes) :
    bytes = Asn1Spec.lengthOctets n := by
  have exactLength := keys_length n
  rw [emitted] at exactLength
  split at exactLength
  · exact Option.some.inj exactLength
  · cases exactLength

mutual
def keysNode : Keys.Tlv → Asn1Spec.Node
  | .prim cls tag bytes => .prim ⟨keysClass cls, tag⟩ bytes
  | .cons cls tag children => .cons ⟨keysClass cls, tag⟩ (keysNodes children)
def keysNodes : List Keys.Tlv → List Asn1Spec.Node
  | [] => []
  | child :: children => keysNode child :: keysNodes children
end

mutual
/-- Every complete private-key TLV encoding is the shared ASN.1 tree's
encoding, with all constructed contents in their original order. -/
theorem keys_encoding (node : Keys.Tlv) (bytes : List UInt8) (emitted : node.der = some bytes) :
    (keysNode node).encode = bytes := by
  cases node with
  | prim cls tag contents =>
      cases length : Keys.derLength contents.length with
      | none => simp [Keys.Tlv.der, length] at emitted
      | some header =>
          have hdr := keys_length_output contents.length header length
          simp only [Keys.Tlv.der, length, bind, Option.bind, pure, Option.some.injEq] at emitted
          rw [← emitted, hdr, ← keys_identifier]
          rfl
  | cons cls tag children =>
      cases body : Keys.Tlv.derList children with
      | none => simp [Keys.Tlv.der, body] at emitted
      | some contents =>
          have childrenEq := keys_encodings children contents body
          cases length : Keys.derLength contents.length with
          | none => simp [Keys.Tlv.der, body, length] at emitted
          | some header =>
              have hdr := keys_length_output contents.length header length
              simp only [Keys.Tlv.der, body, length, bind, Option.bind, pure, Option.some.injEq] at emitted
              rw [← emitted, hdr, ← keys_identifier]
              simp only [keysNode, Asn1Spec.Node.encode, childrenEq]
theorem keys_encodings (nodes : List Keys.Tlv) (bytes : List UInt8)
    (emitted : Keys.Tlv.derList nodes = some bytes) :
    Asn1Spec.Node.encodeAll (keysNodes nodes) = bytes := by
  cases nodes with
  | nil =>
      change [] = bytes
      simpa only [Keys.Tlv.derList, Option.some.injEq] using emitted
  | cons node nodes =>
      cases head : node.der with
      | none => simp [Keys.Tlv.derList, head] at emitted
      | some first =>
          cases tail : Keys.Tlv.derList nodes with
          | none => simp [Keys.Tlv.derList, head, tail] at emitted
          | some rest =>
              simp only [Keys.Tlv.derList, head, tail, bind, Option.bind, pure, Option.some.injEq] at emitted
              rw [← emitted]
              simp only [keysNodes, Asn1Spec.Node.encodeAll,
                keys_encoding node first head, keys_encodings nodes rest tail]
end

mutual
def x509Node : X509Spec.Der → Asn1Spec.Node
  | .prim tag bytes => .prim (x509Tag tag) bytes
  | .cons tag children => .cons (x509Tag tag) (x509Nodes children)
def x509Nodes : List X509Spec.Der → List Asn1Spec.Node
  | [] => []
  | child :: children => x509Node child :: x509Nodes children
end

mutual
theorem x509_encoding (node : X509Spec.Der) : (x509Node node).encode = node.encode := by
  cases node with
  | prim tag bytes =>
      simp only [x509Node, Asn1Spec.Node.encode, x509_identifier, x509_length,
        X509Spec.Der.encode, X509Spec.tlv, List.map_append, List.append_assoc]
  | cons tag children =>
      simp only [x509Node, Asn1Spec.Node.encode, x509_encodings children,
        x509_identifier, x509_length, X509Spec.Der.encode, X509Spec.tlv,
        List.map_append, List.append_assoc]
theorem x509_encodings (nodes : List X509Spec.Der) :
    Asn1Spec.Node.encodeAll (x509Nodes nodes) = X509Spec.Der.encodeAll nodes := by
  cases nodes with
  | nil => rfl
  | cons node nodes =>
      simp only [x509Nodes, Asn1Spec.Node.encodeAll, X509Spec.Der.encodeAll,
        x509_encoding node, x509_encodings nodes]
end

/-- Teletex decoding and encoding use exactly the shared register contract,
including control-function identity and the DER coding check. -/
theorem x509_teletex (bytes : List UInt8) (characters : List Charsets.Iso2022.Elem) :
    X509Spec.teletexChars bytes = some characters ↔ Asn1Spec.TeletexContent bytes characters :=
  X509Spec.teletexChars_eq_some_iff bytes characters

theorem keys_teletex (bytes : List UInt8) :
    Keys.RegisterString .der Charsets.Iso2022.held Charsets.Iso2022.teletex bytes ↔
      ∃ characters, Asn1Spec.TeletexContent bytes characters := Iff.rfl

/-- TLS's OCSP responder-by-name accepts the exact shared DER encoding. -/
theorem tls_responder_name (name : X509Spec.DName) (valid : name.Syntax) (wf : name.der.WF) :
    Tls.OcspResponderId (Asn1Spec.Node.encode (x509Node
      (.cons (X509Spec.tC 1) [name.der]))) := by
  rw [x509_encoding]
  exact Or.inl ⟨name, valid, wf, rfl⟩

/-- A syntactically valid v3 certificate encoded through the ASN.1 adapter
meets TLS's actual certificate-format predicate. Path trust is separate. -/
theorem tls_certificate (certificate : X509Spec.Certificate) (valid : certificate.Syntax)
    (version : certificate.tbsCertificate.version = 2) :
    Tls.DerX509v3 (Asn1Spec.Node.encode (x509Node certificate.der)) := by
  rw [x509_encoding]
  exact ⟨certificate, ⟨valid, rfl⟩, version⟩

theorem tls_public_key (key : X509Spec.SubjectPublicKeyInfo)
    (algorithm : X509Spec.OidValid key.algorithm.algorithm) (wf : key.der.WF) :
    Tls.DerSubjectPublicKeyInfo (Asn1Spec.Node.encode (x509Node key.der)) := by
  rw [x509_encoding]
  exact ⟨key, algorithm, wf, rfl⟩

#print axioms x509_encoding
#print axioms keys_identifier
#print axioms keys_length
#print axioms keys_encoding
#print axioms x509_teletex
#print axioms tls_responder_name
#print axioms tls_certificate
#print axioms tls_public_key

end CertificateAgreement
