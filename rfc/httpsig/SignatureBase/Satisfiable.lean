module

public import SignatureBase.Crypto
import all SignatureBase
import all SignatureBase.Verification
import all SignatureBase.Crypto
import all StructuredFields

/-!
# RFC 9421 is satisfiable, and its do-nothing behaviours fail it

The witness is the RFC's own Appendix B.2.6: the test request, signed with
`test-key-ed25519` under the label `sig-b26`. A signer that applies §3.1
(`Creates`) produces exactly the signature the RFC prints, and a verifier that
uses the registry (`Verifier.UsesRegistry`) accepts the message carrying it,
with real Ed25519 (RFC 8032 §§5.1.6–5.1.7 from the crypto specification). The
same message with a changed method is refused. Appendix B.2.5 (HMAC-SHA256)
is reproduced the same way.

The do-nothing behaviours fail: a signer that sends no signature value does
not create one (`emptySignature_fails`), and a verifier whose HTTP_VERIFY
accepts every signature does not use the registry (`acceptAll_fails`).

All facts about the example are computed by the kernel (`decide +kernel`).
-/

public section

namespace SignatureBase.Satisfiable

open CryptoSpec

/- States no RFC rule: the octets of an ASCII string. -/
def octets (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

/- RFC text (verbatim):
RFC 9421 B.2:
     For requests, this test-request message is used:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18

     {"hello": "world"}
-/
def testControl : Request :=
  { method := "POST"
    host := some "example.com"
    path := some "/foo"
    «query» := some "param=Value&Pet=dog" }

def testHeaders : FieldLines :=
  [("Host", octets "example.com"), ("Date", octets "Tue, 20 Apr 2021 02:07:55 GMT"), ("Content-Type", octets "application/json"), ("Content-Digest", octets ("sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T" ++ "aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:")), ("Content-Length", octets "18")]

def testRequest : Message :=
  { control := .request testControl
    headers := testHeaders }

/- RFC text (verbatim):
RFC 9421 B.1.4:
     The same public and private key pair in JWK format:

     {
       "kty": "OKP",
       "crv": "Ed25519",
       "kid": "test-key-ed25519",
       "d": "n4Ni-HpISpVObnQMW0wOhCKROaIKqKtW_2ZYb2p9KcU",
       "x": "JrQLj5P_89iXES9-vFgrIy29clF9CC_oPPsw3c5D0bs"
     }
-/
def edPrivate : Wire.Bytes := hex "9f8362f87a484a954e6e740c5b4c0e84229139a20aa8ab56ff66586f6a7d29c5"
def edPublic : Wire.Bytes := hex "26b40b8f93fff3d897112f7ebc582b232dbd72517d082fe83cfb30ddce43d1bb"

/- RFC text (verbatim):
RFC 9421 B.2.6:
     This results in the following Signature-Input and Signature header
     fields being added to the message under the label sig-b26:

     NOTE: '\' line wrapping per RFC 8792

     Signature-Input: sig-b26=("date" "@method" "@path" "@authority" \
       "content-type" "content-length");created=1618884473\
       ;keyid="test-key-ed25519"
     Signature: sig-b26=:wqcAqbmYJ2ji2glfAMaRy4gruYYnx2nEFN2HN6jrnDnQCK1\
       u02Gb04v9EDgwUPiu4A0w6vuQv5lIp5WPpBKRCw==:
-/
def b26Input : Input :=
  { components := plainComponents ["date", "@method", "@path", "@authority", "content-type",
      "content-length"]
    metadata := [("created", .integer 1618884473), ("keyid", .string "test-key-ed25519".toList)] }

def b26Signature : List UInt8 :=
  [194, 167, 0, 169, 185, 152, 39, 104, 226, 218, 9, 95, 0, 198, 145, 203, 136, 43, 185, 134, 39, 199, 105, 196, 20, 221, 135, 55, 168, 235, 156, 57, 208, 8, 173, 110, 211, 97, 155, 211, 139, 253, 16, 56, 48, 80, 248, 174, 224, 13, 48, 234, 251, 144, 191, 153, 72, 167, 149, 143, 164, 18, 145, 11]

/- RFC text (verbatim):
RFC 9421 B.2.6:
     The corresponding signature base is:

     NOTE: '\' line wrapping per RFC 8792

     "date": Tue, 20 Apr 2021 02:07:55 GMT
     "@method": POST
     "@path": /foo
     "@authority": example.com
     "content-type": application/json
     "content-length": 18
     "@signature-params": ("date" "@method" "@path" "@authority" \
       "content-type" "content-length");created=1618884473\
       ;keyid="test-key-ed25519"
-/
def b26Base : String :=
  "\"date\": Tue, 20 Apr 2021 02:07:55 GMT\n\"@method\": POST\n\"@path\": /foo\n" ++
  "\"@authority\": example.com\n\"content-type\": application/json\n\"content-length\": 18\n" ++
  "\"@signature-params\": (\"date\" \"@method\" \"@path\" \"@authority\" \"content-type\" " ++
  "\"content-length\");created=1618884473;keyid=\"test-key-ed25519\""

theorem b26_base : signatureBase noStructuredFields ⟨testRequest, none⟩ b26Input = .ok b26Base := by
  cbv

/-- RFC 9421 §3.1 at the creation time of the example: the signer produces
exactly the signature Appendix B.2.6 prints. -/
theorem b26_creates :
    Creates noStructuredFields 1618884473 ⟨testRequest, none⟩ .ed25519 (.ed25519 edPrivate) []
      b26Input b26Signature where
  created time h := by
    have : createdTime b26Input = some 1618884473 := by decide +kernel
    rw [this] at h
    exact (Option.some.inj h).symm
  alg value h := by
    have : explicitAlgorithm b26Input = none := by decide +kernel
    rw [this] at h
    cases h
  signed := ⟨b26Base, b26_base, by decide +kernel⟩

/-- The verification key the verifier trusts for `keyid="test-key-ed25519"`. -/
def b26Key (input : Input) : Option KeyMaterial :=
  match input.metadata.find? (fun parameter => parameter.1 == "keyid") with
  | some (_, .string id) => if id = "test-key-ed25519".toList then some (.ed25519 edPublic) else none
  | _ => none

/-- The RFC's own §3.2 example requirement, for this signature's components:
the method, authority and path are covered and the creation time is present. -/
def b26Requirements (input : Input) : Bool :=
  ["@method", "@authority", "@path"].all
      (fun wanted => input.components.any fun component => component.name == wanted) &&
    (createdTime input).isSome

/-- A verifier that uses the registered algorithms: Ed25519 only, the key
found by its identifier, the cofactorless equation of RFC 8032 §5.1.7. -/
def b26Verifier : Verifier KeyMaterial RegisteredAlgorithm where
  select signatures := signatures.head?.map (·.1)
  requirements := b26Requirements
  key := b26Key
  allowed algorithm := algorithm == .ed25519
  configured := none
  ofKey key := match key with
    | .ed25519 _ => some .ed25519
    | _ => none
  registry := initialRegistry
  appropriate key algorithm := keyFits algorithm key
  httpVerify := registeredVerify (rfcPrimitives false)

theorem b26Verifier_usesRegistry : b26Verifier.UsesRegistry some false where
  httpVerify _ _ h := by cases h; rfl
  appropriate _ _ _ h fits := by cases h; exact fits
  registry _ _ h := h.symm

/-- The test request with the B.2.6 signature added. -/
def b26Signed : Message := withSignature testRequest "sig-b26" b26Input b26Signature

/-- The base of the signed message is the base of the request: the added
fields are not covered. -/
theorem b26_signed_base :
    signatureBase noStructuredFields ⟨b26Signed, none⟩ b26Input = .ok b26Base := by
  cbv

/-- Steps 1 to 3 of §3.2: the fields parse back to the signature's label,
parameters and value. -/
theorem b26_parsed :
    parseSignatureSections (rawLines b26Signed.headers "signature-input")
      (rawLines b26Signed.headers "signature") [] [] = .ok [("sig-b26", b26Input, b26Signature)] := by
  cbv

/-- RFC 8032 §5.1.7 accepts the RFC's signature over the base. -/
theorem b26_ed25519 :
    registeredVerify (rfcPrimitives false) .ed25519 (baseOctets b26Base) (.ed25519 edPublic)
      b26Signature = true := by
  decide +kernel

/-- Steps 1 to 7 of §3.2 for any message that carries the B.2.6 fields:
the outcome is the Ed25519 verification of the signature over the base the
message gives. -/
theorem b26_steps (message : Message) (headers : message.headers = b26Signed.headers)
    (trailers : message.trailers = []) (base : String)
    (built : signatureBase noStructuredFields ⟨message, none⟩ b26Input = .ok base) :
    verifyMessage noStructuredFields b26Verifier ⟨message, none⟩ =
      if registeredVerify (rfcPrimitives false) .ed25519 (baseOctets base) (.ed25519 edPublic)
        b26Signature then .ok () else .error .signature := by
  have requirements : b26Requirements b26Input = true := by decide +kernel
  have key : b26Key b26Input = some (.ed25519 edPublic) := rfl
  have algorithm : resolveAlgorithm b26Verifier (.ed25519 edPublic) b26Input = some .ed25519 := by
    decide +kernel
  have select : (b26Verifier.select [("sig-b26", b26Input, b26Signature)]).bind
      (fun label => [("sig-b26", b26Input, b26Signature)].find? fun entry => entry.1 == label) =
      some ("sig-b26", b26Input, b26Signature) := by decide +kernel
  have checked : (b26Verifier.appropriate (.ed25519 edPublic) .ed25519 &&
      b26Verifier.httpVerify .ed25519 (baseOctets base) (.ed25519 edPublic) b26Signature) =
      registeredVerify (rfcPrimitives false) .ed25519 (baseOctets base) (.ed25519 edPublic)
        b26Signature := by
    simp only [b26Verifier, keyFits, Bool.true_and]
  simp only [verifyMessage, verify]
  rw [trailers, headers, show rawLines ([] : FieldLines) "signature-input" = [] from rfl,
    show rawLines ([] : FieldLines) "signature" = [] from rfl, b26_parsed]
  dsimp only
  rw [select]
  dsimp only
  rw [show b26Verifier.requirements b26Input = true from requirements]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show b26Verifier.key b26Input = some (.ed25519 edPublic) from key]
  try dsimp only
  rw [algorithm]
  try dsimp only
  rw [built]
  try dsimp only
  rw [checked]

/-- The verifier accepts the signed message: steps 1 to 9 of §3.2 pass, with
Ed25519 verification of the RFC's signature over the recreated base. -/
theorem b26_verifies : verifyMessage noStructuredFields b26Verifier ⟨b26Signed, none⟩ = .ok () := by
  rw [b26_steps b26Signed rfl rfl b26Base b26_signed_base, b26_ed25519]
  rfl

/-- The signed message with its method changed to PUT. -/
def tampered : Message := { b26Signed with control := .request { testControl with method := "PUT" } }

theorem tampered_base :
    signatureBase noStructuredFields ⟨tampered, none⟩ b26Input =
      .ok ("\"date\": Tue, 20 Apr 2021 02:07:55 GMT\n\"@method\": PUT\n\"@path\": /foo\n" ++
        "\"@authority\": example.com\n\"content-type\": application/json\n\"content-length\": 18\n" ++
        "\"@signature-params\": (\"date\" \"@method\" \"@path\" \"@authority\" \"content-type\" " ++
        "\"content-length\");created=1618884473;keyid=\"test-key-ed25519\"") := by
  cbv

/-- The same signature on the request with the method changed to PUT does not
verify. -/
theorem b26_tampered_refused :
    verifyMessage noStructuredFields b26Verifier ⟨tampered, none⟩ = .error .signature := by
  rw [b26_steps tampered rfl rfl _ tampered_base]
  have : registeredVerify (rfcPrimitives false) .ed25519
      (baseOctets ("\"date\": Tue, 20 Apr 2021 02:07:55 GMT\n\"@method\": PUT\n\"@path\": /foo\n" ++
        "\"@authority\": example.com\n\"content-type\": application/json\n\"content-length\": 18\n" ++
        "\"@signature-params\": (\"date\" \"@method\" \"@path\" \"@authority\" \"content-type\" " ++
        "\"content-length\");created=1618884473;keyid=\"test-key-ed25519\""))
      (.ed25519 edPublic) b26Signature = false := by
    decide +kernel
  rw [this]
  rfl

/-- §3.1 determines the signature: two signers that apply it with the same
algorithm, key and random input to the same message and parameters produce
the same value. -/
theorem creates_functional
    (left : Creates fields now context algorithm key random input signature)
    (right : Creates fields now context algorithm key random input other) : signature = other := by
  obtain ⟨base, built, signed⟩ := left.signed
  obtain ⟨base', built', signed'⟩ := right.signed
  rw [built] at built'
  cases built'
  rw [signed] at signed'
  exact Option.some.inj signed'

/-! ## The do-nothing behaviours -/

/-- A signer that sends an empty signature value has not applied §3.1. -/
theorem emptySignature_fails :
    ¬ Creates noStructuredFields 1618884473 ⟨testRequest, none⟩ .ed25519 (.ed25519 edPrivate) []
      b26Input [] := by
  intro creates
  obtain ⟨base, built, signed⟩ := creates.signed
  rw [b26_base] at built
  cases built
  have : registeredSign .ed25519 (baseOctets b26Base) (.ed25519 edPrivate) [] = some b26Signature := by
    decide +kernel
  rw [this] at signed
  have := Option.some.inj signed
  revert this
  decide +kernel

/-- A verifier whose HTTP_VERIFY accepts every signature does not use the
registry: RFC 9421 §3.3.6 refuses a signature that is not 64 octets. -/
theorem acceptAll_fails (cofactored : Bool) :
    ¬ ({ b26Verifier with httpVerify := fun _ _ _ _ => true } : Verifier KeyMaterial RegisteredAlgorithm).UsesRegistry
      some cofactored := by
  intro uses
  have h := uses.httpVerify .ed25519 .ed25519 rfl
  have := congrArg (fun f => f [] (KeyMaterial.ed25519 edPublic) []) h
  simp [registeredVerify] at this

/-! ## Appendix B.2.5: HMAC-SHA256 -/

/- RFC text (verbatim):
RFC 9421 B.1.5:
     The following shared secret is 64 randomly generated bytes encoded in
     Base64, referred to in this document as test-shared-secret:

     NOTE: '\' line wrapping per RFC 8792

     uzvJfB4u3N0Jy4T7NZ75MDVcr8zSTInedJtkgcu46YW4XByzNJjxBdtjUkdJPBt\
       bmHhIDi6pcl8jsasjlTMtDQ==
-/
def sharedSecret : List UInt8 :=
  [187, 59, 201, 124, 30, 46, 220, 221, 9, 203, 132, 251, 53, 158, 249, 48, 53, 92, 175, 204, 210, 76, 137, 222, 116, 155, 100, 129, 203, 184, 233, 133, 184, 92, 28, 179, 52, 152, 241, 5, 219, 99, 82, 71, 73, 60, 27, 91, 152, 120, 72, 14, 46, 169, 114, 95, 35, 177, 171, 35, 149, 51, 45, 13]

/- RFC text (verbatim):
RFC 9421 B.2.5:
     This results in the following Signature-Input and Signature header
     fields being added to the message under the label sig-b25:

     NOTE: '\' line wrapping per RFC 8792

     Signature-Input: sig-b25=("date" "@authority" "content-type")\
       ;created=1618884473;keyid="test-shared-secret"
     Signature: sig-b25=:pxcQw6G3AjtMBQjwo8XzkZf/bws5LelbaMk5rGIGtE8=:
-/
def b25Input : Input :=
  { components := plainComponents ["date", "@authority", "content-type"]
    metadata := [("created", .integer 1618884473), ("keyid", .string "test-shared-secret".toList)] }

def b25Signature : List UInt8 :=
  [167, 23, 16, 195, 161, 183, 2, 59, 76, 5, 8, 240, 163, 197, 243, 145, 151, 255, 111, 11, 57, 45, 233, 91, 104, 201, 57, 172, 98, 6, 180, 79]

/- RFC text (verbatim):
RFC 9421 B.2.5:
     The corresponding signature base is:

     NOTE: '\' line wrapping per RFC 8792

     "date": Tue, 20 Apr 2021 02:07:55 GMT
     "@authority": example.com
     "content-type": application/json
     "@signature-params": ("date" "@authority" "content-type")\
       ;created=1618884473;keyid="test-shared-secret"
-/
def b25Base : String :=
  "\"date\": Tue, 20 Apr 2021 02:07:55 GMT\n\"@authority\": example.com\n" ++
  "\"content-type\": application/json\n\"@signature-params\": (\"date\" \"@authority\" " ++
  "\"content-type\");created=1618884473;keyid=\"test-shared-secret\""

/-- RFC 9421 §3.1 with HMAC-SHA256 produces the signature Appendix B.2.5
prints. -/
theorem b25_creates :
    Creates noStructuredFields 1618884473 ⟨testRequest, none⟩ .hmacSha256 (.shared sharedSecret) []
      b25Input b25Signature where
  created time h := by
    have : createdTime b25Input = some 1618884473 := by decide +kernel
    rw [this] at h
    exact (Option.some.inj h).symm
  alg value h := by
    have : explicitAlgorithm b25Input = none := by decide +kernel
    rw [this] at h
    cases h
  signed := by
    refine ⟨b25Base, by cbv, by decide +kernel⟩

/-- Both sides at once, with real cryptography: the §3.1 signer produces the
RFC's signature, the verifier uses the registry, and it accepts the signed
message. -/
theorem satisfiable :
    Creates noStructuredFields 1618884473 ⟨testRequest, none⟩ .ed25519 (.ed25519 edPrivate) []
        b26Input b26Signature ∧
      b26Verifier.UsesRegistry some false ∧
      verifyMessage noStructuredFields b26Verifier ⟨b26Signed, none⟩ = .ok () :=
  ⟨b26_creates, b26Verifier_usesRegistry, b26_verifies⟩

end SignatureBase.Satisfiable
