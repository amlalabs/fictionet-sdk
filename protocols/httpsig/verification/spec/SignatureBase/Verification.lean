module

public import SignatureBase

@[expose] public section

/-! RFC 9421 §3.2 (verifying a signature), §3.2.1 (application requirements),
§3.3 (signature algorithms) and §6.2 (the algorithm registry).

The key store, the application's requirements and the cryptographic
primitives of other standards are parameters. Everything RFC 9421 itself
fixes is stated here: the order of the steps, the failures, the agreement of
algorithms named in more than one place, and how each registered algorithm
maps onto its primitive. -/

namespace SignatureBase

/-- RFC 9421 §6.2.2, the initial contents of the "HTTP Signature Algorithms"
    registry. -/
inductive RegisteredAlgorithm where
  | rsaPssSha512 | rsaV15Sha256 | hmacSha256 | ecdsaP256Sha256 | ecdsaP384Sha384 | ed25519
  deriving Repr, DecidableEq

def RegisteredAlgorithm.name : RegisteredAlgorithm → String
  | .rsaPssSha512 => "rsa-pss-sha512"
  | .rsaV15Sha256 => "rsa-v1_5-sha256"
  | .hmacSha256 => "hmac-sha256"
  | .ecdsaP256Sha256 => "ecdsa-p256-sha256"
  | .ecdsaP384Sha384 => "ecdsa-p384-sha384"
  | .ed25519 => "ed25519"

def RegisteredAlgorithm.all : List RegisteredAlgorithm :=
  [.rsaPssSha512, .rsaV15Sha256, .hmacSha256, .ecdsaP256Sha256, .ecdsaP384Sha384, .ed25519]

/-- RFC 9421 §6.2: "algorithm identifiers in this registry are to be
    interpreted as whole String values and not as a combination of parts". -/
def initialRegistry (name : String) : Option RegisteredAlgorithm :=
  RegisteredAlgorithm.all.find? fun algorithm => algorithm.name == name

/-- The verification primitives of the standards RFC 9421 §§3.3.1–3.3.6 cite,
    each with the parameters the section fixes. -/
structure Primitives (Key : Type) where
  /-- RSASSA-PSS-VERIFY ((n, e), M, S) of RFC 8017, MGF1 with SHA-512, hash
      SHA-512, salt length 64 octets (§3.3.1). -/
  rsassaPssSha512 : Key → List UInt8 → List UInt8 → Bool
  /-- RSASSA-PKCS1-V1_5-VERIFY ((n, e), M, S) of RFC 8017 with SHA-256 (§3.3.2). -/
  rsassaPkcs1Sha256 : Key → List UInt8 → List UInt8 → Bool
  /-- HMAC of RFC 2104 with SHA-256 over the text (§3.3.3). -/
  hmacSha256 : Key → List UInt8 → List UInt8
  /-- ECDSA verification of FIPS 186-5 on curve P-256 with SHA-256, given the
      integers r and s (§3.3.4). -/
  ecdsaP256Sha256 : Key → List UInt8 → Nat → Nat → Bool
  /-- ECDSA verification of FIPS 186-5 on curve P-384 with SHA-384 (§3.3.5). -/
  ecdsaP384Sha384 : Key → List UInt8 → Nat → Nat → Bool
  /-- Ed25519 verification of RFC 8032 §5.1.7, no prehash, on the 64-octet
      concatenation of R and S (§3.3.6). -/
  ed25519 : Key → List UInt8 → List UInt8 → Bool

/-- A big-endian unsigned integer (§§3.3.4, 3.3.5). -/
def bigEndian (octets : List UInt8) : Nat :=
  octets.foldl (fun value octet => value * 256 + octet.toNat) 0

/-- `HTTP_VERIFY (M, Kv, S) -> V` for each registered algorithm, RFC 9421
    §§3.3.1–3.3.6. HMAC compares the recomputed value bytewise. An ECDSA
    signature is r then s, each zero-padded to the curve's octet length, so a
    signature of any other length does not verify. -/
def registeredVerify (primitives : Primitives Key) :
    RegisteredAlgorithm → List UInt8 → Key → List UInt8 → Bool
  | .rsaPssSha512, base, key, signature => primitives.rsassaPssSha512 key base signature
  | .rsaV15Sha256, base, key, signature => primitives.rsassaPkcs1Sha256 key base signature
  | .hmacSha256, base, key, signature => primitives.hmacSha256 key base == signature
  | .ecdsaP256Sha256, base, key, signature =>
    signature.length == 64 &&
      primitives.ecdsaP256Sha256 key base (bigEndian (signature.take 32))
        (bigEndian (signature.drop 32))
  | .ecdsaP384Sha384, base, key, signature =>
    signature.length == 96 &&
      primitives.ecdsaP384Sha384 key base (bigEndian (signature.take 48))
        (bigEndian (signature.drop 48))
  | .ed25519, base, key, signature =>
    signature.length == 64 && primitives.ed25519 key base signature

/-- What RFC 9421 §3.2 takes from the verifier and its application. -/
structure Verifier (Key Algorithm : Type) where
  /-- Step 1.1: "determine which signature should be processed for this
      message based on the policy and configuration of the verifier". `none`
      when no applicable signature is found. -/
  select : List (String × Input × List UInt8) → Option String
  /-- Step 4 and §3.2.1: the application's additional requirements on the
      covered components and the signature parameters. -/
  requirements : Input → Bool
  /-- Step 5: the key material for this signature, known and trusted for this
      request. `none` when the verifier "does not know or trust" the key
      identified or it "does not match something preconfigured". -/
  key : Input → Option Key
  /-- Step 6.1: "the set of allowable algorithms known to the application". -/
  allowed : Algorithm → Bool
  /-- Step 6.2: the algorithm "known through external means such as static
      configuration or external protocol negotiation". -/
  configured : Option Algorithm
  /-- Step 6.3: the algorithm "determined from the keying material". -/
  ofKey : Key → Option Algorithm
  /-- Step 6.4 and §3.3: the "HTTP Signature Algorithms" registry, from an
      `alg` parameter value to its algorithm. -/
  registry : String → Option Algorithm
  /-- Step 8: "If the key material is appropriate for the algorithm". -/
  appropriate : Key → Algorithm → Bool
  /-- §3.3: `HTTP_VERIFY (M, Kv, S) -> V`. -/
  httpVerify : Algorithm → List UInt8 → Key → List UInt8 → Bool

inductive VerifyError where
  /-- Steps 1 to 3: the fields do not parse, or a signature has no input
      with the same label. -/
  | fields (error : Error)
  /-- Step 1.1: no applicable signature. -/
  | notApplicable
  /-- Step 4 and §3.2.1. -/
  | requirements
  /-- Step 5. -/
  | key
  /-- Step 6. -/
  | algorithm
  /-- Step 7: the signature base cannot be recreated. -/
  | base (error : Error)
  /-- Steps 8 and 9. -/
  | signature
  deriving Repr, DecidableEq

/-- The explicit `alg` signature parameter (§2.3), a String. -/
def explicitAlgorithm (input : Input) : Option String :=
  match input.metadata.find? (fun parameter => parameter.1 == "alg") with
  | some (_, .string value) => some (String.ofList value)
  | _ => none

/-- Step 6.5: algorithms from more than one place "MUST be the same". -/
def agree [DecidableEq Algorithm] : List Algorithm → Option Algorithm
  | [] => none
  | first :: rest => if rest.all (· == first) then some first else none

/-- RFC 9421 §3.2 step 6. An `alg` value outside the registry selects no
    algorithm (§3.3: "Signature algorithms selected using the alg parameter
    MUST use values from the 'HTTP Signature Algorithms' registry"). Every
    algorithm a step selects must be allowable (6.1), all of them must be the
    same (6.5), and at least one place must give the algorithm. -/
def resolveAlgorithm [DecidableEq Algorithm] (verifier : Verifier Key Algorithm) (key : Key)
    (input : Input) : Option Algorithm :=
  let named := (explicitAlgorithm input).bind verifier.registry
  if (explicitAlgorithm input).isSome && named.isNone then none else
  let candidates := verifier.configured.toList ++ (verifier.ofKey key).toList ++ named.toList
  if candidates.all verifier.allowed then agree candidates else none

/-- The signature base as the byte array M of §3.3. The base is ASCII (§2.5
    step 4). -/
def baseOctets (base : String) : List UInt8 :=
  base.toList.map fun c => UInt8.ofNat c.toNat

/-- RFC 9421 §3.2, "a verifier MUST apply the following algorithm", over the
    Signature-Input and Signature field lines of the header and trailer
    sections. "If any of the above steps fail or produce an error, the
    signature validation fails." -/
def verify [DecidableEq Algorithm] (fields : StructuredFields) (verifier : Verifier Key Algorithm)
    (context : Context)
    (headerInputs headerSignatures trailerInputs trailerSignatures : List (List UInt8)) :
    Except VerifyError Unit :=
  match parseSignatureSections headerInputs headerSignatures trailerInputs trailerSignatures with
  | .error error => .error (.fields error)
  | .ok signatures =>
    match (verifier.select signatures).bind
        fun label => signatures.find? fun entry => entry.1 == label with
    | none => .error .notApplicable
    | some (_, input, signature) =>
      if !verifier.requirements input then .error .requirements else
      match verifier.key input with
      | none => .error .key
      | some key =>
        match resolveAlgorithm verifier key input with
        | none => .error .algorithm
        | some algorithm =>
          match signatureBase fields context input with
          | .error error => .error (.base error)
          | .ok base =>
            if verifier.appropriate key algorithm &&
                verifier.httpVerify algorithm (baseOctets base) key signature
            then .ok () else .error .signature

/-- The lines of one field in one section of a message, as received. -/
def rawLines (lines : FieldLines) (name : String) : List (List UInt8) :=
  lines.filterMap fun (key, value) => if lowercase key == name then some value else none

/-- §3.2: verification "takes as its input the signature context (including
    the target message, particularly its Signature and Signature-Input
    fields) and the requirements for the application". -/
def verifyMessage [DecidableEq Algorithm] (fields : StructuredFields)
    (verifier : Verifier Key Algorithm) (context : Context) : Except VerifyError Unit :=
  verify fields verifier context
    (rawLines context.target.headers "signature-input")
    (rawLines context.target.headers "signature")
    (rawLines context.target.trailers "signature-input")
    (rawLines context.target.trailers "signature")

theorem agree_mem [DecidableEq Algorithm] {candidates : List Algorithm} {algorithm : Algorithm}
    (agreed : agree candidates = some algorithm) : ∀ c ∈ candidates, c = algorithm := by
  cases candidates with
  | nil => simp [agree] at agreed
  | cons first rest =>
    simp only [agree] at agreed
    split at agreed
    · rename_i same
      cases agreed
      intro c member
      rcases List.mem_cons.mp member with head | tail
      · exact head
      · simpa using List.all_eq_true.mp same c tail
    · simp at agreed

theorem agree_selected [DecidableEq Algorithm] {candidates : List Algorithm}
    {algorithm : Algorithm} (agreed : agree candidates = some algorithm) :
    algorithm ∈ candidates := by
  cases candidates with
  | nil => simp [agree] at agreed
  | cons first rest =>
    simp only [agree] at agreed
    split at agreed
    · cases agreed
      simp
    · simp at agreed

/-- What step 6 guarantees about the algorithm it selects. -/
theorem resolveAlgorithm_sound [DecidableEq Algorithm] (verifier : Verifier Key Algorithm)
    (key : Key) (input : Input) (algorithm : Algorithm)
    (resolved : resolveAlgorithm verifier key input = some algorithm) :
    verifier.allowed algorithm = true ∧
    (∀ c, verifier.configured = some c → c = algorithm) ∧
    (∀ c, verifier.ofKey key = some c → c = algorithm) ∧
    (∀ name, explicitAlgorithm input = some name → verifier.registry name = some algorithm) := by
  simp only [resolveAlgorithm] at resolved
  split at resolved
  · simp at resolved
  · rename_i registered
    split at resolved
    · rename_i allowed
      have same := agree_mem resolved
      refine ⟨List.all_eq_true.mp allowed algorithm (agree_selected resolved), ?_, ?_, ?_⟩
      · intro c configured
        exact same c (by simp [configured])
      · intro c fromKey
        exact same c (by simp [fromKey])
      · intro name explicit
        rw [explicit] at registered same
        cases found : verifier.registry name with
        | none => simp [found] at registered
        | some named => rw [same named (by simp [found])]
    · simp at resolved

/-- RFC 9421 §3.2: a positive verification passed every step. The chosen
    signature has an input with the same label, the application's
    requirements hold (§3.2.1), the key is known and trusted (step 5), one
    allowable algorithm is selected and every place that names an algorithm
    names that one (step 6), and `HTTP_VERIFY` accepts the signature over the
    recreated base under a key appropriate for the algorithm (steps 7 to 9). -/
theorem verify_sound [DecidableEq Algorithm] (fields : StructuredFields)
    (verifier : Verifier Key Algorithm) (context : Context)
    (headerInputs headerSignatures trailerInputs trailerSignatures : List (List UInt8))
    (verified : verify fields verifier context headerInputs headerSignatures trailerInputs
      trailerSignatures = .ok ()) :
    ∃ signatures label input signature key algorithm base,
      parseSignatureSections headerInputs headerSignatures trailerInputs trailerSignatures =
        .ok signatures ∧
      (verifier.select signatures).bind
        (fun chosen => signatures.find? fun entry => entry.1 == chosen) =
        some (label, input, signature) ∧
      verifier.requirements input = true ∧
      verifier.key input = some key ∧
      resolveAlgorithm verifier key input = some algorithm ∧
      signatureBase fields context input = .ok base ∧
      verifier.appropriate key algorithm = true ∧
      verifier.httpVerify algorithm (baseOctets base) key signature = true := by
  unfold verify at verified
  split at verified
  · simp at verified
  · rename_i signatures parsed
    split at verified
    · simp at verified
    · rename_i label input signature chosen
      split at verified
      · simp at verified
      · rename_i required
        split at verified
        · simp at verified
        · rename_i key trusted
          split at verified
          · simp at verified
          · rename_i algorithm resolved
            split at verified
            · simp at verified
            · rename_i base recreated
              split at verified
              · rename_i accepted
                rw [Bool.and_eq_true] at accepted
                exact ⟨signatures, label, input, signature, key, algorithm, base, parsed, chosen,
                  by simpa using required, trusted, resolved, recreated, accepted.1, accepted.2⟩
              · simp at verified

/-- RFC 9421 §3.3.7 for a verifier that takes JOSE signing algorithms. `jws`
    names the JWS algorithm an algorithm stands for, and `joseProhibited`
    reads the JOSE Implementation Requirements column of the "JSON Web
    Signature and Encryption Algorithms" registry. -/
structure JwsConformance (verifier : Verifier Key Algorithm) (jws : Algorithm → Option String)
    (joseProhibited : String → Bool) : Prop where
  /-- "The JWS algorithm MUST NOT be 'none' and MUST NOT be any algorithm
      with a JOSE Implementation Requirement of 'Prohibited'." -/
  permitted : ∀ algorithm name, jws algorithm = some name → verifier.allowed algorithm = true →
    name ≠ "none" ∧ joseProhibited name = false
  /-- "JWA values are not registered in the 'HTTP Signature Algorithms'
      registry ..., and so the explicit alg signature parameter is not used
      at all when using JOSE signing algorithms." -/
  unregistered : ∀ name algorithm, verifier.registry name = some algorithm →
    jws algorithm = none

end SignatureBase
