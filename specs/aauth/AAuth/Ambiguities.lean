module

public import Std

@[expose] public section

/-! Separating examples for the pinned drafts. Each predicate isolates the
    decision in question. Checks outside the example are held fixed. -/

namespace AAuth.Ambiguities

def expiryInFuture (now expiry : Nat) : Prop := now < expiry
def expiryNotPassed (now expiry : Nat) : Prop := now ≤ expiry

theorem expiry_at_equality : expiryNotPassed 100 100 ∧ ¬ expiryInFuture 100 100 :=
  by
    unfold expiryNotPassed expiryInFuture
    decide

def withinExpiryTolerance (now expiry tolerance : Nat) : Prop := now < expiry + tolerance
def keepRevocation (now expiry tolerance : Nat) : Prop := now ≤ expiry + tolerance

theorem expiry_and_revocation_skew :
    keepRevocation 101 100 2 ∧ withinExpiryTolerance 101 100 2 ∧
    ¬ expiryInFuture 101 100 := by
  unfold keepRevocation withinExpiryTolerance expiryInFuture
  decide

def withIssueTimeBound (now issuedAt expiry tolerance : Nat) : Prop :=
  expiryInFuture now expiry ∧ issuedAt ≤ now + tolerance

theorem issued_at_lower_edge :
    expiryInFuture 100 200 ∧ ¬ withIssueTimeBound 100 170 200 60 := by
  unfold withIssueTimeBound expiryInFuture
  decide

structure Token where
  issuer : String
  id : String
  expiry : Nat
  signedBytes : String
  deriving DecidableEq

def tokenKey (token : Token) : String × String := (token.issuer, token.id)
def acceptWithPinnedFirst (first next : Token) : Prop :=
  tokenKey first ≠ tokenKey next ∨ first.signedBytes = next.signedBytes

def firstToken : Token := ⟨"ps.example", "id", 200, "first"⟩
def secondToken : Token := ⟨"ps.example", "id", 210, "second"⟩

theorem distinct_tokens_same_id :
    tokenKey firstToken = tokenKey secondToken ∧ firstToken ≠ secondToken ∧
    expiryInFuture 120 firstToken.expiry ∧ expiryInFuture 120 secondToken.expiry := by
  unfold expiryInFuture
  decide

theorem per_token_validation_and_first_token_pinning :
    expiryInFuture 120 secondToken.expiry ∧
    ¬ acceptWithPinnedFirst firstToken secondToken := by
  unfold expiryInFuture acceptWithPinnedFirst
  decide

def unusedResourceToken (now : Nat) (redeemed : List (String × String)) (token : Token) : Prop :=
  expiryInFuture now token.expiry ∧ tokenKey token ∉ redeemed

/-- Protocol §11.3.4.2 makes a resource-token replay cache optional. All
    verification checks other than expiry and the previous use are fixed. -/
theorem resource_token_redemption_with_and_without_consumption :
    let token : Token := ⟨"resource.example", "challenge", 200, "challenge-token"⟩
    unusedResourceToken 110 [] token ∧ expiryInFuture 120 token.expiry ∧
      ¬ unusedResourceToken 120 [tokenKey token] token := by
  unfold unusedResourceToken expiryInFuture
  decide

def eligibleAfterRevocation (now : Nat) (token : Token) (recordUntil : Option Nat) : Prop :=
  now < token.expiry ∧
    match recordUntil with
    | none => True
    | some untilTime => untilTime < now

def conservativeRevocationEnd (claimedExpiry receipt maxLifetime tolerance : Nat) : Nat :=
  max claimedExpiry (receipt + maxLifetime + tolerance)

theorem missing_revocation_endpoint :
    eligibleAfterRevocation 150 firstToken none ∧
    ¬ eligibleAfterRevocation 150 firstToken (some 200) := by
  unfold eligibleAfterRevocation
  decide

theorem claimed_and_conservative_revocation_expiry :
    eligibleAfterRevocation 150 firstToken (some (130 + 2)) ∧
    ¬ eligibleAfterRevocation 150 firstToken (some (conservativeRevocationEnd 130 120 90 2)) :=
  by
    unfold eligibleAfterRevocation
    decide

theorem conservative_revocation_covers_older_issuance
    (claimedExpiry receipt issuedAt expiry maxLifetime tolerance : Nat)
    (issuedByReceipt : issuedAt ≤ receipt + tolerance)
    (lifetime : expiry ≤ issuedAt + maxLifetime) :
    expiry ≤ conservativeRevocationEnd claimedExpiry receipt maxLifetime tolerance := by
  unfold conservativeRevocationEnd
  exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem conservative_revocation_can_lapse_with_future_issuance :
    let receipt := 120
    let issuedAt := 170
    let lifetime := 90
    let tolerance := 2
    let token := {firstToken with expiry := 260}
    token.expiry ≤ issuedAt + lifetime ∧
      ¬ withIssueTimeBound receipt issuedAt token.expiry tolerance ∧
      eligibleAfterRevocation 220 token (some (conservativeRevocationEnd 130 receipt lifetime tolerance)) := by
  unfold withIssueTimeBound expiryInFuture eligibleAfterRevocation
  decide

structure Request where
  method : String
  authority : String
  path : String
  query : String
  body : String
  signatureKey : String
  deriving DecidableEq

def baseComponents (request : Request) : String × String × String × String :=
  (request.method, request.authority, request.path, request.signatureKey)

def exactComponents (request : Request) : (String × String × String × String) × String × String :=
  (baseComponents request, request.query, request.body)

def sampleRequest : Request := ⟨"POST", "resource.example", "/drafts", "?view=short", "draft", "key"⟩

theorem resource_signature_query_coverage :
    let changed := { sampleRequest with query := "?view=full" }
    baseComponents sampleRequest = baseComponents changed ∧
      exactComponents sampleRequest ≠ exactComponents changed := by decide

theorem resource_signature_body_coverage :
    let changed := { sampleRequest with body := "amended draft" }
    baseComponents sampleRequest = baseComponents changed ∧
      exactComponents sampleRequest ≠ exactComponents changed := by decide

structure SignatureStamp where
  thumbprint : String
  created : Nat
  method : String
  authority : String
  path : String
  deriving DecidableEq

def withinSignatureWindow (now window : Nat) (stamp : SignatureStamp) : Prop :=
  stamp.created ≤ now + window ∧ now ≤ stamp.created + window

def freshWithCache (now window : Nat) (seen : List SignatureStamp) (stamp : SignatureStamp) : Prop :=
  withinSignatureWindow now window stamp ∧ stamp ∉ seen

def sampleStamp : SignatureStamp := ⟨"thumbprint", 100, "GET", "resource.example", "/drafts"⟩

theorem timestamp_and_replay_cache :
    withinSignatureWindow 110 60 sampleStamp ∧
    ¬ freshWithCache 110 60 [sampleStamp] sampleStamp := by
  unfold freshWithCache withinSignatureWindow
  decide

def stamp (request : Request) (thumbprint : String) (created : Nat) : SignatureStamp :=
  ⟨thumbprint, created, request.method, request.authority, request.path⟩

theorem same_second_independent_requests_share_cache_key :
    let first := stamp sampleRequest "thumbprint" 100
    let next := stamp { sampleRequest with query := "?view=full" } "thumbprint" 100
    first = next ∧ ¬ freshWithCache 100 60 [first] next := by
  unfold freshWithCache withinSignatureWindow
  decide

/-- Nonnegative decimal numbers represented by a significand and the number of fractional digits. -/
structure Decimal where
  significand : Nat
  fractionalDigits : Nat
  deriving DecidableEq

def numericEquality (left right : Decimal) : Prop :=
  left.significand * 10 ^ right.fractionalDigits =
    right.significand * 10 ^ left.fractionalDigits

theorem r3_numeric_json_equality :
    numericEquality ⟨1, 0⟩ ⟨10, 1⟩ ∧ (⟨1, 0⟩ : Decimal) ≠ ⟨10, 1⟩ := by
  unfold numericEquality
  decide

def firstMember (name : String) (members : List (String × Nat)) : Option Nat :=
  (members.find? (fun member => member.1 == name)).map Prod.snd

def lastMember (name : String) (members : List (String × Nat)) : Option Nat :=
  firstMember name members.reverse

abbrev uniqueNames (members : List (String × Nat)) : Prop := (members.map Prod.fst).Nodup

def uniqueMember (name : String) (members : List (String × Nat)) : Option Nat :=
  if uniqueNames members then firstMember name members else none

theorem r3_duplicate_json_members :
    let approved := [("copies", 1)]
    let retry := [("copies", 1), ("copies", 2)]
    firstMember "copies" retry = firstMember "copies" approved ∧
      lastMember "copies" retry ≠ lastMember "copies" approved ∧
      uniqueMember "copies" approved = some 1 ∧ uniqueMember "copies" retry = none := by
  unfold uniqueMember uniqueNames
  decide

def digestMatch {Digest : Type} (digest : String → Digest) (expected : Digest) (bytes : String) : Prop :=
  digest bytes = expected

def storedDocumentMatch (stored supplied : String) : Prop := stored = supplied

def hasExactStoredDocument (stored : Option String) (supplied : String) : Prop :=
  stored = some supplied

/-- A first fetch can have authentic digest evidence before the recipient has any stored bytes. -/
theorem r3_verified_fetch_without_stored_copy {Digest : Type} (digest : String → Digest) :
    let bytes := "{\"vocabulary\":\"urn:aauth:vocabulary:mcp\",\"operations\":[{\"tool\":\"send\"}]}"
    digestMatch digest (digest bytes) bytes ∧ ¬ hasExactStoredDocument none bytes :=
  ⟨rfl, by simp [hasExactStoredDocument]⟩

theorem r3_digest_and_document_separate_of_equal_digest {Digest : Type}
    (digest : String → Digest) {stored supplied : String}
    (different : stored ≠ supplied) (equalDigest : digest stored = digest supplied) :
    digestMatch digest (digest stored) supplied ∧ ¬ storedDocumentMatch stored supplied :=
  ⟨equalDigest.symm, different⟩

theorem r3_digest_match_without_document_identity :
    let digest := fun (_ : String) => (0 : Nat)
    digestMatch digest (digest "document one") "document two" ∧
      ¬ storedDocumentMatch "document one" "document two" := by
  unfold digestMatch storedDocumentMatch
  decide

def unpaddedBase64Length (bytes : Nat) : Nat := (bytes * 8 + 5) / 6

-- The resource-token and auth-token examples print the same literal.
theorem r3_example_hash_length :
    "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd".length = 40 ∧
    unpaddedBase64Length 32 = 43 ∧
    "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd".length ≠ unpaddedBase64Length 32 := by decide

inductive RetryResponse where
  | retained (body : String)
  | refused
  deriving DecidableEq

/-- A repeat presentation of an already consumed token. Its consumption marker persists. -/
def retryFromResult (now retainUntil : Nat) (body : String) : RetryResponse :=
  if now ≤ retainUntil then .retained body else .refused

def retryAfterCredentialCheck (now expiry retainUntil : Nat) (body : String) : RetryResponse :=
  if now < expiry then retryFromResult now retainUntil body else .refused

def retryWithExpiryRetention (now expiry retainUntil : Nat) (body : String) : RetryResponse :=
  retryAfterCredentialCheck now expiry (max expiry retainUntil) body

def refuseConsumed : RetryResponse := .refused

/-- The same 401 retry is presented while the consumed token still verifies. -/
theorem r3_repeat_retention_and_refusal :
    retryWithExpiryRetention 120 125 110 "saved" = .retained "saved" ∧
    retryAfterCredentialCheck 120 125 110 "saved" = .refused ∧
    retryAfterCredentialCheck 120 125 130 "saved" ≠ refuseConsumed := by decide

def resultKeyMatches (original presented : Token) : Prop :=
  tokenKey original = tokenKey presented

def sameTokenForResult (original presented : Token) : Prop :=
  resultKeyMatches original presented ∧ original.signedBytes = presented.signedBytes

/-- R3 §10.2 describes both same-token retrieval and a lookup keyed by jti. -/
theorem r3_result_key_and_token_identity :
    resultKeyMatches firstToken secondToken ∧ ¬ sameTokenForResult firstToken secondToken := by
  simp only [sameTokenForResult, resultKeyMatches]
  decide

def acceptIssuingPersonServer (verifiedPersonIssuer authIssuer : String) : Prop :=
  verifiedPersonIssuer = authIssuer

def acceptPinnedPersonServer (pinned : List String) (verifiedPersonIssuer authIssuer : String) : Prop :=
  acceptIssuingPersonServer verifiedPersonIssuer authIssuer ∧ authIssuer ∈ pinned

theorem discovered_and_pinned_person_server :
    acceptIssuingPersonServer "second-ps.example" "second-ps.example" ∧
    ¬ acceptPinnedPersonServer ["ps.example"] "second-ps.example" "second-ps.example" := by
  unfold acceptPinnedPersonServer acceptIssuingPersonServer
  decide

/-- Resource-facing auth tokens expose a confirmation key, while the PS
    also sees the stable agent subject in the agent token. -/
structure AgentEvidence where
  confirmationKey : String
  subject : String

def matchesConfirmationKey (expected presented : AgentEvidence) : Prop :=
  expected.confirmationKey = presented.confirmationKey

def matchesAgentIdentity (expected presented : AgentEvidence) : Prop :=
  matchesConfirmationKey expected presented ∧ expected.subject = presented.subject

theorem confirmation_key_and_agent_identity :
    let first : AgentEvidence := ⟨"key-1", "aauth:alpha@agent.example"⟩
    let next : AgentEvidence := ⟨"key-1", "aauth:beta@agent.example"⟩
    matchesConfirmationKey first next ∧ ¬ matchesAgentIdentity first next := by
  unfold matchesAgentIdentity matchesConfirmationKey
  decide

inductive PollResponse where
  | pending
  | expired
  | gone
  deriving DecidableEq

/-- An unresolved request can retain an expired record before retiring its URL. -/
def pollUnresolved (now deadline forgetAfter : Nat) : PollResponse :=
  if now < deadline then .pending else if now < forgetAfter then .expired else .gone

theorem deferred_pending_lifetimes :
    pollUnresolved 100 110 130 = .pending ∧ pollUnresolved 100 120 130 = .pending ∧
    pollUnresolved 115 110 130 = .expired ∧ pollUnresolved 115 120 130 = .pending := by decide

theorem deferred_expired_record_retention :
    pollUnresolved 115 110 130 = .expired ∧ pollUnresolved 115 110 110 = .gone := by decide

/-- Polling an expired unresolved request retires the URL on the terminal reply. -/
def pollDeferred (now deadline : Nat) (forgetAfter : Option Nat) : PollResponse × Option Nat :=
  match forgetAfter with
  | none => (.gone, none)
  | some endTime =>
    match pollUnresolved now deadline endTime with
    | .pending => (.pending, forgetAfter)
    | .expired => (.expired, none)
    | .gone => (.gone, none)

theorem deferred_terminal_expiry_retires_url :
    let first := pollDeferred 115 110 (some 130)
    first.1 = .expired ∧ (pollDeferred 116 110 first.2).1 = .gone := by decide

inductive PollStatus where
  | accepted202 | rateLimited429 | unavailable503

def continueOnlyOnAccepted (status : PollStatus) (now interval : Nat) : Option Nat :=
  match status with
  | .accepted202 => some (now + interval)
  | .rateLimited429 | .unavailable503 => none

def continueWithBackoff (status : PollStatus) (now interval retryAfter : Nat) : Option Nat :=
  match status with
  | .accepted202 => some (now + interval)
  | .rateLimited429 => some (now + interval + 5)
  | .unavailable503 => some (now + retryAfter)

/-- Some results schedule another poll of the same pending URL. -/
theorem deferred_backoff_and_retirement :
    continueOnlyOnAccepted .rateLimited429 100 5 = none ∧
      continueWithBackoff .rateLimited429 100 5 12 = some 110 ∧
      continueOnlyOnAccepted .unavailable503 100 5 = none ∧
      continueWithBackoff .unavailable503 100 5 12 = some 112 := by decide

/-! Related drafting issues in the pinned revisions. These predicates describe
  alternatives for the draft, independently of the configured machine. -/

structure ServedDocument where
  uri : String
  digest : String
  bytes : String

def stableByUri (first next : ServedDocument) : Prop :=
  first.uri = next.uri → first.bytes = next.bytes

def stableByVersion (first next : ServedDocument) : Prop :=
  first.uri = next.uri ∧ first.digest = next.digest → first.bytes = next.bytes

/-- R3 §7.2 describes both URI-wide byte stability and updates at the same URI.
    The two different digest values stand for the old and new versions. -/
theorem r3_same_uri_new_version :
    let first : ServedDocument := ⟨"https://resource.example/r3", "old", "{\"version\":1}"⟩
    let next : ServedDocument := ⟨"https://resource.example/r3", "new", "{\"version\":2}"⟩
    stableByVersion first next ∧ ¬ stableByUri first next := by
  unfold stableByVersion stableByUri
  decide

/-- The digest in the old token is unchanged when the URI serves a new version. -/
theorem r3_cold_refetch_after_update {Digest : Type} (digest : String → Digest)
    (changed : digest "{\"version\":1}" ≠ digest "{\"version\":2}") :
    let tokenDigest := digest "{\"version\":1}"
    digestMatch digest tokenDigest "{\"version\":1}" ∧
      ¬ digestMatch digest tokenDigest "{\"version\":2}" :=
  ⟨rfl, Ne.symm changed⟩

inductive OperationDisposition where
  | serve | challenge | reject
  deriving DecidableEq

def grantFirst (granted perCall : List String) (operation : String) : OperationDisposition :=
  if operation ∈ granted then .serve else if operation ∈ perCall then .challenge else .reject

def challengeFirst (granted perCall : List String) (operation : String) : OperationDisposition :=
  if operation ∈ perCall then .challenge else if operation ∈ granted then .serve else .reject

/-- R3 §9.1 lists immediate grant first. R3 §11.6 requires a per-call challenge. -/
theorem r3_grant_overlap_precedence :
    grantFirst ["send"] ["send"] "send" = .serve ∧
      challengeFirst ["send"] ["send"] "send" = .challenge := by decide

/-- Strict JWT expiry in AAuth §11.5.2 can precede the end of retention in
    AAuth §§6.5.1 and 13.2. The poll carries the same previously accepted token. -/
theorem deferred_cache_at_token_expiry :
    retryAfterCredentialCheck 120 120 130 "saved" = .refused ∧
      retryFromResult 120 130 "saved" = .retained "saved" := by decide

end AAuth.Ambiguities
