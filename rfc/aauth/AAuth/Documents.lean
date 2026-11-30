module

public import AAuth.Wire
public import Jose.Facts.Base64
public import JsonProtoSpec.Grammar

@[expose] public section

/-! draft-hardt-aauth-r3-00 §§7, 7.1, 7.2, 10.1 and 10.2 step 3: what the
`Interface` operations `loadDocument` and `sameParameters` mean on the wire
(audit finding U12). `DocumentsRealized` ties them to these rules, the way
`Wire.Realizes` ties the JWT and HTTP signature operations. -/

namespace AAuth.Documents

open JoseProtoSpec AAuth.Wire

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.
-/
/-- The R3 hash: "the SHA-256 hash of the bytes of the R3 document as served
by the resource, base64url-encoded without padding" (§7.2). -/
def r3S256 (served : Wire.Bytes) : Wire.Bytes :=
  base64url (CryptoSpec.sha256Digest served)

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.
-/
/-- §7.2: "verifiers hash the bytes received over the wire, not a normalized
form". A fetched document belongs to a reference when the hash of the
received bytes is the reference's `r3_s256`. -/
def ContentAddressed (digest : Wire.Bytes) (served : Wire.Bytes) : Prop :=
  r3S256 served = digest

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.

draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
/-- The members of a display section (§7.1). `summary` is REQUIRED when display
is present; the others are OPTIONAL. A proposal's display MAY add `detail`
(§10.1). -/
structure Display where
  summary : List Char
  implications : Option (List Char) := none
  dataAccessed : Option (List Char) := none
  irreversible : Option (List Char) := none
  detail : Option (List Char) := none

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
/-- A parameter value of a per-call proposal (§10.1): inline, or a digest
object `{ s256, excerpt?, media_type? }` standing for a large or sensitive
value. -/
inductive ProposalValue where
  | inline (value : (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal))
  | digest (s256 : Wire.Bytes) (excerpt mediaType : Option (List Char))

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.

draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
/-- An R3 document's fields (§7.1) and a proposal's additions (§10.1). -/
structure Fields where
  vocabulary : List Char
  operations : List (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal)
  account : Option (List Char)
  display : Option Display
  parameters : Option (List (List Char × ProposalValue)) := none
  result : Option (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal) := none

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.

draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
/-- §7.1: `vocabulary` and `operations` are REQUIRED, `vocabulary` "MUST match
one of the vocabularies the resource advertises in r3_vocabularies";
`account` carries the authorization request's `account` value when that
request had one. §10.1: a proposal has exactly the one per-call operation and
REQUIRED `parameters`. -/
def FieldsValid (advertised : List (List Char)) (requestAccount : Option (List Char))
    (proposal : Bool) (doc : Fields) : Prop :=
  doc.vocabulary ∈ advertised ∧ doc.account = requestAccount ∧
    (proposal = true → doc.operations.length = 1 ∧ doc.parameters.isSome)

mutual
/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.2:
  10.2.  Flow

     1.  *Per-call challenge.* The agent invokes an r3_per_call operation.
         The resource builds the proposal, persists it keyed by its
         r3_s256, and returns AAuth-Requirement with a resource token
         whose r3_uri/r3_s256 reference the proposal — either as a 401 the
         agent retries, or as a 202 Accepted deferred delivery that holds
         the invocation ([I-D.hardt-oauth-aauth-protocol], Deferred
         Delivery).  A resource that can hold the invocation SHOULD use
         202: the parameters never leave its hands, so the verification in
         step 3 disappears and the agent never reconstructs the call.  The
         token carries only the reference, not the parameters.
     2.  *Approval.* The agent sends the resource token to its PS as for
         any challenge, with the auth token it presented on the call as
         presented_token ([I-D.hardt-oauth-aauth-protocol], Auth Token
         Request).  The issuer fetches the proposal and evaluates
         parameters per policy; the PS renders display for user consent.
         On approval, the per-call auth token the issuer returns echoes
         the proposal's r3_uri/r3_s256 and lists the now-approved
         operation in r3_granted.  It expires no later than the auth token
         presented on the call ([I-D.hardt-oauth-aauth-protocol], Auth
         Token Structure).
     3.  *Enforced completion.* Under 202, the resource executes the held
         call when a valid per-call auth token arrives at the pending URL;
         there are no parameters to verify, because the agent never re-
         sends the call.  Under 401, the agent retries the actual call
         with the per-call auth token, and the resource recovers the
         proposal from its store via r3_s256 and MUST verify that the
         agent's actual parameters match the approved proposal: inline
         parameter values MUST be compared structurally (JSON value
         equality — member order and insignificant whitespace do not
         affect the result), and for any parameter represented as a digest
         the resource MUST verify that BASE64URL(SHA-256(presented-value))
         equals the stored s256, so the agent MUST present those values

         byte-identically.  If anything differs, the resource MUST reject
         the call.  An approval to email one recipient cannot be replayed
         against another.
     4.  *Single use.* The grant is consumed by the call it approved, on
         either delivery.  A resource MUST NOT execute more than one
         invocation under one per-call auth token: under 202, completion
         consumes the pending record; under 401, the resource MUST mark
         the stored proposal consumed when it executes the call.  A
         repeated presentation of the same per-call auth token is answered
         from the retained result, keyed by the auth token's jti, per the
         Deferred Delivery rules of AAuth Protocol
         ([I-D.hardt-oauth-aauth-protocol]).  Under 202, the pending URL
         answers from that record, not with 410 Gone, until the retention
         ends ([I-D.hardt-oauth-aauth-protocol], Pending URL Security).

     A per-call approval can take longer than the auth token the agent
     presented on the call has left to live, and the per-call auth token
     cannot outlive it (step 2).  If that auth token expires before the
     person approves, the PS answers expired_presented_token
     ([I-D.hardt-oauth-aauth-protocol], Token Endpoint Error Codes).  The
     agent then refreshes top down ([I-D.hardt-oauth-aauth-protocol],
     Expiry and the Refresh Margin) and resubmits the call, which the
     resource challenges again against the agent's new auth token.  The PS
     SHOULD apply the approval it already recorded rather than ask the
     person again ([I-D.hardt-oauth-aauth-protocol], Resource Token
     Structure).  Under 202 delivery, the held invocation is re-requested:
     the agent sends the call again rather than polling the original
     pending URL.
-/
/-- §10.2 step 3: "inline parameter values MUST be compared structurally (JSON
value equality — member order and insignificant whitespace do not affect the
result)". -/
inductive JsonSame : (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal) → (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal) → Prop where
  | null : JsonSame .null .null
  | boolean {b : Bool} : JsonSame (.boolean b) (.boolean b)
  | number {n : JsonProtoSpec.Decimal} : JsonSame (.number n) (.number n)
  | string {s : List Char} : JsonSame (.string s) (.string s)
  | array {xs ys : List (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal)} : JsonSameItems xs ys → JsonSame (.array xs) (.array ys)
  | object {xs ys ys' : List (List Char × (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal))} :
      ys'.Perm ys → JsonSameMembers xs ys' → JsonSame (.object xs) (.object ys)

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.2:
  10.2.  Flow

     1.  *Per-call challenge.* The agent invokes an r3_per_call operation.
         The resource builds the proposal, persists it keyed by its
         r3_s256, and returns AAuth-Requirement with a resource token
         whose r3_uri/r3_s256 reference the proposal — either as a 401 the
         agent retries, or as a 202 Accepted deferred delivery that holds
         the invocation ([I-D.hardt-oauth-aauth-protocol], Deferred
         Delivery).  A resource that can hold the invocation SHOULD use
         202: the parameters never leave its hands, so the verification in
         step 3 disappears and the agent never reconstructs the call.  The
         token carries only the reference, not the parameters.
     2.  *Approval.* The agent sends the resource token to its PS as for
         any challenge, with the auth token it presented on the call as
         presented_token ([I-D.hardt-oauth-aauth-protocol], Auth Token
         Request).  The issuer fetches the proposal and evaluates
         parameters per policy; the PS renders display for user consent.
         On approval, the per-call auth token the issuer returns echoes
         the proposal's r3_uri/r3_s256 and lists the now-approved
         operation in r3_granted.  It expires no later than the auth token
         presented on the call ([I-D.hardt-oauth-aauth-protocol], Auth
         Token Structure).
     3.  *Enforced completion.* Under 202, the resource executes the held
         call when a valid per-call auth token arrives at the pending URL;
         there are no parameters to verify, because the agent never re-
         sends the call.  Under 401, the agent retries the actual call
         with the per-call auth token, and the resource recovers the
         proposal from its store via r3_s256 and MUST verify that the
         agent's actual parameters match the approved proposal: inline
         parameter values MUST be compared structurally (JSON value
         equality — member order and insignificant whitespace do not
         affect the result), and for any parameter represented as a digest
         the resource MUST verify that BASE64URL(SHA-256(presented-value))
         equals the stored s256, so the agent MUST present those values

         byte-identically.  If anything differs, the resource MUST reject
         the call.  An approval to email one recipient cannot be replayed
         against another.
     4.  *Single use.* The grant is consumed by the call it approved, on
         either delivery.  A resource MUST NOT execute more than one
         invocation under one per-call auth token: under 202, completion
         consumes the pending record; under 401, the resource MUST mark
         the stored proposal consumed when it executes the call.  A
         repeated presentation of the same per-call auth token is answered
         from the retained result, keyed by the auth token's jti, per the
         Deferred Delivery rules of AAuth Protocol
         ([I-D.hardt-oauth-aauth-protocol]).  Under 202, the pending URL
         answers from that record, not with 410 Gone, until the retention
         ends ([I-D.hardt-oauth-aauth-protocol], Pending URL Security).

     A per-call approval can take longer than the auth token the agent
     presented on the call has left to live, and the per-call auth token
     cannot outlive it (step 2).  If that auth token expires before the
     person approves, the PS answers expired_presented_token
     ([I-D.hardt-oauth-aauth-protocol], Token Endpoint Error Codes).  The
     agent then refreshes top down ([I-D.hardt-oauth-aauth-protocol],
     Expiry and the Refresh Margin) and resubmits the call, which the
     resource challenges again against the agent's new auth token.  The PS
     SHOULD apply the approval it already recorded rather than ask the
     person again ([I-D.hardt-oauth-aauth-protocol], Resource Token
     Structure).  Under 202 delivery, the held invocation is re-requested:
     the agent sends the call again rather than polling the original
     pending URL.
-/
inductive JsonSameItems : List (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal) → List (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal) → Prop where
  | nil : JsonSameItems [] []
  | cons {x y : (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal)} {xs ys : List (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal)} :
      JsonSame x y → JsonSameItems xs ys → JsonSameItems (x :: xs) (y :: ys)

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.2:
  10.2.  Flow

     1.  *Per-call challenge.* The agent invokes an r3_per_call operation.
         The resource builds the proposal, persists it keyed by its
         r3_s256, and returns AAuth-Requirement with a resource token
         whose r3_uri/r3_s256 reference the proposal — either as a 401 the
         agent retries, or as a 202 Accepted deferred delivery that holds
         the invocation ([I-D.hardt-oauth-aauth-protocol], Deferred
         Delivery).  A resource that can hold the invocation SHOULD use
         202: the parameters never leave its hands, so the verification in
         step 3 disappears and the agent never reconstructs the call.  The
         token carries only the reference, not the parameters.
     2.  *Approval.* The agent sends the resource token to its PS as for
         any challenge, with the auth token it presented on the call as
         presented_token ([I-D.hardt-oauth-aauth-protocol], Auth Token
         Request).  The issuer fetches the proposal and evaluates
         parameters per policy; the PS renders display for user consent.
         On approval, the per-call auth token the issuer returns echoes
         the proposal's r3_uri/r3_s256 and lists the now-approved
         operation in r3_granted.  It expires no later than the auth token
         presented on the call ([I-D.hardt-oauth-aauth-protocol], Auth
         Token Structure).
     3.  *Enforced completion.* Under 202, the resource executes the held
         call when a valid per-call auth token arrives at the pending URL;
         there are no parameters to verify, because the agent never re-
         sends the call.  Under 401, the agent retries the actual call
         with the per-call auth token, and the resource recovers the
         proposal from its store via r3_s256 and MUST verify that the
         agent's actual parameters match the approved proposal: inline
         parameter values MUST be compared structurally (JSON value
         equality — member order and insignificant whitespace do not
         affect the result), and for any parameter represented as a digest
         the resource MUST verify that BASE64URL(SHA-256(presented-value))
         equals the stored s256, so the agent MUST present those values

         byte-identically.  If anything differs, the resource MUST reject
         the call.  An approval to email one recipient cannot be replayed
         against another.
     4.  *Single use.* The grant is consumed by the call it approved, on
         either delivery.  A resource MUST NOT execute more than one
         invocation under one per-call auth token: under 202, completion
         consumes the pending record; under 401, the resource MUST mark
         the stored proposal consumed when it executes the call.  A
         repeated presentation of the same per-call auth token is answered
         from the retained result, keyed by the auth token's jti, per the
         Deferred Delivery rules of AAuth Protocol
         ([I-D.hardt-oauth-aauth-protocol]).  Under 202, the pending URL
         answers from that record, not with 410 Gone, until the retention
         ends ([I-D.hardt-oauth-aauth-protocol], Pending URL Security).

     A per-call approval can take longer than the auth token the agent
     presented on the call has left to live, and the per-call auth token
     cannot outlive it (step 2).  If that auth token expires before the
     person approves, the PS answers expired_presented_token
     ([I-D.hardt-oauth-aauth-protocol], Token Endpoint Error Codes).  The
     agent then refreshes top down ([I-D.hardt-oauth-aauth-protocol],
     Expiry and the Refresh Margin) and resubmits the call, which the
     resource challenges again against the agent's new auth token.  The PS
     SHOULD apply the approval it already recorded rather than ask the
     person again ([I-D.hardt-oauth-aauth-protocol], Resource Token
     Structure).  Under 202 delivery, the held invocation is re-requested:
     the agent sends the call again rather than polling the original
     pending URL.
-/
inductive JsonSameMembers :
    List (List Char × (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal)) → List (List Char × (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal)) → Prop where
  | nil : JsonSameMembers [] []
  | cons {n : List Char} {x y : (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal)} {xs ys : List (List Char × (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal))} :
      JsonSame x y → JsonSameMembers xs ys → JsonSameMembers ((n, x) :: xs) ((n, y) :: ys)
end

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.2:
  10.2.  Flow

     1.  *Per-call challenge.* The agent invokes an r3_per_call operation.
         The resource builds the proposal, persists it keyed by its
         r3_s256, and returns AAuth-Requirement with a resource token
         whose r3_uri/r3_s256 reference the proposal — either as a 401 the
         agent retries, or as a 202 Accepted deferred delivery that holds
         the invocation ([I-D.hardt-oauth-aauth-protocol], Deferred
         Delivery).  A resource that can hold the invocation SHOULD use
         202: the parameters never leave its hands, so the verification in
         step 3 disappears and the agent never reconstructs the call.  The
         token carries only the reference, not the parameters.
     2.  *Approval.* The agent sends the resource token to its PS as for
         any challenge, with the auth token it presented on the call as
         presented_token ([I-D.hardt-oauth-aauth-protocol], Auth Token
         Request).  The issuer fetches the proposal and evaluates
         parameters per policy; the PS renders display for user consent.
         On approval, the per-call auth token the issuer returns echoes
         the proposal's r3_uri/r3_s256 and lists the now-approved
         operation in r3_granted.  It expires no later than the auth token
         presented on the call ([I-D.hardt-oauth-aauth-protocol], Auth
         Token Structure).
     3.  *Enforced completion.* Under 202, the resource executes the held
         call when a valid per-call auth token arrives at the pending URL;
         there are no parameters to verify, because the agent never re-
         sends the call.  Under 401, the agent retries the actual call
         with the per-call auth token, and the resource recovers the
         proposal from its store via r3_s256 and MUST verify that the
         agent's actual parameters match the approved proposal: inline
         parameter values MUST be compared structurally (JSON value
         equality — member order and insignificant whitespace do not
         affect the result), and for any parameter represented as a digest
         the resource MUST verify that BASE64URL(SHA-256(presented-value))
         equals the stored s256, so the agent MUST present those values

         byte-identically.  If anything differs, the resource MUST reject
         the call.  An approval to email one recipient cannot be replayed
         against another.
     4.  *Single use.* The grant is consumed by the call it approved, on
         either delivery.  A resource MUST NOT execute more than one
         invocation under one per-call auth token: under 202, completion
         consumes the pending record; under 401, the resource MUST mark
         the stored proposal consumed when it executes the call.  A
         repeated presentation of the same per-call auth token is answered
         from the retained result, keyed by the auth token's jti, per the
         Deferred Delivery rules of AAuth Protocol
         ([I-D.hardt-oauth-aauth-protocol]).  Under 202, the pending URL
         answers from that record, not with 410 Gone, until the retention
         ends ([I-D.hardt-oauth-aauth-protocol], Pending URL Security).

     A per-call approval can take longer than the auth token the agent
     presented on the call has left to live, and the per-call auth token
     cannot outlive it (step 2).  If that auth token expires before the
     person approves, the PS answers expired_presented_token
     ([I-D.hardt-oauth-aauth-protocol], Token Endpoint Error Codes).  The
     agent then refreshes top down ([I-D.hardt-oauth-aauth-protocol],
     Expiry and the Refresh Margin) and resubmits the call, which the
     resource challenges again against the agent's new auth token.  The PS
     SHOULD apply the approval it already recorded rather than ask the
     person again ([I-D.hardt-oauth-aauth-protocol], Resource Token
     Structure).  Under 202 delivery, the held invocation is re-requested:
     the agent sends the call again rather than polling the original
     pending URL.
-/
/-- One parameter of the actual call: its JSON value and the bytes of the
value as the agent presented it. -/
structure Presented where
  value : (JsonProtoSpec.ValueOf (List Char) JsonProtoSpec.Decimal)
  bytes : Wire.Bytes

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.2:
  10.2.  Flow

     1.  *Per-call challenge.* The agent invokes an r3_per_call operation.
         The resource builds the proposal, persists it keyed by its
         r3_s256, and returns AAuth-Requirement with a resource token
         whose r3_uri/r3_s256 reference the proposal — either as a 401 the
         agent retries, or as a 202 Accepted deferred delivery that holds
         the invocation ([I-D.hardt-oauth-aauth-protocol], Deferred
         Delivery).  A resource that can hold the invocation SHOULD use
         202: the parameters never leave its hands, so the verification in
         step 3 disappears and the agent never reconstructs the call.  The
         token carries only the reference, not the parameters.
     2.  *Approval.* The agent sends the resource token to its PS as for
         any challenge, with the auth token it presented on the call as
         presented_token ([I-D.hardt-oauth-aauth-protocol], Auth Token
         Request).  The issuer fetches the proposal and evaluates
         parameters per policy; the PS renders display for user consent.
         On approval, the per-call auth token the issuer returns echoes
         the proposal's r3_uri/r3_s256 and lists the now-approved
         operation in r3_granted.  It expires no later than the auth token
         presented on the call ([I-D.hardt-oauth-aauth-protocol], Auth
         Token Structure).
     3.  *Enforced completion.* Under 202, the resource executes the held
         call when a valid per-call auth token arrives at the pending URL;
         there are no parameters to verify, because the agent never re-
         sends the call.  Under 401, the agent retries the actual call
         with the per-call auth token, and the resource recovers the
         proposal from its store via r3_s256 and MUST verify that the
         agent's actual parameters match the approved proposal: inline
         parameter values MUST be compared structurally (JSON value
         equality — member order and insignificant whitespace do not
         affect the result), and for any parameter represented as a digest
         the resource MUST verify that BASE64URL(SHA-256(presented-value))
         equals the stored s256, so the agent MUST present those values

         byte-identically.  If anything differs, the resource MUST reject
         the call.  An approval to email one recipient cannot be replayed
         against another.
     4.  *Single use.* The grant is consumed by the call it approved, on
         either delivery.  A resource MUST NOT execute more than one
         invocation under one per-call auth token: under 202, completion
         consumes the pending record; under 401, the resource MUST mark
         the stored proposal consumed when it executes the call.  A
         repeated presentation of the same per-call auth token is answered
         from the retained result, keyed by the auth token's jti, per the
         Deferred Delivery rules of AAuth Protocol
         ([I-D.hardt-oauth-aauth-protocol]).  Under 202, the pending URL
         answers from that record, not with 410 Gone, until the retention
         ends ([I-D.hardt-oauth-aauth-protocol], Pending URL Security).

     A per-call approval can take longer than the auth token the agent
     presented on the call has left to live, and the per-call auth token
     cannot outlive it (step 2).  If that auth token expires before the
     person approves, the PS answers expired_presented_token
     ([I-D.hardt-oauth-aauth-protocol], Token Endpoint Error Codes).  The
     agent then refreshes top down ([I-D.hardt-oauth-aauth-protocol],
     Expiry and the Refresh Margin) and resubmits the call, which the
     resource challenges again against the agent's new auth token.  The PS
     SHOULD apply the approval it already recorded rather than ask the
     person again ([I-D.hardt-oauth-aauth-protocol], Resource Token
     Structure).  Under 202 delivery, the held invocation is re-requested:
     the agent sends the call again rather than polling the original
     pending URL.
-/
/-- §10.2 step 3: the actual parameters match the approved proposal. Inline
values are JSON-equal; for a digest the resource "MUST verify that
BASE64URL(SHA-256(presented-value)) equals the stored s256". The parameter
names are the same, in any order. -/
def ParametersMatch (proposal : List (List Char × ProposalValue))
    (actual : List (List Char × Presented)) : Prop :=
  ∃ actual', actual'.Perm actual ∧
    List.Forall₂ (fun (p : List Char × ProposalValue) (a : List Char × Presented) =>
      p.1 = a.1 ∧ match p.2 with
        | .inline v => JsonSame v a.2.value
        | .digest s256 _ _ => r3S256 a.2.bytes = s256) proposal actual'

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7:
  7.  R3 Document

     An R3 document is a JSON object published by the resource at a URI.
     It describes the authorization semantics for a class of access: what
     operations are covered (in vocabulary format), what the access means
     in human terms, and what consequences it carries.

     The document MUST be served over HTTPS.  The resource MUST require a
     valid HTTP Message Signature on requests to R3 document URIs, and
     MUST reject requests not signed by the AS or the PS entitled to that
     document Section 11.1.  Agents cannot fetch R3 documents.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [
         { "tool": "create_calendar_event" },
         { "tool": "modify_calendar_event" }
       ],
       "account": "dick@example.com",
       "display": {
         "summary": "Create and modify events on your work calendar (dick@example.com)",
         "implications": "Meetings can be scheduled or rescheduled. Existing events can be modified.",
         "data_accessed": "Event titles, times, attendees, and descriptions in the work calendar",
         "irreversible": "Sent meeting invitations cannot be unsent"
       }
     }

draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.
-/
/-- The wire view of R3 documents and calls. -/
structure DocumentWire (f : Formats) where
  /-- The bytes a fetched document was served as. -/
  served : f.Bytes → Wire.Bytes
  /-- The fields those bytes parse to, as a JSON object (§7). -/
  fields : Wire.Bytes → Option Fields
  /-- The parameters of an actual call, as presented. -/
  actual : f.Json → Option (List (List Char × Presented))
  /-- The parameters of a proposed call, as the proposal states them (§10.1). -/
  proposed : f.Json → Option (List (List Char × ProposalValue))
  /-- The vocabularies the resource advertises (§4.1, r3_vocabularies). -/
  advertised : List (List Char)

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.

draft-hardt-aauth-r3-00 10.2:
  10.2.  Flow

     1.  *Per-call challenge.* The agent invokes an r3_per_call operation.
         The resource builds the proposal, persists it keyed by its
         r3_s256, and returns AAuth-Requirement with a resource token
         whose r3_uri/r3_s256 reference the proposal — either as a 401 the
         agent retries, or as a 202 Accepted deferred delivery that holds
         the invocation ([I-D.hardt-oauth-aauth-protocol], Deferred
         Delivery).  A resource that can hold the invocation SHOULD use
         202: the parameters never leave its hands, so the verification in
         step 3 disappears and the agent never reconstructs the call.  The
         token carries only the reference, not the parameters.
     2.  *Approval.* The agent sends the resource token to its PS as for
         any challenge, with the auth token it presented on the call as
         presented_token ([I-D.hardt-oauth-aauth-protocol], Auth Token
         Request).  The issuer fetches the proposal and evaluates
         parameters per policy; the PS renders display for user consent.
         On approval, the per-call auth token the issuer returns echoes
         the proposal's r3_uri/r3_s256 and lists the now-approved
         operation in r3_granted.  It expires no later than the auth token
         presented on the call ([I-D.hardt-oauth-aauth-protocol], Auth
         Token Structure).
     3.  *Enforced completion.* Under 202, the resource executes the held
         call when a valid per-call auth token arrives at the pending URL;
         there are no parameters to verify, because the agent never re-
         sends the call.  Under 401, the agent retries the actual call
         with the per-call auth token, and the resource recovers the
         proposal from its store via r3_s256 and MUST verify that the
         agent's actual parameters match the approved proposal: inline
         parameter values MUST be compared structurally (JSON value
         equality — member order and insignificant whitespace do not
         affect the result), and for any parameter represented as a digest
         the resource MUST verify that BASE64URL(SHA-256(presented-value))
         equals the stored s256, so the agent MUST present those values

         byte-identically.  If anything differs, the resource MUST reject
         the call.  An approval to email one recipient cannot be replayed
         against another.
     4.  *Single use.* The grant is consumed by the call it approved, on
         either delivery.  A resource MUST NOT execute more than one
         invocation under one per-call auth token: under 202, completion
         consumes the pending record; under 401, the resource MUST mark
         the stored proposal consumed when it executes the call.  A
         repeated presentation of the same per-call auth token is answered
         from the retained result, keyed by the auth token's jti, per the
         Deferred Delivery rules of AAuth Protocol
         ([I-D.hardt-oauth-aauth-protocol]).  Under 202, the pending URL
         answers from that record, not with 410 Gone, until the retention
         ends ([I-D.hardt-oauth-aauth-protocol], Pending URL Security).

     A per-call approval can take longer than the auth token the agent
     presented on the call has left to live, and the per-call auth token
     cannot outlive it (step 2).  If that auth token expires before the
     person approves, the PS answers expired_presented_token
     ([I-D.hardt-oauth-aauth-protocol], Token Endpoint Error Codes).  The
     agent then refreshes top down ([I-D.hardt-oauth-aauth-protocol],
     Expiry and the Refresh Margin) and resubmits the call, which the
     resource challenges again against the agent's new auth token.  The PS
     SHOULD apply the approval it already recorded rather than ask the
     person again ([I-D.hardt-oauth-aauth-protocol], Resource Token
     Structure).  Under 202 delivery, the held invocation is re-requested:
     the agent sends the call again rather than polling the original
     pending URL.
-/
/-- `loadDocument` and `sameParameters` mean what §§7.2 and 10.2 say. A
loaded document's served bytes hash to the reference's r3_s256 and parse to
fields with an advertised vocabulary; `sameParameters` holds exactly when the
actual call's parameters match the proposal's. -/
structure DocumentsRealized (api : Interface f) (wire : DocumentWire f) : Prop where
  load : ∀ reference document, api.loadDocument reference = some document →
    ContentAddressed (octets (api.text reference.digest)) (wire.served document.bytes) ∧
    ∃ doc, wire.fields (wire.served document.bytes) = some doc ∧
      doc.vocabulary ∈ wire.advertised
  same : ∀ actual proposed, api.sameParameters actual proposed ↔
    ∃ params presented, wire.actual actual.parameters = some presented ∧
      wire.proposed proposed.parameters = some params ∧
      proposed.operation = actual.operation ∧ ParametersMatch params presented

end AAuth.Documents
