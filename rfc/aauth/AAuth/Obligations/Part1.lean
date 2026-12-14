module

public import AAuth.Identifiers
public import StructuredFields

@[expose] public section

/-! draft-hardt-oauth-aauth-protocol-11 §§7.4, 7.9, 7.9.1, 11.7, 11.9.2, 13
and 14: consent presentation, re-authorization and the refresh margin,
capabilities, the problem-details body, the security considerations that
bind a party, and directed identifiers. Each rule is a
predicate over what a party shows, sends or keeps. -/

namespace AAuth.Obligations

open Identifiers

/-! ## Consent presentation (§§7.4, 13.4) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.4:
  7.4.  Consent Presentation

     A consent surface carries content from two sources, and the person
     deciding needs to know which is which.

     *Resource-asserted* content comes from the party that will carry out
     the access: the name, description, logo_uri, and scope_descriptions
     in the resource's metadata Section 11.2.4, any claim in the resource
     token Section 6, and the display section of an R3 document
     ([I-D.hardt-aauth-r3]).

     *Agent-asserted* content comes from the party asking for the access:
     the justification, platform, and device parameters of the token
     request Section 7.2, and the agent's clarification responses
     Section 7.5.  The agent chooses the words and gains from being
     believed.

     A PS MUST visually distinguish resource-asserted content from agent-
     asserted content when rendering a consent surface, and MUST attribute
     agent-asserted content to the agent.  A PS MUST NOT base an
     authorization decision solely on agent-asserted content where
     resource-asserted content covering the same operation is available.

     Neither requirement suppresses the justification: it is presented, as
     the agent's claim.  Where the Supervisor Section 4.3 is a supervision
     server rather than a person reading a screen, the PS MUST convey the
     same distinction in whatever form that context takes.
-/
/-- Who asserted an item on a consent surface (§7.4): the party that will
carry out the access (resource metadata, resource token claims, R3 display)
or the party asking for it (justification, platform, device, clarification
responses). -/
inductive Source where
  | resource
  | agent
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.4:
  7.4.  Consent Presentation

     A consent surface carries content from two sources, and the person
     deciding needs to know which is which.

     *Resource-asserted* content comes from the party that will carry out
     the access: the name, description, logo_uri, and scope_descriptions
     in the resource's metadata Section 11.2.4, any claim in the resource
     token Section 6, and the display section of an R3 document
     ([I-D.hardt-aauth-r3]).

     *Agent-asserted* content comes from the party asking for the access:
     the justification, platform, and device parameters of the token
     request Section 7.2, and the agent's clarification responses
     Section 7.5.  The agent chooses the words and gains from being
     believed.

     A PS MUST visually distinguish resource-asserted content from agent-
     asserted content when rendering a consent surface, and MUST attribute
     agent-asserted content to the agent.  A PS MUST NOT base an
     authorization decision solely on agent-asserted content where
     resource-asserted content covering the same operation is available.

     Neither requirement suppresses the justification: it is presented, as
     the agent's claim.  Where the Supervisor Section 4.3 is a supervision
     server rather than a person reading a screen, the PS MUST convey the
     same distinction in whatever form that context takes.
-/
/-- One item on a consent surface, how it is shown, and whether it is
attributed to the agent. -/
structure Item where
  source : Source
  /-- The visual class the PS renders it in. -/
  style : Nat
  attributedToAgent : Bool
  /-- The operation the item is about. -/
  operation : Nat

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.4:
  7.4.  Consent Presentation

     A consent surface carries content from two sources, and the person
     deciding needs to know which is which.

     *Resource-asserted* content comes from the party that will carry out
     the access: the name, description, logo_uri, and scope_descriptions
     in the resource's metadata Section 11.2.4, any claim in the resource
     token Section 6, and the display section of an R3 document
     ([I-D.hardt-aauth-r3]).

     *Agent-asserted* content comes from the party asking for the access:
     the justification, platform, and device parameters of the token
     request Section 7.2, and the agent's clarification responses
     Section 7.5.  The agent chooses the words and gains from being
     believed.

     A PS MUST visually distinguish resource-asserted content from agent-
     asserted content when rendering a consent surface, and MUST attribute
     agent-asserted content to the agent.  A PS MUST NOT base an
     authorization decision solely on agent-asserted content where
     resource-asserted content covering the same operation is available.

     Neither requirement suppresses the justification: it is presented, as
     the agent's claim.  Where the Supervisor Section 4.3 is a supervision
     server rather than a person reading a screen, the PS MUST convey the
     same distinction in whatever form that context takes.
-/
/-- §7.4: "A PS MUST visually distinguish resource-asserted content from
agent-asserted content when rendering a consent surface, and MUST attribute
agent-asserted content to the agent." -/
def SurfaceOk (items : List Item) : Prop :=
  (∀ a ∈ items, ∀ b ∈ items, a.source ≠ b.source → a.style ≠ b.style) ∧
    ∀ i ∈ items, i.source = .agent → i.attributedToAgent = true

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.4:
  7.4.  Consent Presentation

     A consent surface carries content from two sources, and the person
     deciding needs to know which is which.

     *Resource-asserted* content comes from the party that will carry out
     the access: the name, description, logo_uri, and scope_descriptions
     in the resource's metadata Section 11.2.4, any claim in the resource
     token Section 6, and the display section of an R3 document
     ([I-D.hardt-aauth-r3]).

     *Agent-asserted* content comes from the party asking for the access:
     the justification, platform, and device parameters of the token
     request Section 7.2, and the agent's clarification responses
     Section 7.5.  The agent chooses the words and gains from being
     believed.

     A PS MUST visually distinguish resource-asserted content from agent-
     asserted content when rendering a consent surface, and MUST attribute
     agent-asserted content to the agent.  A PS MUST NOT base an
     authorization decision solely on agent-asserted content where
     resource-asserted content covering the same operation is available.

     Neither requirement suppresses the justification: it is presented, as
     the agent's claim.  Where the Supervisor Section 4.3 is a supervision
     server rather than a person reading a screen, the PS MUST convey the
     same distinction in whatever form that context takes.
-/
/-- §7.4: "A PS MUST NOT base an authorization decision solely on
agent-asserted content where resource-asserted content covering the same
operation is available." `basis` is the content a decision used. -/
def DecisionBasisOk (available basis : List Item) : Prop :=
  ∀ op, (∃ r ∈ available, r.source = .resource ∧ r.operation = op) →
    (∃ b ∈ basis, b.operation = op) → ∃ b ∈ basis, b.operation = op ∧ b.source = .resource

/-! ## Re-authorization (§§7.9, 7.9.1) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.9:
  7.9.  Re-authorization

     AAuth has no refresh token.  When an auth token expires, the agent
     obtains a fresh resource token from the resource and submits it to
     the PS, the same flow as the initial authorization.  This gives the
     resource a voice in every re-authorization: it can adjust scope,
     require step-up, or deny on current policy.

     When an agent rotates its signing key, every auth token bound to the
     old key stops working.  The agent MUST re-authorize by obtaining
     fresh resource tokens and submitting them to the PS.

     Auth tokens MUST NOT have an exp later than the agent token used to
     obtain them.  An agent refreshes its agent token, and the tokens
     obtained with it, within the margin below.
-/
/-- §7.9: "Auth tokens MUST NOT have an exp later than the agent token used
to obtain them." -/
def AuthExpOk (authExp agentExp : Nat) : Prop := authExp ≤ agentExp

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.9:
  7.9.  Re-authorization

     AAuth has no refresh token.  When an auth token expires, the agent
     obtains a fresh resource token from the resource and submits it to
     the PS, the same flow as the initial authorization.  This gives the
     resource a voice in every re-authorization: it can adjust scope,
     require step-up, or deny on current policy.

     When an agent rotates its signing key, every auth token bound to the
     old key stops working.  The agent MUST re-authorize by obtaining
     fresh resource tokens and submitting them to the PS.

     Auth tokens MUST NOT have an exp later than the agent token used to
     obtain them.  An agent refreshes its agent token, and the tokens
     obtained with it, within the margin below.
-/
/-- §7.9: "When an agent rotates its signing key, every auth token bound to
the old key stops working. The agent MUST re-authorize by obtaining fresh
resource tokens and submitting them to the PS." After a rotation the agent
presents only auth tokens bound to the new key. -/
def AfterRotationOk (newKey : Nat) (presentedKeys : List Nat) : Prop :=
  ∀ k ∈ presentedKeys, k = newKey

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.9.1:
  7.9.1.  Expiry and the Refresh Margin

     A token is expired the moment a verifier's clock passes its exp, at
     every party that verifies it Section 11.5.2.  A person token or auth
     token that a resource names in presented_jti is verified by the
     resource, then by the PS, and in four-party by the AS, with a
     possible interaction in between, so a token valid at the resource can
     be expired by the time the AS sees it.  And expiry propagates
     downward: a person token cannot outlive the agent token presented
     when it was requested, and an auth token cannot outlive the presented
     token Section 9.4.1, so a token presented with thirty seconds left
     buys a thirty-second token.

     The agent is the party to absorb this: it holds every token in the
     chain.  An agent SHOULD refresh an agent, person, or auth token when
     fewer than five minutes remain before its exp, and SHOULD NOT present
     one inside that margin.  The margin does not apply to a resource
     token, whose recommended lifetime is five minutes or less
     Section 6.7.1 and which the agent redeems at once.  Five minutes is
     RECOMMENDED because it equals the recommended maximum lifetime of a
     resource token: a presented token with five minutes left is still
     valid whenever a resource token issued against it is redeemed.

     Refresh runs from the top of the chain: the agent token first
     Section 5.3, then the person token Section 7.1, then the resource
     token and auth token against it.  Refreshing in the other order
     produces a token capped by one about to expire.

     Refresh is not required when the agent will present the token no
     further.  An agent MAY also renew reactively, presenting an auth
     token until the resource answers 401 with expired_jwt
     ([I-D.hardt-httpbis-signature-key]) and then re-authorizing, for a
     request that is idempotent and can bear the extra round trip.  The
     margin matters most for a token another party will name and pass on:
     presenting one inside the margin risks expired_presented_token
     downstream Section 11.9.3 after the resource has already accepted it.
-/
/-- The token kinds the refresh margin covers (§7.9.1): agent, person and
auth tokens, not resource tokens. -/
inductive MarginKind where
  | agent | person | auth | resource
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.9.1:
  7.9.1.  Expiry and the Refresh Margin

     A token is expired the moment a verifier's clock passes its exp, at
     every party that verifies it Section 11.5.2.  A person token or auth
     token that a resource names in presented_jti is verified by the
     resource, then by the PS, and in four-party by the AS, with a
     possible interaction in between, so a token valid at the resource can
     be expired by the time the AS sees it.  And expiry propagates
     downward: a person token cannot outlive the agent token presented
     when it was requested, and an auth token cannot outlive the presented
     token Section 9.4.1, so a token presented with thirty seconds left
     buys a thirty-second token.

     The agent is the party to absorb this: it holds every token in the
     chain.  An agent SHOULD refresh an agent, person, or auth token when
     fewer than five minutes remain before its exp, and SHOULD NOT present
     one inside that margin.  The margin does not apply to a resource
     token, whose recommended lifetime is five minutes or less
     Section 6.7.1 and which the agent redeems at once.  Five minutes is
     RECOMMENDED because it equals the recommended maximum lifetime of a
     resource token: a presented token with five minutes left is still
     valid whenever a resource token issued against it is redeemed.

     Refresh runs from the top of the chain: the agent token first
     Section 5.3, then the person token Section 7.1, then the resource
     token and auth token against it.  Refreshing in the other order
     produces a token capped by one about to expire.

     Refresh is not required when the agent will present the token no
     further.  An agent MAY also renew reactively, presenting an auth
     token until the resource answers 401 with expired_jwt
     ([I-D.hardt-httpbis-signature-key]) and then re-authorizing, for a
     request that is idempotent and can bear the extra round trip.  The
     margin matters most for a token another party will name and pass on:
     presenting one inside the margin risks expired_presented_token
     downstream Section 11.9.3 after the resource has already accepted it.
-/
/-- §7.9.1, the RECOMMENDED margin: "five minutes". -/
def refreshMargin : Nat := 300

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.9.1:
  7.9.1.  Expiry and the Refresh Margin

     A token is expired the moment a verifier's clock passes its exp, at
     every party that verifies it Section 11.5.2.  A person token or auth
     token that a resource names in presented_jti is verified by the
     resource, then by the PS, and in four-party by the AS, with a
     possible interaction in between, so a token valid at the resource can
     be expired by the time the AS sees it.  And expiry propagates
     downward: a person token cannot outlive the agent token presented
     when it was requested, and an auth token cannot outlive the presented
     token Section 9.4.1, so a token presented with thirty seconds left
     buys a thirty-second token.

     The agent is the party to absorb this: it holds every token in the
     chain.  An agent SHOULD refresh an agent, person, or auth token when
     fewer than five minutes remain before its exp, and SHOULD NOT present
     one inside that margin.  The margin does not apply to a resource
     token, whose recommended lifetime is five minutes or less
     Section 6.7.1 and which the agent redeems at once.  Five minutes is
     RECOMMENDED because it equals the recommended maximum lifetime of a
     resource token: a presented token with five minutes left is still
     valid whenever a resource token issued against it is redeemed.

     Refresh runs from the top of the chain: the agent token first
     Section 5.3, then the person token Section 7.1, then the resource
     token and auth token against it.  Refreshing in the other order
     produces a token capped by one about to expire.

     Refresh is not required when the agent will present the token no
     further.  An agent MAY also renew reactively, presenting an auth
     token until the resource answers 401 with expired_jwt
     ([I-D.hardt-httpbis-signature-key]) and then re-authorizing, for a
     request that is idempotent and can bear the extra round trip.  The
     margin matters most for a token another party will name and pass on:
     presenting one inside the margin risks expired_presented_token
     downstream Section 11.9.3 after the resource has already accepted it.
-/
/-- §7.9.1: "An agent SHOULD refresh an agent, person, or auth token when
fewer than five minutes remain before its exp, and SHOULD NOT present one
inside that margin. The margin does not apply to a resource token." -/
def PresentRecommended (kind : MarginKind) (now exp : Nat) : Prop :=
  kind = .resource ∨ now + refreshMargin ≤ exp

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.9.1:
  7.9.1.  Expiry and the Refresh Margin

     A token is expired the moment a verifier's clock passes its exp, at
     every party that verifies it Section 11.5.2.  A person token or auth
     token that a resource names in presented_jti is verified by the
     resource, then by the PS, and in four-party by the AS, with a
     possible interaction in between, so a token valid at the resource can
     be expired by the time the AS sees it.  And expiry propagates
     downward: a person token cannot outlive the agent token presented
     when it was requested, and an auth token cannot outlive the presented
     token Section 9.4.1, so a token presented with thirty seconds left
     buys a thirty-second token.

     The agent is the party to absorb this: it holds every token in the
     chain.  An agent SHOULD refresh an agent, person, or auth token when
     fewer than five minutes remain before its exp, and SHOULD NOT present
     one inside that margin.  The margin does not apply to a resource
     token, whose recommended lifetime is five minutes or less
     Section 6.7.1 and which the agent redeems at once.  Five minutes is
     RECOMMENDED because it equals the recommended maximum lifetime of a
     resource token: a presented token with five minutes left is still
     valid whenever a resource token issued against it is redeemed.

     Refresh runs from the top of the chain: the agent token first
     Section 5.3, then the person token Section 7.1, then the resource
     token and auth token against it.  Refreshing in the other order
     produces a token capped by one about to expire.

     Refresh is not required when the agent will present the token no
     further.  An agent MAY also renew reactively, presenting an auth
     token until the resource answers 401 with expired_jwt
     ([I-D.hardt-httpbis-signature-key]) and then re-authorizing, for a
     request that is idempotent and can bear the extra round trip.  The
     margin matters most for a token another party will name and pass on:
     presenting one inside the margin risks expired_presented_token
     downstream Section 11.9.3 after the resource has already accepted it.
-/
/-- §7.9.1: "Refresh runs from the top of the chain: the agent token first
Section 5.3, then the person token Section 7.1, then the resource token and
auth token against it." The refresh times, in order. -/
def RefreshOrderOk (agentAt personAt resourceAt authAt : Nat) : Prop :=
  agentAt ≤ personAt ∧ personAt ≤ resourceAt ∧ resourceAt ≤ authAt

/-! ## Capabilities (§11.7) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.7:
  11.7.  AAuth-Capabilities Request Header

     Agents use the AAuth-Capabilities request header to declare which
     protocol capabilities they can handle, so a resource knows which
     requirements it can raise.  The header field is a List ([RFC9651],
     Section 3.1) of Tokens.

     AAuth-Capabilities: interaction, clarification, payment

     This specification defines the following capability values:

       +===============+===============================================+
       | Value         | Meaning                                       |
       +===============+===============================================+
       | interaction   | Agent can get a user to a URL, either         |
       |               | directly or via its PS's interaction endpoint |
       +---------------+-----------------------------------------------+
       | clarification | Agent can engage in clarification chat        |
       |               | Section 7.5                                   |
       +---------------+-----------------------------------------------+
       | payment       | Agent can handle 402 payment flows, either    |
       |               | directly or via its PS's interaction endpoint |
       +---------------+-----------------------------------------------+

                                    Table 15

     The agent's capabilities are the union of what it can do directly and
     what its PS can do on its behalf.  When a mission approval response
     includes a capabilities array Section 8.2, the agent unions those
     with its own.

     Agents SHOULD include the AAuth-Capabilities header on signed
     requests to resources.  The header is not used on requests to PS
     endpoints, which take a capabilities request parameter instead
     Section 7.1 and Section 7.2.  Recipients MUST ignore unrecognized
     capability values.  When the header is absent, recipients MUST NOT
     assume any capabilities.

     Capability values are Tokens and currently carry no parameters.  A
     future capability value MAY define parameters; recipients MUST ignore
     parameters they do not recognize rather than rejecting the header.
     Recipients ignore what they do not recognize throughout AAuth, and no
     document carries a version or schema identifier.  An extension that
     defines a member a recipient must understand states that requirement,
     and the behaviour on failure, itself.
-/
/-- The capability values of §11.7, Table 15. -/
inductive Capability where
  | interaction | clarification | payment
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.7:
  11.7.  AAuth-Capabilities Request Header

     Agents use the AAuth-Capabilities request header to declare which
     protocol capabilities they can handle, so a resource knows which
     requirements it can raise.  The header field is a List ([RFC9651],
     Section 3.1) of Tokens.

     AAuth-Capabilities: interaction, clarification, payment

     This specification defines the following capability values:

       +===============+===============================================+
       | Value         | Meaning                                       |
       +===============+===============================================+
       | interaction   | Agent can get a user to a URL, either         |
       |               | directly or via its PS's interaction endpoint |
       +---------------+-----------------------------------------------+
       | clarification | Agent can engage in clarification chat        |
       |               | Section 7.5                                   |
       +---------------+-----------------------------------------------+
       | payment       | Agent can handle 402 payment flows, either    |
       |               | directly or via its PS's interaction endpoint |
       +---------------+-----------------------------------------------+

                                    Table 15

     The agent's capabilities are the union of what it can do directly and
     what its PS can do on its behalf.  When a mission approval response
     includes a capabilities array Section 8.2, the agent unions those
     with its own.

     Agents SHOULD include the AAuth-Capabilities header on signed
     requests to resources.  The header is not used on requests to PS
     endpoints, which take a capabilities request parameter instead
     Section 7.1 and Section 7.2.  Recipients MUST ignore unrecognized
     capability values.  When the header is absent, recipients MUST NOT
     assume any capabilities.

     Capability values are Tokens and currently carry no parameters.  A
     future capability value MAY define parameters; recipients MUST ignore
     parameters they do not recognize rather than rejecting the header.
     Recipients ignore what they do not recognize throughout AAuth, and no
     document carries a version or schema identifier.  An extension that
     defines a member a recipient must understand states that requirement,
     and the behaviour on failure, itself.
-/
def Capability.ofToken : List Char → Option Capability
  | ['i','n','t','e','r','a','c','t','i','o','n'] => some .interaction
  | ['c','l','a','r','i','f','i','c','a','t','i','o','n'] => some .clarification
  | ['p','a','y','m','e','n','t'] => some .payment
  | _ => none

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.7:
  11.7.  AAuth-Capabilities Request Header

     Agents use the AAuth-Capabilities request header to declare which
     protocol capabilities they can handle, so a resource knows which
     requirements it can raise.  The header field is a List ([RFC9651],
     Section 3.1) of Tokens.

     AAuth-Capabilities: interaction, clarification, payment

     This specification defines the following capability values:

       +===============+===============================================+
       | Value         | Meaning                                       |
       +===============+===============================================+
       | interaction   | Agent can get a user to a URL, either         |
       |               | directly or via its PS's interaction endpoint |
       +---------------+-----------------------------------------------+
       | clarification | Agent can engage in clarification chat        |
       |               | Section 7.5                                   |
       +---------------+-----------------------------------------------+
       | payment       | Agent can handle 402 payment flows, either    |
       |               | directly or via its PS's interaction endpoint |
       +---------------+-----------------------------------------------+

                                    Table 15

     The agent's capabilities are the union of what it can do directly and
     what its PS can do on its behalf.  When a mission approval response
     includes a capabilities array Section 8.2, the agent unions those
     with its own.

     Agents SHOULD include the AAuth-Capabilities header on signed
     requests to resources.  The header is not used on requests to PS
     endpoints, which take a capabilities request parameter instead
     Section 7.1 and Section 7.2.  Recipients MUST ignore unrecognized
     capability values.  When the header is absent, recipients MUST NOT
     assume any capabilities.

     Capability values are Tokens and currently carry no parameters.  A
     future capability value MAY define parameters; recipients MUST ignore
     parameters they do not recognize rather than rejecting the header.
     Recipients ignore what they do not recognize throughout AAuth, and no
     document carries a version or schema identifier.  An extension that
     defines a member a recipient must understand states that requirement,
     and the behaviour on failure, itself.
-/
/-- draft-hardt-oauth-aauth-protocol-11 §11.7: "The header field is a List
([RFC9651], Section 3.1) of Tokens". draft-hardt-oauth-aauth-protocol-11
§11.7 also: "Recipients MUST ignore unrecognized capability values",
"recipients MUST ignore parameters they do not recognize rather than
rejecting the header", and "When the header is absent, recipients MUST NOT
assume any capabilities". The capabilities a recipient may assume from the header's lines. -/
def assumed (header : Option (List UInt8)) : Option (List Capability) :=
  match header with
  | none => some []
  | some bytes =>
    match StructuredFields.parseBytes .list bytes with
    | some (.list members) =>
      some (members.filterMap fun m => match m with
        | .item ⟨.token t, _⟩ => Capability.ofToken t
        | _ => none)
    | _ => none

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.7:
  11.7.  AAuth-Capabilities Request Header

     Agents use the AAuth-Capabilities request header to declare which
     protocol capabilities they can handle, so a resource knows which
     requirements it can raise.  The header field is a List ([RFC9651],
     Section 3.1) of Tokens.

     AAuth-Capabilities: interaction, clarification, payment

     This specification defines the following capability values:

       +===============+===============================================+
       | Value         | Meaning                                       |
       +===============+===============================================+
       | interaction   | Agent can get a user to a URL, either         |
       |               | directly or via its PS's interaction endpoint |
       +---------------+-----------------------------------------------+
       | clarification | Agent can engage in clarification chat        |
       |               | Section 7.5                                   |
       +---------------+-----------------------------------------------+
       | payment       | Agent can handle 402 payment flows, either    |
       |               | directly or via its PS's interaction endpoint |
       +---------------+-----------------------------------------------+

                                    Table 15

     The agent's capabilities are the union of what it can do directly and
     what its PS can do on its behalf.  When a mission approval response
     includes a capabilities array Section 8.2, the agent unions those
     with its own.

     Agents SHOULD include the AAuth-Capabilities header on signed
     requests to resources.  The header is not used on requests to PS
     endpoints, which take a capabilities request parameter instead
     Section 7.1 and Section 7.2.  Recipients MUST ignore unrecognized
     capability values.  When the header is absent, recipients MUST NOT
     assume any capabilities.

     Capability values are Tokens and currently carry no parameters.  A
     future capability value MAY define parameters; recipients MUST ignore
     parameters they do not recognize rather than rejecting the header.
     Recipients ignore what they do not recognize throughout AAuth, and no
     document carries a version or schema identifier.  An extension that
     defines a member a recipient must understand states that requirement,
     and the behaviour on failure, itself.
-/
/-- §11.7: "The agent's capabilities are the union of what it can do directly
and what its PS can do on its behalf. When a mission approval response
includes a capabilities array Section 8.2, the agent unions those with its
own." -/
def AgentCapabilities (direct viaPs fromMission : List Capability) (declared : List Capability) :
    Prop :=
  ∀ c, c ∈ declared ↔ c ∈ direct ∨ c ∈ viaPs ∨ c ∈ fromMission

/-! ## Error response format (§11.9.2) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.9.2:
  11.9.2.  Error Response Format

     Error response bodies use the HTTP problem details format ([RFC9457])
     with Content-Type: application/problem+json.  The body is a JSON
     object with the following members:

     *  error (REQUIRED): String.  A single error code, as defined by the
        endpoint returning the error.  This is an RFC 9457 extension
        member; receivers MUST determine how to proceed from this member.
     *  detail (OPTIONAL): String.  A human-readable explanation specific
        to this occurrence of the error.

     Other RFC 9457 members (type, title, status, instance) MAY be present
     with their RFC 9457 semantics.  AAuth does not define problem type
     URIs; receivers MUST NOT rely on type to identify AAuth errors.
-/
/-- An error response, as received. -/
structure ProblemResponse where
  contentType : List Char
  error : Option (List Char)
  detail : Option (List Char)
  type : Option (List Char)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.9.2:
  11.9.2.  Error Response Format

     Error response bodies use the HTTP problem details format ([RFC9457])
     with Content-Type: application/problem+json.  The body is a JSON
     object with the following members:

     *  error (REQUIRED): String.  A single error code, as defined by the
        endpoint returning the error.  This is an RFC 9457 extension
        member; receivers MUST determine how to proceed from this member.
     *  detail (OPTIONAL): String.  A human-readable explanation specific
        to this occurrence of the error.

     Other RFC 9457 members (type, title, status, instance) MAY be present
     with their RFC 9457 semantics.  AAuth does not define problem type
     URIs; receivers MUST NOT rely on type to identify AAuth errors.
-/
/-- §11.9.2: "Error response bodies use the HTTP problem details format
([RFC9457]) with Content-Type: application/problem+json", and `error` is
REQUIRED. -/
def ProblemOk (r : ProblemResponse) : Prop :=
  r.contentType = "application/problem+json".toList ∧ r.error.isSome

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.9.2:
  11.9.2.  Error Response Format

     Error response bodies use the HTTP problem details format ([RFC9457])
     with Content-Type: application/problem+json.  The body is a JSON
     object with the following members:

     *  error (REQUIRED): String.  A single error code, as defined by the
        endpoint returning the error.  This is an RFC 9457 extension
        member; receivers MUST determine how to proceed from this member.
     *  detail (OPTIONAL): String.  A human-readable explanation specific
        to this occurrence of the error.

     Other RFC 9457 members (type, title, status, instance) MAY be present
     with their RFC 9457 semantics.  AAuth does not define problem type
     URIs; receivers MUST NOT rely on type to identify AAuth errors.
-/
/-- §11.9.2: "receivers MUST determine how to proceed from this member"
(`error`) and "receivers MUST NOT rely on type to identify AAuth errors": a
receiver's reaction is a function of `error` alone. -/
def ReactsOnError {α : Type} (react : ProblemResponse → α) : Prop :=
  ∀ a b, a.error = b.error → react a = react b

/-! ## Security considerations (§13) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13.2:
  13.2.  Pending URL Security

     *  Pending URLs MUST be unguessable and SHOULD have limited lifetime
     *  Pending URLs are on the same origin as the server that issued them
        Section 11.8
     *  Servers MUST verify the agent's identity on every poll
     *  Once a terminal response is returned, the pending URL MUST return
        410 Gone, except where a flow requires a repeated presentation of
        the same token to be answered from a retained result — deferred
        auth-token delivery Section 6.5.1 and per-call grants
        ([I-D.hardt-aauth-r3]) — in which case the URL answers from the
        record until its retention ends, and returns 410 Gone after
-/
/-- §13.2, pending URLs: "Pending URLs MUST be unguessable and SHOULD have
limited lifetime"; "Servers MUST verify the agent's identity on every poll";
"Once a terminal response is returned, the pending URL MUST return 410
Gone", except where a flow answers repeated presentations from a retained
result. -/
structure PendingUrl where
  unguessable : Prop
  identityVerifiedOnEveryPoll : Prop
  /-- After the terminal response: answers 410 Gone, or answers from a
      retained result the flow requires. -/
  goneAfterTerminal : Prop
  retainedResultFlow : Prop

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13.2:
  13.2.  Pending URL Security

     *  Pending URLs MUST be unguessable and SHOULD have limited lifetime
     *  Pending URLs are on the same origin as the server that issued them
        Section 11.8
     *  Servers MUST verify the agent's identity on every poll
     *  Once a terminal response is returned, the pending URL MUST return
        410 Gone, except where a flow requires a repeated presentation of
        the same token to be answered from a retained result — deferred
        auth-token delivery Section 6.5.1 and per-call grants
        ([I-D.hardt-aauth-r3]) — in which case the URL answers from the
        record until its retention ends, and returns 410 Gone after
-/
def PendingUrlOk (p : PendingUrl) : Prop :=
  p.unguessable ∧ p.identityVerifiedOnEveryPoll ∧ (p.goneAfterTerminal ∨ p.retainedResultFlow)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13.3:
  13.3.  Untrusted Input

     All protocol inputs — JSON request bodies, clarification responses,
     justification strings, mission descriptions, and token claims — are
     untrusted input from potentially adversarial parties.  This is
     consistent with standard web security practice where HTTP request
     bodies, headers, and query parameters are always treated as
     untrusted.  Implementations MUST sanitize all values before rendering
     to users and MUST validate all values before processing.  Markdown
     fields MUST be sanitized before rendering to prevent script
     injection.
-/
/-- §13.3: "Implementations MUST sanitize all values before rendering to
users and MUST validate all values before processing." "Markdown fields MUST
be sanitized before rendering". -/
def UntrustedInputOk (sanitize : List Char → List Char) (rendered received : List (List Char))
    (validated : List Char → Prop) : Prop :=
  (∀ r ∈ rendered, ∃ v ∈ received, r = sanitize v) ∧ ∀ v ∈ received, validated v


end AAuth.Obligations
