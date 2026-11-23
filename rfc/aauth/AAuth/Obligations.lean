module

public import AAuth.Identifiers
public import StructuredFields

@[expose] public section

/-! draft-hardt-oauth-aauth-protocol-11 §§7.4, 7.9, 7.9.1, 11.7, 11.9.2, 13
and 14: consent presentation, re-authorization and the refresh margin,
capabilities, the problem-details body, the security considerations that
bind a party, and directed identifiers (audit finding U17). Each rule is a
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

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13:
  13.  Security Considerations

  13.1.  Proof-of-Possession

     All AAuth tokens are proof-of-possession tokens: the holder must
     prove possession of the private key corresponding to the public key
     in the token's cnf claim.  Agent tokens bind that key to an agent
     identity and auth tokens bind an authorization grant to it; resource
     tokens bind the request to the resource's own identity, which is what
     prevents one resource being substituted for another in the
     authorization flow.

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

  13.4.  Agent Control of the Consent Surface

     The justification is written by the party requesting the access and
     rendered on the surface where the person decides whether to grant it.
     Sanitizing it prevents script injection; it does not prevent the
     agent from describing the access as something other than what the
     resource says it is, understating what an operation touches, or
     asserting a purpose the resource's own description and
     scope_descriptions contradict.  The same holds for platform, device,
     and clarification responses, all of which are agent-attested.

     The mitigation is attribution rather than filtering.  A PS MUST
     distinguish resource-asserted from agent-asserted content, and MUST
     NOT decide on agent-asserted content alone where resource-asserted
     content covering the same operation is available Section 7.4.  A PS
     that renders the agent's text and the resource's text with the same
     weight has given the agent an equal voice in describing its own
     request.

  13.5.  Interaction Code Misdirection

     An attacker could attempt to trick a user into approving an
     authorization request by directing them to an interaction URL with
     the attacker's code.  The PS mitigates this by displaying the full
     request context — the agent's identity, the resource being accessed,
     and the requested scope — so the user can recognize requests they did
     not initiate.  A stronger mitigation is for the PS to interact
     directly with the user via a pre-established channel (push
     notification, email, or existing session) using requirement=approval,
     which eliminates the possibility of misdirection through attacker-
     supplied links entirely.

     The reverse threat — an attacker who knows a pending request's
     interaction URL but not its code and tries to guess it to drive the
     interaction — is bounded by the code-format rules in
     Section 11.6.3.1.  The minimum 40 bits of entropy make a single guess
     overwhelmingly likely to fail, and the mandatory rate-limit
     terminates the pending interaction after a few failed attempts,
     capping total guesses far below the entropy bound.  These entropy and
     rate-limit requirements are the brute-force defense; they complement
     the user-recognition and pre-established-channel defenses above,
     which address misdirection of a legitimate code rather than recovery
     of an unknown one.

  13.6.  Link Relation Security

     An aauth-resource link Section 11.2.5 is a statement by whoever
     controls the response that carries it, not by the resource it names.
     Two limits keep that harmless.  The target is constrained to a well-
     known URL and the fetched document is verified against the URL it
     came from, so a link cannot cause an agent to accept metadata the
     resource did not publish; and the relation plays no part in key
     discovery, so it cannot affect what any verifier trusts.

     What a link can do is steer.  A page an attacker controls can point
     an agent at a resource the person did not intend, and the agent will
     then request a person token naming that resource and present it
     there.  The answer is the one the protocol already gives for any
     resource an agent meets for the first time: the person token endpoint
     puts the question to the person, presenting the resource's own name
     and description Section 7.1, and a person token carries no
     authorization Section 13.11.  An agent SHOULD record where it found a
     link, so that a resource introduced by a third-party page is
     distinguishable from one the person named.  An agent that parses HTML
     to find the relation is reading untrusted input Section 13.3.

  13.7.  Trust Posture in PS Authorization Access

     In three-party mode, the resource has no AS of its own — it accepts
     identity claims and consent from whichever PS issued the person token
     it verified.  This is a deliberate trust posture: the resource
     externalizes identity claim issuance while retaining policy
     enforcement.  Resources MUST apply their own policy on the resulting
     claims rather than treating the PS-issued auth token as a bearer
     authorization.  Resources that need policy decisions made externally
     (per-resource scope enforcement, organizational gating, billing)
     should deploy an AS and use four-party mode.

     Because identity assertion does not require pre-registration, the
     resource follows the same protocol flow whether it is meeting the
     user for the first time or recognizing a returning one.  The auth
     token's (iss, sub) pair is a stable identifier per user per PS — the
     resource looks up the tuple and creates a new user record on a miss,
     matches an existing one on a hit.  As in many OIDC deployments,
     registration and login are the same flow; the resource's own logic
     distinguishes the two outcomes.  In multi-tenant deployments the auth
     token MAY also carry a tenant claim ([OpenID.Enterprise]); (iss,
     tenant, sub) identifies a user within an organization, and (iss,
     tenant) identifies the organization itself — useful for grouping
     users from the same employer or account.

     The PS MUST protect its signing keys with appropriate rigor —
     compromise of a PS's signing key allows forgery of identity claims
     for every resource that accepts that PS.

  13.8.  Person Token Exposure

     A person token identifies the person to a resource before any
     authorization decision, on every request that carries one including
     those the resource refuses.  A resource therefore learns of people
     whose agents it never serves.

     The directed sub bounds the exposure to one (PS, resource) pair.  The
     PS bounds it further: it decides whether to issue at all, and SHOULD
     treat the first person token for a given resource as requiring the
     person's approval Section 7.1.

     A person token grants nothing from the PS.  Disclosure to a party
     without the signing key leaks a directed identifier and nothing more:
     cnf prevents that party from presenting it.  The party that holds the
     key can present it at the one resource in aud, and a resource that
     serves on identity alone Section 4.2.3 serves it; that exposure is
     bounded by the token's single audience and its one-hour lifetime, not
     by cnf.

  13.9.  Continuity, Not Identity Proofing

     A person token proves "the same entity again", not a verified legal
     identity.  The protocol does not state what standard, if any, a PS
     applied before recognizing a person, and a resource MUST NOT infer
     one Section 7.1.1.  Continuity is sufficient for most resource
     access: authorizing an agent, keeping an account stable across agents
     and sessions, applying per-person policy.  A resource requiring more
     — an age check, a residency check, regulated onboarding — obtains it
     out of band or through claims a person server explicitly asserts.

  13.10.  Organization Identification

     The OPTIONAL tenant claim declares the organization the person
     belongs to, and unlike sub it is not directed — the same value
     appears at every resource the organization's agents reach.

     That is deliberate.  It lets a resource apply organizational policy
     before it issues anything: recognise a contracted customer, or rate-
     limit and refuse an organization whose agents are abusing it.
     Without it a resource's only lever at first contact is the person
     server, which is far too coarse — refusing one would refuse every
     organization that uses it — and pairwise sub otherwise makes one
     organization's agents indistinguishable from many unrelated people.

     tenant is organizational context and MUST NOT be treated as part of
     the person's identifier, which is (iss, sub) Section 14.1.

  13.11.  Person Token Is Not Authorization

     A PS-issued auth token and a person token carry the same iss, dwk,
     aud, sub, and cnf.  Only typ distinguishes them.  A resource that
     verifies the signature and reads sub without checking typ accepts a
     person token wherever it accepts an auth token.

     Implementations MUST check typ before acting on any AAuth JWT, and
     MUST reject aa-person+jwt where an auth token is required
     Section 7.1.4.  Deployments SHOULD test this case explicitly; it
     fails open. upstream_token is not such a place: it accepts either
     type, and the recipient reads typ to choose the verification
     Section 9.4.5.

  13.12.  Incremental Consent

     A mission can be updated Section 8.4, and an update may broaden the
     work as well as narrow it.  An agent could therefore propose a modest
     mission, obtain easy approval, and broaden it in steps each small
     enough to wave through, arriving somewhere the person would have
     refused had it been proposed at the outset.

     The person's acceptance is required at every step, so no single step
     is unauthorized.  What erodes is the person's sense of the whole.  A
     PS SHOULD present the accumulated picture — the approved description
     together with the updates already accepted — when asking the person
     to accept another, rather than the increment alone.

     The same erosion is available through a series of separate missions,
     so this is a property of incremental approval rather than of the
     update mechanism.  It is stated here because the update mechanism
     makes it cheap.

  13.13.  PS Approval Endpoint Authentication

     When the PS approval/consent endpoint is reachable beyond a single-
     user local deployment, the PS MUST authenticate the approving party
     before acting on a consent or denial decision.  Acceptable mechanisms
     include an operator session cookie, a signed request from an
     authenticated operator, or an equivalent out-of-band channel.

     An unauthenticated approval endpoint allows a remote party to consent
     on the user's behalf — a privilege escalation that breaks the agent-
     person binding invariant Section 13.14.  A locally-trusted PS
     (loopback only, no external network reachability) is exempt from this
     requirement provided it enforces OS-level access controls on the
     loopback interface.

  13.14.  Agent-Person Binding

     The PS MUST ensure that each agent is associated with exactly one
     person.  This one-to-one binding is a trust invariant — it ensures
     that every action an agent takes is attributable to a single
     accountable party.

     The binding is typically established lazily — when the person first
     authorizes the agent at the PS via the interaction flow.  The PS
     recognizes a returning agent by (agent_token.iss, agent_token.sub);
     on first interaction with a new tuple for a person, the PS SHOULD
     treat it as a new-agent enrollment and surface this clearly at the
     consent screen, displaying the agent provider's name and logo (from
     agent provider metadata) alongside any agent-supplied display values
     (platform, device) provided in the request.  An organization
     administrator may pre-authorize agents for the organization.  Once
     established, the PS MUST NOT allow a different person to claim the
     same agent.  If an agent's association needs to change (e.g., an
     employee leaves an organization), the existing binding MUST be
     revoked and a new binding established.

     A request carrying upstream_token Section 10.1.1 neither uses nor
     establishes a binding.  The intermediary acts for each person whose
     upstream token it presents, and the PS issues for the person that
     token identifies Section 10.1.1.1.  The binding the invariant
     protects is the calling agent's, which the PS applied when it issued
     the person token the chain began with.

     This invariant enables:

     *  *Accountability*: Every authorization decision traces to a single
        person.
     *  *Consent integrity*: Consent granted by one person cannot be
        exercised by a different person through the same agent.
     *  *Audit*: The PS can provide a complete record of an agent's
        actions on behalf of its person.
     *  *Revocation*: Revoking an agent's association with its person
        immediately prevents the agent from obtaining new auth tokens.

  13.15.  PS as High-Value Target

     The PS is a centralized authority that sees every authorization in a
     mission.  PS implementations MUST apply appropriate security controls
     including access control, audit logging, and monitoring.  Compromise
     of a PS could affect all agents and missions it manages.

     Several architectural properties mitigate this centralization risk.
     The person chooses their PS — no other party in the protocol imposes
     a PS, and the person can migrate to a different PS at any time.  The
     PS MAY delegate authentication to an identity provider chosen by the
     person or organization (e.g., an enterprise IdP via OIDC federation),
     reducing the PS's role in credential management.  The PS MAY also
     delegate policy evaluation to external services selected by the
     person, so that consent and authorization decisions are not solely
     determined by the PS operator.  To the rest of the protocol, the PS
     presents a single interface regardless of how it is composed
     internally.

  13.16.  TLS Requirements

     All HTTPS connections MUST use TLS 1.2 or later, following the
     recommendations in BCP 195 [RFC9325].

  13.17.  Non-Repudiation and Audit After Key Rotation

     AAuth signatures prove authenticity at request time: a valid HTTP
     Message Signature shows that the signer held the private key bound to
     the presented identity when the request was made (proof-of-
     possession).  This is request-time authentication, not long-term non-
     repudiation.  Agent keys are short-lived and agent providers rotate
     their JWKS; once a key is removed from the issuer's JWKS, a signature
     made with it can no longer be verified by re-fetching the JWKS later.
     The persistent identifiers — the agent token's sub and the person's
     directed sub — do not by themselves cryptographically prove that a
     specific key signed a specific request at a specific time once that
     key is gone.

     This is partly by design — short-lived keys and directed identifiers
     Section 14.1 limit long-term linkability.  Deployments that require
     durable audit or non-repudiation beyond a key's lifetime SHOULD
     capture the evidence at verification time, while the key is still
     discoverable, rather than relying on re-verification later:

     *  *Archive the verified artifacts.* At verification time, record the
        signed request (covered components and signature), the Signature-
        Key value (the presented key or JWT), the verification result, and
        a trusted timestamp.  Optionally snapshot the issuer's JWKS entry
        (kid + JWK) so the key binding can be re-checked independently of
        later rotation.
     *  *Use external timestamping or transparency logs* where stronger
        non-repudiation is needed — for example, RFC 3161 [RFC3161]
        timestamps over the signed request, or appending verification
        records to a tamper-evident log.
     *  *Bind audit records to durable identifiers.* Index archived
        records by (iss, sub) for agents and by jti for tokens, so later
        review can attribute activity even though the signing key is no
        longer live.

     These measures trade privacy for durability: archived signatures and
     keys are correlatable, so deployments MUST balance audit retention
     against the privacy-preserving properties of short-lived keys and
     directed identifiers Section 14, and apply appropriate retention
     limits and access controls.

     A related case is the verifier that is the first to see the artifact,
     minutes or hours after it was signed.  There the question is not
     whether evidence survives key rotation but whether the artifact was
     valid when it was signed, and the signed created parameter answers it
     Section 11.3.4.2.
-/
/-- What a party does in its deployment, for the obligations §13 places on
it that no message shows. -/
structure Deployment where
  /-- §13.7: "Resources MUST apply their own policy on the resulting claims
      rather than treating the PS-issued auth token as a bearer
      authorization." -/
  resourceAppliesPolicy : Prop
  /-- §13.7: "The PS MUST protect its signing keys with appropriate rigor". -/
  psProtectsKeys : Prop
  /-- §13.9: the protocol "does not state what standard, if any, a PS applied
      before recognizing a person, and a resource MUST NOT infer one". -/
  resourceInfersNoAssurance : Prop
  /-- §13.10: "tenant is organizational context and MUST NOT be treated as
      part of the person's identifier, which is (iss, sub)". -/
  tenantNotIdentifier : Prop
  /-- §13.11: "Implementations MUST check typ before acting on any AAuth
      JWT, and MUST reject aa-person+jwt where an auth token is required". -/
  typChecked : Prop
  /-- §13.13: beyond a single-user local deployment "the PS MUST
      authenticate the approving party before acting on a consent or denial
      decision". -/
  approverAuthenticated : Prop
  /-- §13.15: "PS implementations MUST apply appropriate security controls
      including access control, audit logging, and monitoring." -/
  psControls : Prop
  /-- §13.16: "All HTTPS connections MUST use TLS". -/
  tls : Prop
  /-- §13.17: deployments "MUST balance audit retention against the
      privacy-preserving properties of short-lived keys and directed
      identifiers Section 14, and apply appropriate retention limits and
      access controls". -/
  retentionLimits : Prop
  /-- §14.2: "PS implementations MUST apply appropriate access controls and
      data retention policies." -/
  psRetention : Prop

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13.7:
  13.7.  Trust Posture in PS Authorization Access

     In three-party mode, the resource has no AS of its own — it accepts
     identity claims and consent from whichever PS issued the person token
     it verified.  This is a deliberate trust posture: the resource
     externalizes identity claim issuance while retaining policy
     enforcement.  Resources MUST apply their own policy on the resulting
     claims rather than treating the PS-issued auth token as a bearer
     authorization.  Resources that need policy decisions made externally
     (per-resource scope enforcement, organizational gating, billing)
     should deploy an AS and use four-party mode.

     Because identity assertion does not require pre-registration, the
     resource follows the same protocol flow whether it is meeting the
     user for the first time or recognizing a returning one.  The auth
     token's (iss, sub) pair is a stable identifier per user per PS — the
     resource looks up the tuple and creates a new user record on a miss,
     matches an existing one on a hit.  As in many OIDC deployments,
     registration and login are the same flow; the resource's own logic
     distinguishes the two outcomes.  In multi-tenant deployments the auth
     token MAY also carry a tenant claim ([OpenID.Enterprise]); (iss,
     tenant, sub) identifies a user within an organization, and (iss,
     tenant) identifies the organization itself — useful for grouping
     users from the same employer or account.

     The PS MUST protect its signing keys with appropriate rigor —
     compromise of a PS's signing key allows forgery of identity claims
     for every resource that accepts that PS.

draft-hardt-oauth-aauth-protocol-11 13.9:
  13.9.  Continuity, Not Identity Proofing

     A person token proves "the same entity again", not a verified legal
     identity.  The protocol does not state what standard, if any, a PS
     applied before recognizing a person, and a resource MUST NOT infer
     one Section 7.1.1.  Continuity is sufficient for most resource
     access: authorizing an agent, keeping an account stable across agents
     and sessions, applying per-person policy.  A resource requiring more
     — an age check, a residency check, regulated onboarding — obtains it
     out of band or through claims a person server explicitly asserts.

draft-hardt-oauth-aauth-protocol-11 13.10:
  13.10.  Organization Identification

     The OPTIONAL tenant claim declares the organization the person
     belongs to, and unlike sub it is not directed — the same value
     appears at every resource the organization's agents reach.

     That is deliberate.  It lets a resource apply organizational policy
     before it issues anything: recognise a contracted customer, or rate-
     limit and refuse an organization whose agents are abusing it.
     Without it a resource's only lever at first contact is the person
     server, which is far too coarse — refusing one would refuse every
     organization that uses it — and pairwise sub otherwise makes one
     organization's agents indistinguishable from many unrelated people.

     tenant is organizational context and MUST NOT be treated as part of
     the person's identifier, which is (iss, sub) Section 14.1.

draft-hardt-oauth-aauth-protocol-11 13.11:
  13.11.  Person Token Is Not Authorization

     A PS-issued auth token and a person token carry the same iss, dwk,
     aud, sub, and cnf.  Only typ distinguishes them.  A resource that
     verifies the signature and reads sub without checking typ accepts a
     person token wherever it accepts an auth token.

     Implementations MUST check typ before acting on any AAuth JWT, and
     MUST reject aa-person+jwt where an auth token is required
     Section 7.1.4.  Deployments SHOULD test this case explicitly; it
     fails open. upstream_token is not such a place: it accepts either
     type, and the recipient reads typ to choose the verification
     Section 9.4.5.

draft-hardt-oauth-aauth-protocol-11 13.13:
  13.13.  PS Approval Endpoint Authentication

     When the PS approval/consent endpoint is reachable beyond a single-
     user local deployment, the PS MUST authenticate the approving party
     before acting on a consent or denial decision.  Acceptable mechanisms
     include an operator session cookie, a signed request from an
     authenticated operator, or an equivalent out-of-band channel.

     An unauthenticated approval endpoint allows a remote party to consent
     on the user's behalf — a privilege escalation that breaks the agent-
     person binding invariant Section 13.14.  A locally-trusted PS
     (loopback only, no external network reachability) is exempt from this
     requirement provided it enforces OS-level access controls on the
     loopback interface.

draft-hardt-oauth-aauth-protocol-11 13.15:
  13.15.  PS as High-Value Target

     The PS is a centralized authority that sees every authorization in a
     mission.  PS implementations MUST apply appropriate security controls
     including access control, audit logging, and monitoring.  Compromise
     of a PS could affect all agents and missions it manages.

     Several architectural properties mitigate this centralization risk.
     The person chooses their PS — no other party in the protocol imposes
     a PS, and the person can migrate to a different PS at any time.  The
     PS MAY delegate authentication to an identity provider chosen by the
     person or organization (e.g., an enterprise IdP via OIDC federation),
     reducing the PS's role in credential management.  The PS MAY also
     delegate policy evaluation to external services selected by the
     person, so that consent and authorization decisions are not solely
     determined by the PS operator.  To the rest of the protocol, the PS
     presents a single interface regardless of how it is composed
     internally.

draft-hardt-oauth-aauth-protocol-11 13.16:
  13.16.  TLS Requirements

     All HTTPS connections MUST use TLS 1.2 or later, following the
     recommendations in BCP 195 [RFC9325].

draft-hardt-oauth-aauth-protocol-11 13.17:
  13.17.  Non-Repudiation and Audit After Key Rotation

     AAuth signatures prove authenticity at request time: a valid HTTP
     Message Signature shows that the signer held the private key bound to
     the presented identity when the request was made (proof-of-
     possession).  This is request-time authentication, not long-term non-
     repudiation.  Agent keys are short-lived and agent providers rotate
     their JWKS; once a key is removed from the issuer's JWKS, a signature
     made with it can no longer be verified by re-fetching the JWKS later.
     The persistent identifiers — the agent token's sub and the person's
     directed sub — do not by themselves cryptographically prove that a
     specific key signed a specific request at a specific time once that
     key is gone.

     This is partly by design — short-lived keys and directed identifiers
     Section 14.1 limit long-term linkability.  Deployments that require
     durable audit or non-repudiation beyond a key's lifetime SHOULD
     capture the evidence at verification time, while the key is still
     discoverable, rather than relying on re-verification later:

     *  *Archive the verified artifacts.* At verification time, record the
        signed request (covered components and signature), the Signature-
        Key value (the presented key or JWT), the verification result, and
        a trusted timestamp.  Optionally snapshot the issuer's JWKS entry
        (kid + JWK) so the key binding can be re-checked independently of
        later rotation.
     *  *Use external timestamping or transparency logs* where stronger
        non-repudiation is needed — for example, RFC 3161 [RFC3161]
        timestamps over the signed request, or appending verification
        records to a tamper-evident log.
     *  *Bind audit records to durable identifiers.* Index archived
        records by (iss, sub) for agents and by jti for tokens, so later
        review can attribute activity even though the signing key is no
        longer live.

     These measures trade privacy for durability: archived signatures and
     keys are correlatable, so deployments MUST balance audit retention
     against the privacy-preserving properties of short-lived keys and
     directed identifiers Section 14, and apply appropriate retention
     limits and access controls.

     A related case is the verifier that is the first to see the artifact,
     minutes or hours after it was signed.  There the question is not
     whether evidence survives key rotation but whether the artifact was
     valid when it was signed, and the signed created parameter answers it
     Section 11.3.4.2.

draft-hardt-oauth-aauth-protocol-11 14.2:
  14.2.  PS Visibility

     In three-party and four-party modes, the PS sees every authorization
     request made by its agents — including the resource being accessed,
     the requested scope, and the mission context.  This centralized
     visibility enables governance and audit, but it also means the PS is
     a sensitive data aggregation point.  The person chooses to trust
     their PS with this visibility — no other party imposes the choice.
     PS implementations MUST apply appropriate access controls and data
     retention policies.

     In two-party mode, no PS is involved and there is no centralized
     visibility — the resource handles authorization directly with the
     agent.
-/
def DeploymentOk (d : Deployment) : Prop :=
  d.resourceAppliesPolicy ∧ d.psProtectsKeys ∧ d.resourceInfersNoAssurance ∧
    d.tenantNotIdentifier ∧ d.typChecked ∧ d.approverAuthenticated ∧ d.psControls ∧ d.tls ∧
    d.retentionLimits ∧ d.psRetention

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13.14:
  13.14.  Agent-Person Binding

     The PS MUST ensure that each agent is associated with exactly one
     person.  This one-to-one binding is a trust invariant — it ensures
     that every action an agent takes is attributable to a single
     accountable party.

     The binding is typically established lazily — when the person first
     authorizes the agent at the PS via the interaction flow.  The PS
     recognizes a returning agent by (agent_token.iss, agent_token.sub);
     on first interaction with a new tuple for a person, the PS SHOULD
     treat it as a new-agent enrollment and surface this clearly at the
     consent screen, displaying the agent provider's name and logo (from
     agent provider metadata) alongside any agent-supplied display values
     (platform, device) provided in the request.  An organization
     administrator may pre-authorize agents for the organization.  Once
     established, the PS MUST NOT allow a different person to claim the
     same agent.  If an agent's association needs to change (e.g., an
     employee leaves an organization), the existing binding MUST be
     revoked and a new binding established.

     A request carrying upstream_token Section 10.1.1 neither uses nor
     establishes a binding.  The intermediary acts for each person whose
     upstream token it presents, and the PS issues for the person that
     token identifies Section 10.1.1.1.  The binding the invariant
     protects is the calling agent's, which the PS applied when it issued
     the person token the chain began with.

     This invariant enables:

     *  *Accountability*: Every authorization decision traces to a single
        person.
     *  *Consent integrity*: Consent granted by one person cannot be
        exercised by a different person through the same agent.
     *  *Audit*: The PS can provide a complete record of an agent's
        actions on behalf of its person.
     *  *Revocation*: Revoking an agent's association with its person
        immediately prevents the agent from obtaining new auth tokens.
-/
/-- §13.14: "The PS MUST ensure that each agent is associated with exactly
one person"; "Once established, the PS MUST NOT allow a different person to
claim the same agent." A binding history: (agent, person) pairs in order,
with revocations. -/
inductive BindingEvent where
  | bind (agent person : Nat)
  | revoke (agent : Nat)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13.14:
  13.14.  Agent-Person Binding

     The PS MUST ensure that each agent is associated with exactly one
     person.  This one-to-one binding is a trust invariant — it ensures
     that every action an agent takes is attributable to a single
     accountable party.

     The binding is typically established lazily — when the person first
     authorizes the agent at the PS via the interaction flow.  The PS
     recognizes a returning agent by (agent_token.iss, agent_token.sub);
     on first interaction with a new tuple for a person, the PS SHOULD
     treat it as a new-agent enrollment and surface this clearly at the
     consent screen, displaying the agent provider's name and logo (from
     agent provider metadata) alongside any agent-supplied display values
     (platform, device) provided in the request.  An organization
     administrator may pre-authorize agents for the organization.  Once
     established, the PS MUST NOT allow a different person to claim the
     same agent.  If an agent's association needs to change (e.g., an
     employee leaves an organization), the existing binding MUST be
     revoked and a new binding established.

     A request carrying upstream_token Section 10.1.1 neither uses nor
     establishes a binding.  The intermediary acts for each person whose
     upstream token it presents, and the PS issues for the person that
     token identifies Section 10.1.1.1.  The binding the invariant
     protects is the calling agent's, which the PS applied when it issued
     the person token the chain began with.

     This invariant enables:

     *  *Accountability*: Every authorization decision traces to a single
        person.
     *  *Consent integrity*: Consent granted by one person cannot be
        exercised by a different person through the same agent.
     *  *Audit*: The PS can provide a complete record of an agent's
        actions on behalf of its person.
     *  *Revocation*: Revoking an agent's association with its person
        immediately prevents the agent from obtaining new auth tokens.
-/
def boundPerson : List BindingEvent → Nat → Option Nat
  | [], _ => none
  | .bind a p :: rest, agent => if a = agent then some p else boundPerson rest agent
  | .revoke a :: rest, agent => if a = agent then none else boundPerson rest agent

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13.14:
  13.14.  Agent-Person Binding

     The PS MUST ensure that each agent is associated with exactly one
     person.  This one-to-one binding is a trust invariant — it ensures
     that every action an agent takes is attributable to a single
     accountable party.

     The binding is typically established lazily — when the person first
     authorizes the agent at the PS via the interaction flow.  The PS
     recognizes a returning agent by (agent_token.iss, agent_token.sub);
     on first interaction with a new tuple for a person, the PS SHOULD
     treat it as a new-agent enrollment and surface this clearly at the
     consent screen, displaying the agent provider's name and logo (from
     agent provider metadata) alongside any agent-supplied display values
     (platform, device) provided in the request.  An organization
     administrator may pre-authorize agents for the organization.  Once
     established, the PS MUST NOT allow a different person to claim the
     same agent.  If an agent's association needs to change (e.g., an
     employee leaves an organization), the existing binding MUST be
     revoked and a new binding established.

     A request carrying upstream_token Section 10.1.1 neither uses nor
     establishes a binding.  The intermediary acts for each person whose
     upstream token it presents, and the PS issues for the person that
     token identifies Section 10.1.1.1.  The binding the invariant
     protects is the calling agent's, which the PS applied when it issued
     the person token the chain began with.

     This invariant enables:

     *  *Accountability*: Every authorization decision traces to a single
        person.
     *  *Consent integrity*: Consent granted by one person cannot be
        exercised by a different person through the same agent.
     *  *Audit*: The PS can provide a complete record of an agent's
        actions on behalf of its person.
     *  *Revocation*: Revoking an agent's association with its person
        immediately prevents the agent from obtaining new auth tokens.
-/
/-- A new binding of an agent is allowed only while it is unbound or bound to
the same person: a different person needs the old binding revoked first
(§13.14: "the existing binding MUST be revoked and a new binding
established"). The history is most recent first. -/
def BindingsOk : List BindingEvent → Prop
  | [] => True
  | .bind a p :: earlier =>
    BindingsOk earlier ∧ (boundPerson earlier a = none ∨ boundPerson earlier a = some p)
  | .revoke _ :: earlier => BindingsOk earlier

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 13.12:
  13.12.  Incremental Consent

     A mission can be updated Section 8.4, and an update may broaden the
     work as well as narrow it.  An agent could therefore propose a modest
     mission, obtain easy approval, and broaden it in steps each small
     enough to wave through, arriving somewhere the person would have
     refused had it been proposed at the outset.

     The person's acceptance is required at every step, so no single step
     is unauthorized.  What erodes is the person's sense of the whole.  A
     PS SHOULD present the accumulated picture — the approved description
     together with the updates already accepted — when asking the person
     to accept another, rather than the increment alone.

     The same erosion is available through a series of separate missions,
     so this is a property of incremental approval rather than of the
     update mechanism.  It is stated here because the update mechanism
     makes it cheap.
-/
/-- §13.12: "A PS SHOULD present the accumulated picture — the approved
description together with the updates already accepted — when asking the
person to accept another, rather than the increment alone." -/
def IncrementalConsentRecommended (approved : List Char) (accepted : List (List Char))
    (shown : List (List Char)) : Prop :=
  approved ∈ shown ∧ ∀ u ∈ accepted, u ∈ shown

/-! ## Directed identifiers (§14.1) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 14.1:
  14.1.  Directed Identifiers

     The PS SHOULD provide a pairwise pseudonymous user identifier (sub)
     per resource, preventing resources from correlating users across
     trust domains.  Each resource sees a different sub for the same user,
     preserving user privacy.

     A sub MUST be unique within the issuer, so (iss, sub) identifies the
     person unambiguously and tenant is never part of the identifier.  The
     same value MUST be used in the person token Section 7.1.2, in the
     resource token the resource derives from it, and in every auth token
     issued for that resource, and MUST NOT vary with the agent or its
     key.

     Directed identifiers limit correlation between resources.  They do
     not make a person's activity at one resource unlinkable across their
     agents: the agent signs with one key everywhere and that key appears
     in cnf in every token, so parties able to compare thumbprints
     correlate regardless of sub.

     The person token reduces what a resource learns before authorization
     rather than increasing it.  Presenting an agent token discloses the
     agent provider's domain and an agent identifier that is the same at
     every resource the agent visits — and because each agent belongs to
     exactly one person Section 13.14, that identifier is a globally
     correlatable pseudonym for the person.  A person token replaces both
     with an identifier scoped to the one resource receiving it.
-/
/-- One issued subject value: issuer, resource, the person it stands for,
the agent and key the token was obtained with, and the `sub` value. -/
structure Issued where
  issuer : Nat
  resource : Nat
  person : Nat
  agent : Nat
  key : Nat
  sub : Nat

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 14.1:
  14.1.  Directed Identifiers

     The PS SHOULD provide a pairwise pseudonymous user identifier (sub)
     per resource, preventing resources from correlating users across
     trust domains.  Each resource sees a different sub for the same user,
     preserving user privacy.

     A sub MUST be unique within the issuer, so (iss, sub) identifies the
     person unambiguously and tenant is never part of the identifier.  The
     same value MUST be used in the person token Section 7.1.2, in the
     resource token the resource derives from it, and in every auth token
     issued for that resource, and MUST NOT vary with the agent or its
     key.

     Directed identifiers limit correlation between resources.  They do
     not make a person's activity at one resource unlinkable across their
     agents: the agent signs with one key everywhere and that key appears
     in cnf in every token, so parties able to compare thumbprints
     correlate regardless of sub.

     The person token reduces what a resource learns before authorization
     rather than increasing it.  Presenting an agent token discloses the
     agent provider's domain and an agent identifier that is the same at
     every resource the agent visits — and because each agent belongs to
     exactly one person Section 13.14, that identifier is a globally
     correlatable pseudonym for the person.  A person token replaces both
     with an identifier scoped to the one resource receiving it.
-/
/-- §14.1: "A sub MUST be unique within the issuer, so (iss, sub) identifies
the person unambiguously"; "The same value MUST be used in the person token
Section 7.2, in the resource token the resource derives from it, and in
every auth token issued for that resource, and MUST NOT vary with the agent
or its key." -/
def SubjectsOk (issued : List Issued) : Prop :=
  (∀ a ∈ issued, ∀ b ∈ issued, a.issuer = b.issuer → a.sub = b.sub → a.person = b.person) ∧
    ∀ a ∈ issued, ∀ b ∈ issued, a.issuer = b.issuer → a.resource = b.resource →
      a.person = b.person → a.sub = b.sub

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 14.1:
  14.1.  Directed Identifiers

     The PS SHOULD provide a pairwise pseudonymous user identifier (sub)
     per resource, preventing resources from correlating users across
     trust domains.  Each resource sees a different sub for the same user,
     preserving user privacy.

     A sub MUST be unique within the issuer, so (iss, sub) identifies the
     person unambiguously and tenant is never part of the identifier.  The
     same value MUST be used in the person token Section 7.1.2, in the
     resource token the resource derives from it, and in every auth token
     issued for that resource, and MUST NOT vary with the agent or its
     key.

     Directed identifiers limit correlation between resources.  They do
     not make a person's activity at one resource unlinkable across their
     agents: the agent signs with one key everywhere and that key appears
     in cnf in every token, so parties able to compare thumbprints
     correlate regardless of sub.

     The person token reduces what a resource learns before authorization
     rather than increasing it.  Presenting an agent token discloses the
     agent provider's domain and an agent identifier that is the same at
     every resource the agent visits — and because each agent belongs to
     exactly one person Section 13.14, that identifier is a globally
     correlatable pseudonym for the person.  A person token replaces both
     with an identifier scoped to the one resource receiving it.
-/
/-- §14.1: "The PS SHOULD provide a pairwise pseudonymous user identifier"
per resource: different resources see different values for the same
person. -/
def PairwiseRecommended (issued : List Issued) : Prop :=
  ∀ a ∈ issued, ∀ b ∈ issued, a.issuer = b.issuer → a.person = b.person →
    a.resource ≠ b.resource → a.sub ≠ b.sub

end AAuth.Obligations
