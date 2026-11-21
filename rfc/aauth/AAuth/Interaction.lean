module

public import AAuth.Identifiers

@[expose] public section

/-! draft-hardt-oauth-aauth-protocol-11 §§11.6.3 and 11.6.3.1: the interaction
requirement and the interaction code a server issues and checks. -/

namespace AAuth.Interaction

open Identifiers

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.
-/
/-- §11.6.3.1: "Crockford base32 ..., the symbol set
    0123456789ABCDEFGHJKMNPQRSTVWXYZ". -/
def alphabet : Text :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
    'J', 'K', 'M', 'N', 'P', 'Q', 'R', 'S', 'T', 'V', 'W', 'X', 'Y', 'Z']

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.
-/
def symbol (c : Char) : Bool := alphabet.contains c

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.
-/
/-- "The hyphen carries no entropy and is not part of the code's value." -/
def codeValue (shown : Text) : Text := shown.filter (· != '-')

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.
-/
/-- A code a server may emit: "Servers MUST NOT emit codes containing
    characters outside this set, other than the optional grouping hyphen",
    and "A code MUST carry at least 40 bits of entropy, at least 8 Crockford
    base32 symbols". -/
def emittable (shown : Text) : Bool :=
  shown.all (fun c => symbol c || c == '-') && 8 ≤ (codeValue shown).length

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.
-/
/-- The entropy of a code whose symbols are "drawn from a cryptographically
    secure random source": five bits a symbol. -/
def entropyBits (shown : Text) : Nat := 5 * (codeValue shown).length

theorem emittable_entropy {shown : Text} (valid : emittable shown = true) :
    40 ≤ entropyBits shown := by
  simp only [emittable, Bool.and_eq_true, decide_eq_true_eq] at valid
  unfold entropyBits
  omega

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.
-/
def upper (c : Char) : Char := if lowerLetter c then Char.ofNat (c.toNat - 32) else c

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.
-/
/-- "on input MUST fold the Crockford decode aliases (I/L → 1, O → 0) before
    comparison", and "Comparison MUST be case-insensitive". -/
def fold (c : Char) : Char :=
  let u := upper c
  if u == 'I' || u == 'L' then '1' else if u == 'O' then '0' else u

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3:
  11.6.3.  Interaction Required

     When a server requires user action, such as authentication, consent,
     or payment approval, it returns a 202 Accepted response:

     HTTP/1.1 202 Accepted
     AAuth-Requirement:
         requirement=interaction;
         url="https://example.com/interact";
         code="A1B2-C3D4"
     Location: /pending/f7a3b9c
     Retry-After: 0

     The AAuth-Requirement header MUST include the following parameters:

     *  url (String): The interaction URL where the user completes the
        required action.  MUST use the https scheme and MUST NOT contain
        query or fragment components.
     *  code (String): An interaction code that links the agent's pending
        request to the user's session at the interaction URL.  Generated
        and compared per Section 11.6.3.1.

     The response MUST also include:

     *  Location: A URL the agent polls (with GET) for a terminal
        response.
     *  Retry-After: Recommended polling interval in seconds.

draft-hardt-oauth-aauth-protocol-11 11.6.4:
  11.6.4.  Approval Pending

     When a server is obtaining approval from another party without
     requiring the agent to direct a user, for example via push
     notification, email, or administrator review:

     HTTP/1.1 202 Accepted
     AAuth-Requirement: requirement=approval
     Location: /pending/f7a3b9c
     Retry-After: 30

     The response MUST include Location and Retry-After.  The agent polls
     the Location URL with GET requests until a terminal response is
     received.  No user action is required at the agent side.  The same
     terminal response codes apply as for interaction.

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
-/
/-- "Before comparison, both the server and any party validating the code
    MUST strip all hyphens." -/
def normalize (entered : Text) : Text := (entered.filter (· != '-')).map fold

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3:
  11.6.3.  Interaction Required

     When a server requires user action, such as authentication, consent,
     or payment approval, it returns a 202 Accepted response:

     HTTP/1.1 202 Accepted
     AAuth-Requirement:
         requirement=interaction;
         url="https://example.com/interact";
         code="A1B2-C3D4"
     Location: /pending/f7a3b9c
     Retry-After: 0

     The AAuth-Requirement header MUST include the following parameters:

     *  url (String): The interaction URL where the user completes the
        required action.  MUST use the https scheme and MUST NOT contain
        query or fragment components.
     *  code (String): An interaction code that links the agent's pending
        request to the user's session at the interaction URL.  Generated
        and compared per Section 11.6.3.1.

     The response MUST also include:

     *  Location: A URL the agent polls (with GET) for a terminal
        response.
     *  Retry-After: Recommended polling interval in seconds.

draft-hardt-oauth-aauth-protocol-11 11.6.4:
  11.6.4.  Approval Pending

     When a server is obtaining approval from another party without
     requiring the agent to direct a user, for example via push
     notification, email, or administrator review:

     HTTP/1.1 202 Accepted
     AAuth-Requirement: requirement=approval
     Location: /pending/f7a3b9c
     Retry-After: 30

     The response MUST include Location and Retry-After.  The agent polls
     the Location URL with GET requests until a terminal response is
     received.  No user action is required at the agent side.  The same
     terminal response codes apply as for interaction.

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
-/
def sameCode (issued entered : Text) : Bool := normalize issued == normalize entered

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3:
  11.6.3.  Interaction Required

     When a server requires user action, such as authentication, consent,
     or payment approval, it returns a 202 Accepted response:

     HTTP/1.1 202 Accepted
     AAuth-Requirement:
         requirement=interaction;
         url="https://example.com/interact";
         code="A1B2-C3D4"
     Location: /pending/f7a3b9c
     Retry-After: 0

     The AAuth-Requirement header MUST include the following parameters:

     *  url (String): The interaction URL where the user completes the
        required action.  MUST use the https scheme and MUST NOT contain
        query or fragment components.
     *  code (String): An interaction code that links the agent's pending
        request to the user's session at the interaction URL.  Generated
        and compared per Section 11.6.3.1.

     The response MUST also include:

     *  Location: A URL the agent polls (with GET) for a terminal
        response.
     *  Retry-After: Recommended polling interval in seconds.

draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.

draft-hardt-oauth-aauth-protocol-11 11.6.4:
  11.6.4.  Approval Pending

     When a server is obtaining approval from another party without
     requiring the agent to direct a user, for example via push
     notification, email, or administrator review:

     HTTP/1.1 202 Accepted
     AAuth-Requirement: requirement=approval
     Location: /pending/f7a3b9c
     Retry-After: 30

     The response MUST include Location and Retry-After.  The agent polls
     the Location URL with GET requests until a terminal response is
     received.  No user action is required at the agent side.  The same
     terminal response codes apply as for interaction.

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
-/
/-- §11.6.3: the `url` parameter "MUST use the https scheme and MUST NOT
    contain query or fragment components", and `code` is generated per
    §11.6.3.1. -/
def requirementValid (url code : Text) : Bool := endpointUrl url && emittable code

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.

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
-/
/-- Where a code stands: usable with a count of failed attempts, consumed,
    or terminally failed after repeated failures. -/
inductive CodeStatus where
  | live (failures : Nat) | consumed | failed
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3:
  11.6.3.  Interaction Required

     When a server requires user action, such as authentication, consent,
     or payment approval, it returns a 202 Accepted response:

     HTTP/1.1 202 Accepted
     AAuth-Requirement:
         requirement=interaction;
         url="https://example.com/interact";
         code="A1B2-C3D4"
     Location: /pending/f7a3b9c
     Retry-After: 0

     The AAuth-Requirement header MUST include the following parameters:

     *  url (String): The interaction URL where the user completes the
        required action.  MUST use the https scheme and MUST NOT contain
        query or fragment components.
     *  code (String): An interaction code that links the agent's pending
        request to the user's session at the interaction URL.  Generated
        and compared per Section 11.6.3.1.

     The response MUST also include:

     *  Location: A URL the agent polls (with GET) for a terminal
        response.
     *  Retry-After: Recommended polling interval in seconds.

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
-/
/-- A pending interaction and its code. `expires` is the expiry of the
    pending request: "A code MUST expire no later than the pending
    interaction it is bound to". -/
structure PendingCode where
  code : Text
  expires : Nat
  status : CodeStatus := .live 0
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3:
  11.6.3.  Interaction Required

     When a server requires user action, such as authentication, consent,
     or payment approval, it returns a 202 Accepted response:

     HTTP/1.1 202 Accepted
     AAuth-Requirement:
         requirement=interaction;
         url="https://example.com/interact";
         code="A1B2-C3D4"
     Location: /pending/f7a3b9c
     Retry-After: 0

     The AAuth-Requirement header MUST include the following parameters:

     *  url (String): The interaction URL where the user completes the
        required action.  MUST use the https scheme and MUST NOT contain
        query or fragment components.
     *  code (String): An interaction code that links the agent's pending
        request to the user's session at the interaction URL.  Generated
        and compared per Section 11.6.3.1.

     The response MUST also include:

     *  Location: A URL the agent polls (with GET) for a terminal
        response.
     *  Retry-After: Recommended polling interval in seconds.

draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.
-/
/-- The answer to a code presented at the interaction URL. `linked` ties the
    user's session to the pending interaction and nothing more: "The code is
    a correlation identifier ... It is NOT an authorization credential",
    "the code alone MUST NOT authorize the decision". -/
inductive Presentation where
  | linked | invalidCode | expired
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.1:
  11.6.3.1.  Interaction Code Format

     The code is a Structured Field String ([RFC9651], Section 3.3.3).
     The user reads it out of band and compares it against the code shown
     on the interaction page, so it MUST be both unguessable and
     unambiguous to a human.

     *Alphabet.* The code MUST be generated from Crockford base32
     ([I-D.crockford-davis-base32-for-humans]), the symbol set
     0123456789ABCDEFGHJKMNPQRSTVWXYZ.  Every symbol is URL-safe, so the
     code requires no escaping when appended as {url}?code={code}. Servers
     MUST NOT emit codes containing characters outside this set, other
     than the optional grouping hyphen.

     *Entropy and length.* A code MUST carry at least 40 bits of entropy,
     at least 8 Crockford base32 symbols, drawn from a cryptographically
     secure random source.  Servers MAY use longer codes for higher-value
     interactions.

     *Hyphens.* A server MAY insert hyphen (-) characters into the
     displayed code for visual grouping (for example, A1B2-C3D4).  The
     hyphen carries no entropy and is not part of the code's value.
     Before comparison, both the server and any party validating the code
     MUST strip all hyphens.

     *Case.* Comparison MUST be case-insensitive.  A server MUST accept
     the code regardless of the case the user enters, and on input MUST
     fold the Crockford decode aliases (I/L → 1, O → 0) before comparison.

     *Correlation only.* The code is a correlation identifier that ties
     the user's browser session to the pending interaction.  It is NOT an
     authorization credential.  The person's approve/deny decision MUST be
     recorded via an authenticated channel at the PS; how the PS
     authenticates the person is out of scope.  Because the agent relays
     the code to the user, the code is visible to the agent, and the code
     alone MUST NOT authorize the decision.

     *Single use.* A code MUST be single-use.  Once the user arrives at
     the interaction URL with a valid code and the code is consumed, the
     server MUST reject any later presentation of the same code with
     invalid_code Section 11.9.4.  A code consumed by out-of-band
     completion Section 7.3 is rejected the same way.

     *Rate-limiting.* The server MUST rate-limit code-validation attempts
     at the interaction URL.  After a small number of failed attempts the
     server MUST treat the pending interaction as terminally failed and
     return invalid_code Section 11.9.4 on subsequent attempts.

     *Lifetime.* A code MUST expire no later than the pending interaction
     it is bound to Section 11.8.  Once the pending request has expired,
     presenting the code MUST fail with expired Section 11.9.4; the agent
     MAY initiate a fresh request to obtain a new code.

draft-hardt-oauth-aauth-protocol-11 11.6.3:
  11.6.3.  Interaction Required

     When a server requires user action, such as authentication, consent,
     or payment approval, it returns a 202 Accepted response:

     HTTP/1.1 202 Accepted
     AAuth-Requirement:
         requirement=interaction;
         url="https://example.com/interact";
         code="A1B2-C3D4"
     Location: /pending/f7a3b9c
     Retry-After: 0

     The AAuth-Requirement header MUST include the following parameters:

     *  url (String): The interaction URL where the user completes the
        required action.  MUST use the https scheme and MUST NOT contain
        query or fragment components.
     *  code (String): An interaction code that links the agent's pending
        request to the user's session at the interaction URL.  Generated
        and compared per Section 11.6.3.1.

     The response MUST also include:

     *  Location: A URL the agent polls (with GET) for a terminal
        response.
     *  Retry-After: Recommended polling interval in seconds.

draft-hardt-oauth-aauth-protocol-11 11.6.4:
  11.6.4.  Approval Pending

     When a server is obtaining approval from another party without
     requiring the agent to direct a user, for example via push
     notification, email, or administrator review:

     HTTP/1.1 202 Accepted
     AAuth-Requirement: requirement=approval
     Location: /pending/f7a3b9c
     Retry-After: 30

     The response MUST include Location and Retry-After.  The agent polls
     the Location URL with GET requests until a terminal response is
     received.  No user action is required at the agent side.  The same
     terminal response codes apply as for interaction.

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
-/
/-- §11.6.3.1 Single use, Rate-limiting and Lifetime. `attempts` is the
    "small number of failed attempts" after which "the server MUST treat the
    pending interaction as terminally failed and return invalid_code". -/
def present (attempts now : Nat) (pending : PendingCode) (entered : Text) :
    PendingCode × Presentation :=
  if pending.expires ≤ now then (pending, .expired)
  else match pending.status with
    | .consumed | .failed => (pending, .invalidCode)
    | .live failures =>
      if sameCode pending.code entered then ({ pending with status := .consumed }, .linked)
      else if attempts ≤ failures + 1 then ({ pending with status := .failed }, .invalidCode)
      else ({ pending with status := .live (failures + 1) }, .invalidCode)

/-- "A code MUST be single-use ... the server MUST reject any later
    presentation of the same code with invalid_code". -/
theorem consumed_never_links (attempts now : Nat) (pending : PendingCode) (entered : Text)
    (consumed : pending.status = .consumed) :
    (present attempts now pending entered).2 ≠ .linked := by
  unfold present
  split
  · simp
  · simp [consumed]

theorem linked_consumes (attempts now : Nat) (pending : PendingCode) (entered : Text)
    (linked : (present attempts now pending entered).2 = .linked) :
    (present attempts now pending entered).1.status = .consumed := by
  unfold present at linked ⊢
  by_cases late : pending.expires ≤ now
  · simp [late] at linked
  · cases status : pending.status with
    | consumed => simp [late, status] at linked
    | failed => simp [late, status] at linked
    | live failures =>
      by_cases same : sameCode pending.code entered = true
      · simp [late, same]
      · by_cases spent : attempts ≤ failures + 1 <;> simp [late, status, same, spent] at linked

theorem single_use (attempts now later : Nat) (pending : PendingCode) (entered again : Text)
    (linked : (present attempts now pending entered).2 = .linked) :
    (present attempts later (present attempts now pending entered).1 again).2 ≠ .linked :=
  consumed_never_links attempts later _ again (linked_consumes attempts now pending entered linked)

/-- "Once the pending request has expired, presenting the code MUST fail with
    expired". -/
theorem expired_code (attempts now : Nat) (pending : PendingCode) (entered : Text)
    (late : pending.expires ≤ now) :
    present attempts now pending entered = (pending, .expired) := by
  simp [present, late]

example : emittable "A1B2-C3D4".toList = true := by decide
example : emittable "A1B2-C3D".toList = false := by decide
example : emittable "A1B2-C3DI".toList = false := by decide
example : sameCode "A1B2-C3D4".toList "a1b2c3d4".toList = true := by decide
example : sameCode "A1B2-C3D0".toList "AIB2-C3DO".toList = true := by decide
example : sameCode "A1B2-C3D4".toList "A1B2-C3D5".toList = false := by decide

end AAuth.Interaction
