module

public import AAuth.Interaction

@[expose] public section

/-! draft-hardt-oauth-aauth-protocol-11 §§7.2.3, 7.3, 7.3.1, 7.6 to 7.6.3,
11.6.3.2 and 11.6.4: the interaction callback, the relay through the person
server, and approval pending. -/

namespace AAuth.InteractionFlow

open Identifiers

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.3.1:
  7.3.1.  Interaction Callback Errors

     When an interaction cannot be completed, the server MUST redirect to
     the callback URL with an error query parameter:

     {callback_url}?error={error_code}

     +=========================+========================================+
     | Error                   | Meaning                                |
     +=========================+========================================+
     | access_denied           | The user explicitly declined the       |
     |                         | interaction.                           |
     +-------------------------+----------------------------------------+
     | user_abandoned          | The user opened the interaction but    |
     |                         | did not complete it.                   |
     +-------------------------+----------------------------------------+
     | server_error            | The party handling the interaction     |
     |                         | encountered an internal failure.       |
     +-------------------------+----------------------------------------+
     | temporarily_unavailable | The interaction service is temporarily |
     |                         | unavailable; the caller MAY retry.     |
     +-------------------------+----------------------------------------+
     | interaction_expired     | The interaction session expired before |
     |                         | the user completed the flow.           |
     +-------------------------+----------------------------------------+

                                   Table 6

     Recipients of a callback with an error parameter MUST NOT treat the
     pending request as completable and MUST surface the error to the
     caller.  In the resource-initiated interaction flow Section 7.2.3,
     the PS maps the callback error to a polling error Section 11.9.4:
     access_denied to denied, user_abandoned to abandoned,
     interaction_expired to expired, and server_error and
     temporarily_unavailable to server_error.
-/
/-- The callback error codes of §7.3.1, Table 6. -/
inductive CallbackError where
  | accessDenied
  | userAbandoned
  | serverError
  | temporarilyUnavailable
  | interactionExpired
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.3.1:
  7.3.1.  Interaction Callback Errors

     When an interaction cannot be completed, the server MUST redirect to
     the callback URL with an error query parameter:

     {callback_url}?error={error_code}

     +=========================+========================================+
     | Error                   | Meaning                                |
     +=========================+========================================+
     | access_denied           | The user explicitly declined the       |
     |                         | interaction.                           |
     +-------------------------+----------------------------------------+
     | user_abandoned          | The user opened the interaction but    |
     |                         | did not complete it.                   |
     +-------------------------+----------------------------------------+
     | server_error            | The party handling the interaction     |
     |                         | encountered an internal failure.       |
     +-------------------------+----------------------------------------+
     | temporarily_unavailable | The interaction service is temporarily |
     |                         | unavailable; the caller MAY retry.     |
     +-------------------------+----------------------------------------+
     | interaction_expired     | The interaction session expired before |
     |                         | the user completed the flow.           |
     +-------------------------+----------------------------------------+

                                   Table 6

     Recipients of a callback with an error parameter MUST NOT treat the
     pending request as completable and MUST surface the error to the
     caller.  In the resource-initiated interaction flow Section 7.2.3,
     the PS maps the callback error to a polling error Section 11.9.4:
     access_denied to denied, user_abandoned to abandoned,
     interaction_expired to expired, and server_error and
     temporarily_unavailable to server_error.
-/
def CallbackError.code : CallbackError → List Char
  | .accessDenied => "access_denied".toList
  | .userAbandoned => "user_abandoned".toList
  | .serverError => "server_error".toList
  | .temporarilyUnavailable => "temporarily_unavailable".toList
  | .interactionExpired => "interaction_expired".toList

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.9.4:
  11.9.4.  Polling Error Codes

        +==============+========+=====================================+
        | Error        | Status | Meaning                             |
        +==============+========+=====================================+
        | denied       | 403    | User or approver explicitly denied  |
        |              |        | the request                         |
        +--------------+--------+-------------------------------------+
        | abandoned    | 403    | Interaction code was used but user  |
        |              |        | did not complete                    |
        +--------------+--------+-------------------------------------+
        | expired      | 408    | Timed out                           |
        +--------------+--------+-------------------------------------+
        | revoked      | 403    | A token the pending request depends |
        |              |        | on was revoked Section 11.12: the   |
        |              |        | resource token it was started for,  |
        |              |        | the upstream token of a chained     |
        |              |        | request Section 10.1.1, or the      |
        |              |        | agent token of the agent that       |
        |              |        | started it. detail SHOULD say which |
        +--------------+--------+-------------------------------------+
        | invalid_code | 410    | Interaction code not recognized or  |
        |              |        | already consumed                    |
        +--------------+--------+-------------------------------------+
        | slow_down    | 429    | Polling too frequently; increase    |
        |              |        | interval by 5 seconds               |
        +--------------+--------+-------------------------------------+
        | server_error | 500    | Internal error                      |
        +--------------+--------+-------------------------------------+

                                    Table 17

     Example:

     HTTP/1.1 403 Forbidden
     Content-Type: application/problem+json

     {
       "error": "denied",
       "detail": "The user declined the request."
     }
-/
/-- The polling error codes of §11.9.4, Table 17, with their status codes. -/
inductive PollingError where
  | denied | abandoned | expired | revoked | invalidCode | slowDown | serverError
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.9.4:
  11.9.4.  Polling Error Codes

        +==============+========+=====================================+
        | Error        | Status | Meaning                             |
        +==============+========+=====================================+
        | denied       | 403    | User or approver explicitly denied  |
        |              |        | the request                         |
        +--------------+--------+-------------------------------------+
        | abandoned    | 403    | Interaction code was used but user  |
        |              |        | did not complete                    |
        +--------------+--------+-------------------------------------+
        | expired      | 408    | Timed out                           |
        +--------------+--------+-------------------------------------+
        | revoked      | 403    | A token the pending request depends |
        |              |        | on was revoked Section 11.12: the   |
        |              |        | resource token it was started for,  |
        |              |        | the upstream token of a chained     |
        |              |        | request Section 10.1.1, or the      |
        |              |        | agent token of the agent that       |
        |              |        | started it. detail SHOULD say which |
        +--------------+--------+-------------------------------------+
        | invalid_code | 410    | Interaction code not recognized or  |
        |              |        | already consumed                    |
        +--------------+--------+-------------------------------------+
        | slow_down    | 429    | Polling too frequently; increase    |
        |              |        | interval by 5 seconds               |
        +--------------+--------+-------------------------------------+
        | server_error | 500    | Internal error                      |
        +--------------+--------+-------------------------------------+

                                    Table 17

     Example:

     HTTP/1.1 403 Forbidden
     Content-Type: application/problem+json

     {
       "error": "denied",
       "detail": "The user declined the request."
     }
-/
def PollingError.status : PollingError → Nat
  | .denied => 403 | .abandoned => 403 | .expired => 408 | .revoked => 403
  | .invalidCode => 410 | .slowDown => 429 | .serverError => 500

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.3.1:
  7.3.1.  Interaction Callback Errors

     When an interaction cannot be completed, the server MUST redirect to
     the callback URL with an error query parameter:

     {callback_url}?error={error_code}

     +=========================+========================================+
     | Error                   | Meaning                                |
     +=========================+========================================+
     | access_denied           | The user explicitly declined the       |
     |                         | interaction.                           |
     +-------------------------+----------------------------------------+
     | user_abandoned          | The user opened the interaction but    |
     |                         | did not complete it.                   |
     +-------------------------+----------------------------------------+
     | server_error            | The party handling the interaction     |
     |                         | encountered an internal failure.       |
     +-------------------------+----------------------------------------+
     | temporarily_unavailable | The interaction service is temporarily |
     |                         | unavailable; the caller MAY retry.     |
     +-------------------------+----------------------------------------+
     | interaction_expired     | The interaction session expired before |
     |                         | the user completed the flow.           |
     +-------------------------+----------------------------------------+

                                   Table 6

     Recipients of a callback with an error parameter MUST NOT treat the
     pending request as completable and MUST surface the error to the
     caller.  In the resource-initiated interaction flow Section 7.2.3,
     the PS maps the callback error to a polling error Section 11.9.4:
     access_denied to denied, user_abandoned to abandoned,
     interaction_expired to expired, and server_error and
     temporarily_unavailable to server_error.
-/
/-- §7.3.1: "the PS maps the callback error to a polling error Section 11.9.4:
access_denied to denied, user_abandoned to abandoned, interaction_expired to
expired, and server_error and temporarily_unavailable to server_error." -/
def CallbackError.polling : CallbackError → PollingError
  | .accessDenied => .denied
  | .userAbandoned => .abandoned
  | .interactionExpired => .expired
  | .serverError | .temporarilyUnavailable => .serverError

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.6.3.2:
  11.6.3.2.  Relaying Through the Person Server

     When the agent has a PS, it SHOULD relay the interaction to the PS's
     interaction_endpoint Section 7.6 before directing the user itself.
     To relay, the agent POSTs { "type": "interaction", "url": "...",
     "code": "..." } to the interaction endpoint.  The PS responds:

     *  *PS can relay*: it returns a 202 deferred response, and the agent
        polls for completion as described in Section 7.6.

     *  *PS cannot relay*: it returns interaction_unavailable
        Section 7.6.3.  This is non-terminal; the agent falls back to
        directing the user itself.

     The agent directs the user itself when it has no PS, or when the PS
     returns interaction_unavailable.  It constructs a user-facing URL by
     appending the code as a query parameter, {url}?code={code}, and
     directs the user to it by one of:

     *  *Browser redirect*: The agent opens the URL in the user's browser.
     *  *Display code*: The agent displays the url and code for the user
        to enter manually.  The agent MAY also render the constructed URL
        as a QR code.

     After directing the user, the agent polls the Location URL with GET
     requests, respecting the Retry-After interval.  A 202 response means
     the request is still pending.  A non-202 response is terminal: 200
     indicates success, 403 denial, and 408 timeout.

     Agent                        User                         Server
       |                            |                             |
       |  202 Accepted                                            |
       |  AAuth-Requirement:                                      |
       |    requirement=interaction;                              |
       |    url="..."; code="..."                                 |
       |  Location: /pending/...                                  |
       |<---------------------------------------------------------|
       |                            |                             |
       |  open {url}?code={code}    |                             |
       |  (or display code / QR)    |                             |
       |--------------------------->|                             |
       |                            |                             |
       |                            |  {url}?code={code}          |
       |                            |---------------------------->|
       |                            |                             |
       |                            |  user completes action      |
       |                            |<----------------------------|
       |                            |                             |
       |  GET /pending/...                                        |
       |--------------------------------------------------------->|
       |                            |                             |
       |  200 OK                                                  |
       |<---------------------------------------------------------|

draft-hardt-oauth-aauth-protocol-11 7.2.3:
  7.2.3.  Resource-Initiated Interaction

     When the resource token carries an interaction claim Section 6.7.1,
     the resource needs its own user-facing flow, typically an OAuth
     authorization at a third-party service, before the PS can issue an
     auth token.  The PS resolves the resource's interaction before
     presenting its own consent: if the user declines at the resource, PS
     consent is moot.

     1.  The PS returns 202 to the agent with its own interaction URL, as
         for any consent interaction.
     2.  The user arrives at the PS's interaction page.  The PS shows an
         interstitial explaining that the resource requires additional
         permissions.
     3.  The PS redirects the user to the resource's interaction endpoint
         using the standard callback pattern, where ps_callback_url is a
         PS-generated, per-flow URL:
         {interaction.url}?code={interaction.code}&callback={ps_callback_url}
     4.  The resource completes its own flow.  The resource MUST redirect
         the user to the callback URL when its flow completes,
         successfully or with an error per Section 7.3.1.
     5.  If the callback carries an error parameter, the PS abandons the
         authorization and returns the mapped polling error to the agent.
         Otherwise it continues with its own consent step.
     6.  On user approval, the PS issues the auth token and resolves the
         agent's pending request.

     A resource's interaction endpoint MUST support the
     ?code=...&callback=... pattern whether the redirect comes from an
     agent or from a PS; it need not distinguish the two.  The
     interaction.url MUST be an HTTPS URL; the PS MUST validate this
     before redirecting and MUST apply its egress admission policy to it.

draft-hardt-oauth-aauth-protocol-11 7.3:
  7.3.  User Interaction

     Issuing a token may require the person.  When a server responds with
     202 and requirement=interaction, the agent directs the user to the
     interaction url with the code, optionally relaying through its PS
     first, using the mechanics defined in Section 11.6.3 and
     Section 11.6.3.2.  Two details apply when the agent directs the user
     itself.

     When the agent has a browser, it MAY append a callback parameter,
     constructed from its callback_endpoint metadata:

     {url}?code={code}&callback={callback_url}

     When present, the server redirects the user's browser to the callback
     URL after the user completes the action.  Without it, the server
     displays a completion page and the agent relies on polling.

     The code is single-use: once the user arrives with a valid code, it
     is consumed.  The server hosting the interaction URL MAY instead
     complete the interaction over a channel it already controls, such as
     a notification the person taps, without the person visiting url or
     presenting code; the code is consumed at that completion, and the
     pending URL returns the terminal response Section 11.8.  Only the
     host of url can complete an interaction this way.
-/
/-- The user-facing URL: `{url}?code={code}` (§11.6.3.2), with
`&callback={callback_url}` when a callback is given (§§7.2.3, 7.3).
`component` is the percent-encoding of a query component, which the draft
leaves to URL syntax. -/
def userUrl (component : Text → Text) (url code : Text) (callback : Option Text) : Text :=
  url ++ "?code=".toList ++ component code ++
    (match callback with | none => [] | some c => "&callback=".toList ++ component c)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.3.1:
  7.3.1.  Interaction Callback Errors

     When an interaction cannot be completed, the server MUST redirect to
     the callback URL with an error query parameter:

     {callback_url}?error={error_code}

     +=========================+========================================+
     | Error                   | Meaning                                |
     +=========================+========================================+
     | access_denied           | The user explicitly declined the       |
     |                         | interaction.                           |
     +-------------------------+----------------------------------------+
     | user_abandoned          | The user opened the interaction but    |
     |                         | did not complete it.                   |
     +-------------------------+----------------------------------------+
     | server_error            | The party handling the interaction     |
     |                         | encountered an internal failure.       |
     +-------------------------+----------------------------------------+
     | temporarily_unavailable | The interaction service is temporarily |
     |                         | unavailable; the caller MAY retry.     |
     +-------------------------+----------------------------------------+
     | interaction_expired     | The interaction session expired before |
     |                         | the user completed the flow.           |
     +-------------------------+----------------------------------------+

                                   Table 6

     Recipients of a callback with an error parameter MUST NOT treat the
     pending request as completable and MUST surface the error to the
     caller.  In the resource-initiated interaction flow Section 7.2.3,
     the PS maps the callback error to a polling error Section 11.9.4:
     access_denied to denied, user_abandoned to abandoned,
     interaction_expired to expired, and server_error and
     temporarily_unavailable to server_error.
-/
/-- §7.3.1: `{callback_url}?error={error_code}`. -/
def errorCallback (callback : Text) (error : CallbackError) : Text :=
  callback ++ "?error=".toList ++ error.code

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.3.1:
  7.3.1.  Interaction Callback Errors

     When an interaction cannot be completed, the server MUST redirect to
     the callback URL with an error query parameter:

     {callback_url}?error={error_code}

     +=========================+========================================+
     | Error                   | Meaning                                |
     +=========================+========================================+
     | access_denied           | The user explicitly declined the       |
     |                         | interaction.                           |
     +-------------------------+----------------------------------------+
     | user_abandoned          | The user opened the interaction but    |
     |                         | did not complete it.                   |
     +-------------------------+----------------------------------------+
     | server_error            | The party handling the interaction     |
     |                         | encountered an internal failure.       |
     +-------------------------+----------------------------------------+
     | temporarily_unavailable | The interaction service is temporarily |
     |                         | unavailable; the caller MAY retry.     |
     +-------------------------+----------------------------------------+
     | interaction_expired     | The interaction session expired before |
     |                         | the user completed the flow.           |
     +-------------------------+----------------------------------------+

                                   Table 6

     Recipients of a callback with an error parameter MUST NOT treat the
     pending request as completable and MUST surface the error to the
     caller.  In the resource-initiated interaction flow Section 7.2.3,
     the PS maps the callback error to a polling error Section 11.9.4:
     access_denied to denied, user_abandoned to abandoned,
     interaction_expired to expired, and server_error and
     temporarily_unavailable to server_error.
-/
/-- How an interaction ended at the server that hosts it. -/
inductive Completion where
  | completed
  | failed (error : CallbackError)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.2.3:
  7.2.3.  Resource-Initiated Interaction

     When the resource token carries an interaction claim Section 6.7.1,
     the resource needs its own user-facing flow, typically an OAuth
     authorization at a third-party service, before the PS can issue an
     auth token.  The PS resolves the resource's interaction before
     presenting its own consent: if the user declines at the resource, PS
     consent is moot.

     1.  The PS returns 202 to the agent with its own interaction URL, as
         for any consent interaction.
     2.  The user arrives at the PS's interaction page.  The PS shows an
         interstitial explaining that the resource requires additional
         permissions.
     3.  The PS redirects the user to the resource's interaction endpoint
         using the standard callback pattern, where ps_callback_url is a
         PS-generated, per-flow URL:
         {interaction.url}?code={interaction.code}&callback={ps_callback_url}
     4.  The resource completes its own flow.  The resource MUST redirect
         the user to the callback URL when its flow completes,
         successfully or with an error per Section 7.3.1.
     5.  If the callback carries an error parameter, the PS abandons the
         authorization and returns the mapped polling error to the agent.
         Otherwise it continues with its own consent step.
     6.  On user approval, the PS issues the auth token and resolves the
         agent's pending request.

     A resource's interaction endpoint MUST support the
     ?code=...&callback=... pattern whether the redirect comes from an
     agent or from a PS; it need not distinguish the two.  The
     interaction.url MUST be an HTTPS URL; the PS MUST validate this
     before redirecting and MUST apply its egress admission policy to it.
-/
/-- Where the server sends the user's browser at the end (§§7.2.3 step 4,
7.3, 7.3.1). With a callback: the callback URL on success, the callback URL
with `error` on failure ("The resource MUST redirect the user to the callback
URL when its flow completes, successfully or with an error"; "the server MUST
redirect to the callback URL with an error query parameter"). Without one:
a completion page, and the agent polls. -/
inductive EndOfInteraction where
  | redirect (target : Text)
  | completionPage
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.2.3:
  7.2.3.  Resource-Initiated Interaction

     When the resource token carries an interaction claim Section 6.7.1,
     the resource needs its own user-facing flow, typically an OAuth
     authorization at a third-party service, before the PS can issue an
     auth token.  The PS resolves the resource's interaction before
     presenting its own consent: if the user declines at the resource, PS
     consent is moot.

     1.  The PS returns 202 to the agent with its own interaction URL, as
         for any consent interaction.
     2.  The user arrives at the PS's interaction page.  The PS shows an
         interstitial explaining that the resource requires additional
         permissions.
     3.  The PS redirects the user to the resource's interaction endpoint
         using the standard callback pattern, where ps_callback_url is a
         PS-generated, per-flow URL:
         {interaction.url}?code={interaction.code}&callback={ps_callback_url}
     4.  The resource completes its own flow.  The resource MUST redirect
         the user to the callback URL when its flow completes,
         successfully or with an error per Section 7.3.1.
     5.  If the callback carries an error parameter, the PS abandons the
         authorization and returns the mapped polling error to the agent.
         Otherwise it continues with its own consent step.
     6.  On user approval, the PS issues the auth token and resolves the
         agent's pending request.

     A resource's interaction endpoint MUST support the
     ?code=...&callback=... pattern whether the redirect comes from an
     agent or from a PS; it need not distinguish the two.  The
     interaction.url MUST be an HTTPS URL; the PS MUST validate this
     before redirecting and MUST apply its egress admission policy to it.

draft-hardt-oauth-aauth-protocol-11 7.3:
  7.3.  User Interaction

     Issuing a token may require the person.  When a server responds with
     202 and requirement=interaction, the agent directs the user to the
     interaction url with the code, optionally relaying through its PS
     first, using the mechanics defined in Section 11.6.3 and
     Section 11.6.3.2.  Two details apply when the agent directs the user
     itself.

     When the agent has a browser, it MAY append a callback parameter,
     constructed from its callback_endpoint metadata:

     {url}?code={code}&callback={callback_url}

     When present, the server redirects the user's browser to the callback
     URL after the user completes the action.  Without it, the server
     displays a completion page and the agent relies on polling.

     The code is single-use: once the user arrives with a valid code, it
     is consumed.  The server hosting the interaction URL MAY instead
     complete the interaction over a channel it already controls, such as
     a notification the person taps, without the person visiting url or
     presenting code; the code is consumed at that completion, and the
     pending URL returns the terminal response Section 11.8.  Only the
     host of url can complete an interaction this way.

draft-hardt-oauth-aauth-protocol-11 7.3.1:
  7.3.1.  Interaction Callback Errors

     When an interaction cannot be completed, the server MUST redirect to
     the callback URL with an error query parameter:

     {callback_url}?error={error_code}

     +=========================+========================================+
     | Error                   | Meaning                                |
     +=========================+========================================+
     | access_denied           | The user explicitly declined the       |
     |                         | interaction.                           |
     +-------------------------+----------------------------------------+
     | user_abandoned          | The user opened the interaction but    |
     |                         | did not complete it.                   |
     +-------------------------+----------------------------------------+
     | server_error            | The party handling the interaction     |
     |                         | encountered an internal failure.       |
     +-------------------------+----------------------------------------+
     | temporarily_unavailable | The interaction service is temporarily |
     |                         | unavailable; the caller MAY retry.     |
     +-------------------------+----------------------------------------+
     | interaction_expired     | The interaction session expired before |
     |                         | the user completed the flow.           |
     +-------------------------+----------------------------------------+

                                   Table 6

     Recipients of a callback with an error parameter MUST NOT treat the
     pending request as completable and MUST surface the error to the
     caller.  In the resource-initiated interaction flow Section 7.2.3,
     the PS maps the callback error to a polling error Section 11.9.4:
     access_denied to denied, user_abandoned to abandoned,
     interaction_expired to expired, and server_error and
     temporarily_unavailable to server_error.
-/
def EndOk (callback : Option Text) (completion : Completion) (e : EndOfInteraction) : Prop :=
  match callback, completion with
  | some c, .completed => e = .redirect c
  | some c, .failed err => e = .redirect (errorCallback c err)
  | none, _ => e = .completionPage

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.3:
  7.3.  User Interaction

     Issuing a token may require the person.  When a server responds with
     202 and requirement=interaction, the agent directs the user to the
     interaction url with the code, optionally relaying through its PS
     first, using the mechanics defined in Section 11.6.3 and
     Section 11.6.3.2.  Two details apply when the agent directs the user
     itself.

     When the agent has a browser, it MAY append a callback parameter,
     constructed from its callback_endpoint metadata:

     {url}?code={code}&callback={callback_url}

     When present, the server redirects the user's browser to the callback
     URL after the user completes the action.  Without it, the server
     displays a completion page and the agent relies on polling.

     The code is single-use: once the user arrives with a valid code, it
     is consumed.  The server hosting the interaction URL MAY instead
     complete the interaction over a channel it already controls, such as
     a notification the person taps, without the person visiting url or
     presenting code; the code is consumed at that completion, and the
     pending URL returns the terminal response Section 11.8.  Only the
     host of url can complete an interaction this way.
-/
/-- §7.3: "The code is single-use: once the user arrives with a valid code,
it is consumed." Completing over another channel also consumes it, and only
the host of `url` can complete that way. -/
structure CodeUse where
  consumedAtArrival : Bool
  consumedAtOtherChannel : Bool
  completedByHost : Bool

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.3:
  7.3.  User Interaction

     Issuing a token may require the person.  When a server responds with
     202 and requirement=interaction, the agent directs the user to the
     interaction url with the code, optionally relaying through its PS
     first, using the mechanics defined in Section 11.6.3 and
     Section 11.6.3.2.  Two details apply when the agent directs the user
     itself.

     When the agent has a browser, it MAY append a callback parameter,
     constructed from its callback_endpoint metadata:

     {url}?code={code}&callback={callback_url}

     When present, the server redirects the user's browser to the callback
     URL after the user completes the action.  Without it, the server
     displays a completion page and the agent relies on polling.

     The code is single-use: once the user arrives with a valid code, it
     is consumed.  The server hosting the interaction URL MAY instead
     complete the interaction over a channel it already controls, such as
     a notification the person taps, without the person visiting url or
     presenting code; the code is consumed at that completion, and the
     pending URL returns the terminal response Section 11.8.  Only the
     host of url can complete an interaction this way.
-/
def CodeUseOk (u : CodeUse) : Prop :=
  (u.consumedAtArrival = true ∨ u.consumedAtOtherChannel = true) ∧
    (u.consumedAtOtherChannel = true → u.completedByHost = true)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.3.1:
  7.3.1.  Interaction Callback Errors

     When an interaction cannot be completed, the server MUST redirect to
     the callback URL with an error query parameter:

     {callback_url}?error={error_code}

     +=========================+========================================+
     | Error                   | Meaning                                |
     +=========================+========================================+
     | access_denied           | The user explicitly declined the       |
     |                         | interaction.                           |
     +-------------------------+----------------------------------------+
     | user_abandoned          | The user opened the interaction but    |
     |                         | did not complete it.                   |
     +-------------------------+----------------------------------------+
     | server_error            | The party handling the interaction     |
     |                         | encountered an internal failure.       |
     +-------------------------+----------------------------------------+
     | temporarily_unavailable | The interaction service is temporarily |
     |                         | unavailable; the caller MAY retry.     |
     +-------------------------+----------------------------------------+
     | interaction_expired     | The interaction session expired before |
     |                         | the user completed the flow.           |
     +-------------------------+----------------------------------------+

                                   Table 6

     Recipients of a callback with an error parameter MUST NOT treat the
     pending request as completable and MUST surface the error to the
     caller.  In the resource-initiated interaction flow Section 7.2.3,
     the PS maps the callback error to a polling error Section 11.9.4:
     access_denied to denied, user_abandoned to abandoned,
     interaction_expired to expired, and server_error and
     temporarily_unavailable to server_error.

draft-hardt-oauth-aauth-protocol-11 7.2.3:
  7.2.3.  Resource-Initiated Interaction

     When the resource token carries an interaction claim Section 6.7.1,
     the resource needs its own user-facing flow, typically an OAuth
     authorization at a third-party service, before the PS can issue an
     auth token.  The PS resolves the resource's interaction before
     presenting its own consent: if the user declines at the resource, PS
     consent is moot.

     1.  The PS returns 202 to the agent with its own interaction URL, as
         for any consent interaction.
     2.  The user arrives at the PS's interaction page.  The PS shows an
         interstitial explaining that the resource requires additional
         permissions.
     3.  The PS redirects the user to the resource's interaction endpoint
         using the standard callback pattern, where ps_callback_url is a
         PS-generated, per-flow URL:
         {interaction.url}?code={interaction.code}&callback={ps_callback_url}
     4.  The resource completes its own flow.  The resource MUST redirect
         the user to the callback URL when its flow completes,
         successfully or with an error per Section 7.3.1.
     5.  If the callback carries an error parameter, the PS abandons the
         authorization and returns the mapped polling error to the agent.
         Otherwise it continues with its own consent step.
     6.  On user approval, the PS issues the auth token and resolves the
         agent's pending request.

     A resource's interaction endpoint MUST support the
     ?code=...&callback=... pattern whether the redirect comes from an
     agent or from a PS; it need not distinguish the two.  The
     interaction.url MUST be an HTTPS URL; the PS MUST validate this
     before redirecting and MUST apply its egress admission policy to it.
-/
/-- What a recipient of a callback does (§7.3.1): with an error, it "MUST NOT
treat the pending request as completable and MUST surface the error to the
caller"; in the resource-initiated flow the PS abandons and returns the
mapped polling error (§7.2.3 step 5), otherwise it continues with its own
consent step. -/
inductive CallbackOutcome where
  | continueConsent
  | surface (error : PollingError)
  deriving DecidableEq, Repr


end AAuth.InteractionFlow
