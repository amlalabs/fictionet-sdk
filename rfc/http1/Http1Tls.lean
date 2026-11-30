import Tls.Facts.ProtoSpec

/-! # HTTP over TLS (RFC 9112 9.7, 9.8)

| RFC section | Mandatory requirement | Definition |
| --- | --- | --- |
| 9112 9.7 | HTTP over TLS is TLS application data. | `TlsTraceOk` |
| 9112 9.8 | Clients send a closure alert before closing; servers attempt a closure-alert exchange. | `TlsTraceOk` |

The TLS steps are `rfc/tls`'s (`Tls.RuntimeStep`); when the handshake has
finished is `rfc/tls`'s `Tls.MainComplete`, and a closure alert is
`Tls.Alert.IsClosure`.
-/

namespace Http1Spec

/-! ## HTTP over TLS actions (RFC 9112 9.7, 9.8)

TLS record cryptography belongs to TLS. These events state the HTTP layer's
obligations toward that layer, including closure independently of HTTP framing.
-/

/- RFC 9112 §9.7, verbatim:

   Conceptually, HTTP/TLS is simply sending HTTP messages over a
   connection secured via TLS [TLS13].

   The HTTP client also acts as the TLS client.  It initiates a
   connection to the server on the appropriate port and sends the TLS
   ClientHello to begin the TLS handshake.  When the TLS handshake has
   finished, the client may then initiate the first HTTP request.  All
   HTTP data MUST be sent as TLS "application data" but is otherwise
   treated like a normal connection for HTTP (including potential reuse
   as a persistent connection).
-/

/- RFC 9112 §9.8, verbatim:

   TLS uses an exchange of closure alerts prior to (non-error)
   connection closure to provide secure connection closure; see
   Section 6.1 of [TLS13].  When a valid closure alert is received, an
   implementation can be assured that no further data will be received
   on that connection.

   When an implementation knows that it has sent or received all the
   message data that it cares about, typically by detecting HTTP message
   boundaries, it might generate an "incomplete close" by sending a
   closure alert and then closing the connection without waiting to
   receive the corresponding closure alert from its peer.

   An incomplete close does not call into question the security of the
   data already received, but it could indicate that subsequent data
   might have been truncated.  As TLS is not directly aware of HTTP
   message framing, it is necessary to examine the HTTP data itself to
   determine whether messages are complete.  Handling of incomplete
   messages is defined in Section 8.

   When encountering an incomplete close, a client SHOULD treat as
   completed all requests for which it has received either

   1.  as much data as specified in the Content-Length header field or

   2.  the terminal zero-length chunk (when Transfer-Encoding of chunked
       is used).

   A response that has neither chunked transfer coding nor Content-
   Length is complete only if a valid closure alert has been received.
   Treating an incomplete message as complete could expose
   implementations to attack.

   A client detecting an incomplete close SHOULD recover gracefully.

   Clients MUST send a closure alert before closing the connection.
   Clients that do not expect to receive any more data MAY choose not to
   wait for the server's closure alert and simply close the connection,
   thus generating an incomplete close on the server side.

   Servers SHOULD be prepared to receive an incomplete close from the
   client, since the client can often locate the end of server data.

   Servers MUST attempt to initiate an exchange of closure alerts with
   the client before closing the connection.  Servers MAY close the
   connection after sending the closure alert, thus generating an
   incomplete close on the client side.
-/

/-- HTTP's actions on a TLS connection (RFC 9112 9.7, 9.8): a step of the TLS
connection as `rfc/tls` states it (`Tls.RuntimeStep`: handshake messages,
application data sent and received, alerts sent and received, the close of the
write side), an attempt to initiate the exchange of closure alerts that the
transport did not carry through, the close of the connection, or an unexpected
transport failure, which is distinct from a local decision to close. -/
inductive TlsEvent where
  | tls (step : Tls.RuntimeStep)
  | attemptClosureAlert
  | close
  | transportFailure

/-- The TLS steps of HTTP's actions, in order. -/
def tlsSteps (es : List TlsEvent) : List Tls.RuntimeStep :=
  es.filterMap fun
    | .tls step => some step
    | _ => none

/-- A closure alert was sent: RFC 8446 6.1's close_notify or user_canceled
(`Tls.Alert.IsClosure`). -/
def SentClosureAlert (es : List TlsEvent) : Prop :=
  ∃ step ∈ tlsSteps es, ∃ a, step.event = .sendAlert a ∧ Tls.Alert.IsClosure a.description

/- RFC 9112 §9.7, verbatim:

   Conceptually, HTTP/TLS is simply sending HTTP messages over a
   connection secured via TLS [TLS13].

   The HTTP client also acts as the TLS client.  It initiates a
   connection to the server on the appropriate port and sends the TLS
   ClientHello to begin the TLS handshake.  When the TLS handshake has
   finished, the client may then initiate the first HTTP request.  All
   HTTP data MUST be sent as TLS "application data" but is otherwise
   treated like a normal connection for HTTP (including potential reuse
   as a persistent connection).
-/

/- RFC 9112 §9.8, verbatim:

   Clients MUST send a closure alert before closing the connection.
   Clients that do not expect to receive any more data MAY choose not to
   wait for the server's closure alert and simply close the connection,
   thus generating an incomplete close on the server side.

   Servers MUST attempt to initiate an exchange of closure alerts with
   the client before closing the connection.  Servers MAY close the
   connection after sending the closure alert, thus generating an
   incomplete close on the client side.
-/

/-- Every HTTP octet is sent as TLS application data once the handshake has
finished: the client's Finished is in the verified handshake history
(`Tls.MainComplete` of `Tls.runtimeHistory`), and before any closure alert this
side sent. Clients send a closure alert before closing; servers at least
attempt the exchange. Neither waits for a peer alert as a prerequisite to local
closure (RFC 9112 9.7, 9.8). Prefixes may end while the connection remains
open. -/
def TlsTraceOk (isClient : Bool) (es : List TlsEvent) : Prop :=
  ∀ pre e post, es = pre ++ e :: post →
    TlsEvent.close ∉ pre ∧ TlsEvent.transportFailure ∉ pre ∧
    (∀ step bs, e = .tls step → step.event = .sendApplicationData bs →
      Tls.MainComplete (Tls.runtimeHistory (tlsSteps pre)) ∧ ¬ SentClosureAlert pre) ∧
    (e = .close → if isClient then SentClosureAlert pre
      else TlsEvent.attemptClosureAlert ∈ pre ∨ SentClosureAlert pre)

end Http1Spec
