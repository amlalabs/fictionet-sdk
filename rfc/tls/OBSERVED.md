# Observed deviations from RFC 8446

The captures, trace checks and capture tools this file names under
`specs/` and `tools/` are not in this repository.

Public TLS 1.3 traffic, captured on 2026-11-19 with OpenSSL 3.0.13
`s_client` through a relay that keeps record boundaries, and trace checked
against `TlsProtoSpec.lean` by `specs/tracecheck/TlsTrace`, shows these
implementations departing from an RFC requirement. Each entry is a named
relaxation in `TlsObserved.lean`: `ObservedOk allowed` is the RFC relation
with exactly the clauses of the relaxations in `allowed` weakened, and
`ObservedOk []` is the RFC relation. The protocol spec never imports that
file.

Each affected trace keeps its RFC rejection (`<trace>_verdict` and
`<trace>_failures` in `specs/tracecheck/TlsTrace/Traces/Public/`) and has a
second theorem stating that it is accepted with exactly its relaxation
(`specs/tracecheck/TlsTrace/ObservedCloseGoogle.lean`,
`ObservedCloseOther.lean` and `AbortTraces.lean`).

## Servers close without close_notify (`closeWithoutNotify`)

- Implementations: the front ends of 16 server deployments: google.com,
  www.google.com, www.youtube.com, ajax.googleapis.com, www.openssl.org,
  www.facebook.com, www.instagram.com, and over HTTP/2 www.amazon.com,
  cdnjs.cloudflare.com, www.cloudflare.com, duckduckgo.com, example.com,
  www.ietf.org, cdn.jsdelivr.net, www.linkedin.com and
  stackoverflow.com. None publishes a version.
- Behavior: the server sends its last application data and then closes the
  TCP connection, with no close_notify and no error alert. On the HTTP/2
  connections it does so after the client's close_notify. OpenSSL then
  answers with a fatal decode_error. Facebook and Instagram send
  close_notify after a HEAD with `Connection: close`, but not after the GET
  that ends their keep-alive exchange.
- RFC: RFC 8446 section 6.1: "Each party MUST send a "close_notify" alert
  before closing its write side of the connection, unless it has already
  sent some error alert." The spec states it in `TraceOk`; the checker in
  `CloseOk`.
- Traces (32): googleKeep, googleHrr, googleResume, googleKeyupdate,
  googleH2, googleApexKeep, youtubeKeep, youtubeHrr, youtubeResume,
  youtubeKeyupdate, youtubeH2, googleapisKeep, googleapisHrr,
  googleapisResume, googleapisKeyupdate, googleapisH2, opensslKeep,
  opensslHrr, opensslResume, opensslKeyupdate, opensslH2, facebookKeep,
  instagramKeep, amazonH2, cdnjsH2, cloudflareH2, duckduckgoH2,
  exampleComH2, ietfH2, jsdelivrH2, linkedinH2, stackoverflowH2. Each is
  rejected by `Conforms` with failures `[missingCloseAlert true]` only, and
  accepted by `ObservedConforms [.closeWithoutNotify]`.

## OpenSSL sends an unprotected alert after the server's encrypted flight (`plaintextHandshakeAlert`)

- Implementation: OpenSSL 3.0.13 `s_client`, run with `-tls1_3`,
  `-verify_return_error` and `-verify_hostname fictionet-mismatch.invalid`,
  a name the server's certificate does not cover.
- Behavior: the client receives the ServerHello and the server's flight
  under the server handshake key, finds the name mismatch, and sends a fatal
  bad_certificate (`02 2a`) in an unprotected record (outer type 21). It
  holds its client handshake key at that point.
- RFC: RFC 8446 section 6: "Like other messages, alert messages are
  encrypted as specified by the current connection state." After the
  ServerHello that state is the client handshake key (section 4.4.4, and
  `ClientAlertKey`). The spec states it in `RecordKeyOk`; the checker in
  `AlertPhaseOk`.
- Traces (5): cloudflareBadname, googleBadname, pythonBadname,
  debianBadname, githubBadname. `Conforms` rejects each with
  `plaintextAlertAfterServerHello` at the alert. Under `Aborts` the
  relaxation makes debianBadname and githubBadname accepted. In the other
  three the server wrote records under its application key that the client
  never derived, so the capture could not open them (`unopened`), and one
  of them follows the alert: they stay rejected with the relaxation, for
  those reasons.

## Not relaxations

- Servers that refuse a ClientHello with a fatal alert (handshake_failure
  to a CCM_8-only offer from Akamai, Cloudflare, Debian, DuckDuckGo,
  Fastly, Wikipedia and nginx.org; protocol_version from nginx.org, which
  has no TLS 1.3) follow RFC 8446 sections 4.1.1 and 4.2.1. `Conforms`
  rejects them because the handshake does not complete; the `Aborts`
  verdict accepts seven of the eight (Fastly is the next entry).
- Fastly (no version published) sends close_notify right after its
  fatal handshake_failure. RFC 8446 section 6.2: an implementation that
  meets a fatal error "MUST close the connection without sending or
  receiving any additional data"; the spec states it in `TraceOk`. Trace:
  fastlyBadsuite, rejected by `Aborts` with `[notEndedByFatalAlert]`. No
  relaxation: a client can ignore the extra alert.
