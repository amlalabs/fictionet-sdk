# Observed QUIC behavior beyond RFC 9000 and RFC 9369

The captures, trace checks and capture tools this file names under
`specs/` and `tools/` are not in this repository.

Real QUIC and HTTP/3 traffic, captured 2026-11-19 from a host in the
eastern United States to 27 public endpoints with the aioquic 1.2.0 client, decrypted
with the client's keys and checked by `specs/tracecheck/QuicTrace` and
`specs/tracecheck/Http3Trace`. Each entry gives the implementation, its
behavior, the RFC sentence and the captures.

These are entries only. None is a relaxation: there is no Lean Observed
relation for QUIC. aioquic is the capture client, not a server peer, and the
QUIC trace relation has no path model a migration relaxation could weaken.
The protocol spec (`QuicProtoSpec.lean`) states the RFC as written.

## aioquic 1.2.0 seals a version 2 Initial with version 1 keys

- Implementation: aioquic 1.2.0, as the client, after the server switched to
  QUIC version 2 by compatible version negotiation (RFC 9368): LiteSpeed
  (www.litespeedtech.com, openlitespeed.org) and ngtcp2 (nghttp2.org:4433,
  nghttp2.org:4434).
- Behavior: the client's first Initial after the server's version 2 Initial
  (an ACK-only Initial with a version 2 long header) opens only with the
  version 1 Initial salt and the version 1 labels. `aioquic/quic/connection.py`
  swaps the Initial keys to the negotiated version on the server side only.
  The server drops the packet, and the handshake still completes.
- RFC: RFC 9369 section 3.3.1 (the version 2 Initial salt) and section 3.3.2
  (the "quicv2" HKDF labels), for every version 2 packet; RFC 9368 sections
  2.3 and 4 (after compatible negotiation the client uses the negotiated
  version).
- Captures: the basic, resume and mobility scenarios of
  `specs/tracecheck/QuicTrace/Traces/Net/LitespeedWww*.lean`,
  `LitespeedOls*.lean`, `Ngtcp2Nghttp2*.lean` and `Ngtcp2Retry*.lean`. The
  packet is listed as not opened in each module's doc and is absent from the
  checked trace, so QuicTrace accepts these captures.

## aioquic 1.2.0 uses the "quic ku" label for a version 2 key update

- Implementation: aioquic 1.2.0, as the client, on a version 2 connection
  when the capture driver calls `request_key_update`.
- Behavior: the client's first 1-RTT packet with Key Phase 1 opens with keys
  from HKDF-Expand-Label(secret, "quic ku"), not "quicv2 ku" (10 of 10
  packets). The servers cannot read anything after it; they retransmit
  NEW_CONNECTION_ID and the client times out.
- RFC: RFC 9369 section 3.3.2 (version 2 uses "quicv2 ku"); RFC 9001
  section 6.1. The protocol spec takes the label by version (`labelKu`).
- Captures: `LitespeedWwwMobility`, `LitespeedOlsMobility`,
  `Ngtcp2Nghttp2Mobility`, `Ngtcp2RetryMobility`. The packets are absent
  from the checked traces and listed in each module's doc.

## aioquic 1.2.0 never resends a 0-RTT request lost to a Retry

- Implementation: aioquic 1.2.0, as the client, resuming with 0-RTT against
  a server that answers with Retry: aioquic (quic.aiortc.org:4434),
  picoquic (test.privateoctopus.com:4434), ngtcp2 (nghttp2.org:4434).
- Behavior: the request goes out only in one 0-RTT packet sent before the
  server's Retry. The server cannot use 0-RTT sent before a Retry, and
  aioquic never sends the stream data again in 1-RTT, so the request is
  never answered and the client times out.
- RFC: RFC 9000 section 13.3: "Application data sent in STREAM frames is
  retransmitted in new STREAM frames unless the endpoint has sent a
  RESET_STREAM for that stream." Section 17.2.3: "After a client receives a
  Retry packet, 0-RTT packets are likely to have been lost or discarded by
  the server. A client SHOULD attempt to resend data in 0-RTT packets after
  it sends a new Initial packet." RFC 9002 section 6.3.
- Captures: `specs/tracecheck/Http3Trace/Traces/Net/AioquicRetryResume.lean`,
  `PicoquicRetryResume.lean`, `Ngtcp2RetryResume.lean`. Each stays rejected
  by Http3Trace (`streamScope false 0`: the request stream has no response),
  which is right: the exchange is incomplete.

## Fastly and nginx ignore a client port migration they did not disable

- Implementation: Fastly (www.python.org, http3.is) and nginx
  (quic.nginx.org), as servers. www.fastly.com did follow the move
  (`FastlyWwwMobility` is accepted).
- Behavior: after the client moved to a new local port and sent non-probing
  frames (STREAM, RETIRE_CONNECTION_ID) from it, the server kept sending to
  the old port until the end and never sent PATH_CHALLENGE to the new one;
  the client times out. None of these servers sent the
  disable_active_migration transport parameter. nginx also sent two
  short-header packets the 1-RTT keys do not open, which are not stateless
  resets for any NEW_CONNECTION_ID token it issued.
- RFC: RFC 9000 section 9.3: "If the recipient permits the migration, it
  MUST send subsequent packets to the new peer address and MUST initiate
  path validation (Section 8.2) to verify the peer's ownership of the
  address if validation is not already underway." Section 18.2,
  disable_active_migration, is how a server refuses: "An endpoint that
  receives this transport parameter MUST NOT use a new local address when
  sending to the address that the peer used during the handshake."
- Captures: `specs/tracecheck/Http3Trace/Traces/Net/FastlyPythonMobility.lean`,
  `Http3IsMobility.lean`, `NginxQuicMobility.lean`. QuicTrace accepts them
  (it has no path model); each stays rejected by Http3Trace
  (`streamScope false 4`: the request sent after the move has no response).
