# QUIC TLS boundary

`Connection<B, A, H>` directly implements
`SM<tls::handshake::Output<B, H>>` and
`Source<tls::handshake::Input<B>>`. Its public `Handshake` and
`HandshakeEvent` names reexport those shared enums. The caller connects it
to `tls::handshake::Handshake` using their `step` calls. There is one stream
per neighbor, no adapter and no output queue.

Ordered, reassembled CRYPTO bytes carry their encryption level and offset.
The handshake returns receive storage and grants further reading. It produces
raw messages within write credit. QUIC retains these messages only until
acknowledged and protects CRYPTO frames with packet keys derived from the
reported traffic secrets. Transmit storage for each handshake message is
supplied by the caller; acknowledged messages are removed from the send table.

`Connection::parameters` writes the local extension bytes into caller storage:
initial source connection ID, original destination connection ID at a server,
and disabled active migration. These bytes are supplied to the handshake
constructor. Retry is not used. Peer parameter validation checks all duplicate
identifiers, including unknown identifiers, numeric and byte value shapes,
sender roles, required connection identifiers and their authenticated values.
Duplicate checking parses once and sorts a temporary, fallibly allocated
identifier list; it does not repeatedly parse the extension prefix.
The negotiated ACK delay exponent is applied to ACK delays. Unknown parameters
are ignored after duplicate checking. `Connection::peer_parameters` exposes
the received bytes only after TLS completion. Completion without parameters
closes with a transport parameter error.

The existing UDP, application and recovery interfaces and packet machinery
are retained. The rustls QUIC interoperability test checks the actual boundary,
CRYPTO reassembly, all three packet key levels, transport parameter exchange,
peer Finished, server confirmation and HANDSHAKE_DONE. Separate properties
check missing parameters, duplicate and role-invalid parameters, connection
identity, and withholding parameters until establishment.

## Public API

Added names under `quic_conn`:

- `Error::TransportParameter`.
- `Connection::parameters`, `Connection::peer_parameters`.
- `Handshake::Parameters` with `bytes`, `length`.
- `HandshakeEvent::Buffer`, `HandshakeEvent::KeyUpdate`,
  `HandshakeEvent::ChangeCipherSpec`, `HandshakeEvent::Close` through the shared
  input enum. The connection itself emits only `Writable` and `Crypto`.
- `Handshake::Write::length`, `Handshake::Read::boundary`,
  `HandshakeEvent::Crypto::start`, `HandshakeEvent::Crypto::boundary`.

No existing QUIC public name was removed. The two old enum definitions were
replaced by reexports. `Handshake::Write::bytes` now moves `B` directly;
`Secrets::read` and `Secrets::write` are optional to express a directional
installation. `Handshake::Alert` carries `tls::Error`; QUIC maps its TLS alert
description to a connection error. The TLS API additions and removals are
listed in the neighboring TLS README.

## Verification status

This work is incomplete. Every existing theorem statement and proof is retained
and points at the whole-engine translation. The independent specification now
also states the transport parameter validity and establishment requirements.
The isolated `QuicState.lean` was deleted. Whole-source extraction succeeds;
Aeneas rejects mixed recursion between protocol parser implementations,
`Parse::show`, and `Layout`. The first group includes `quic::ReadOctets`, used
by the actual packet decoder. The same blocker affects the TLS parsers.
No protocol or codec source was changed outside this task's allowed boundary.

`lake build` fails because the required `FictionetEngines.lean` has not been
generated. No theorem has been checked against the complete connection. The
retained phase, history, gate, packet reservation, non-reuse, overlap and
delivery proofs await that translation. Whole-connection refinement,
cryptographic assumptions, arbitrary-trace recovery, resource and amplification
bounds, end-to-end authentication and performance bounds remain unproved.
The RFC specification builds. No scripts, replacement model, opaque own-code
declarations, excluded functions or partial generated translation were added.
