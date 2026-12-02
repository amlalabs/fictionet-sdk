import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"
require cryptoSpec from "../../core/verification/crypto-spec"

package protoSshSpec
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoSshSpecModules where
  roots := #[
    `SshProtoSpec,
    `SshObserved,
    `SshStrictKex,
    `SshExtInfo,
    `SshConnection,
    `SshAnyTime,
    `SshRecommended,
    `SshWire,
    `SshDirection,
    `SshDoNothing,
    `SshSatisfiable,
    `SshSatisfiableServer,
    `SshProgress,
    `SshLiveness,
    `SshFraming,
    `SshMessageWire,
    `SshHandshake,
    `SshTrustedKex,
    `SshPeerIdent,
    `SshSignerChoice]

/- Named departures of deployed servers (`OBSERVED.md`). The protocol spec
does not import it. -/

/- Strict key exchange (draft-miller-sshm-strict-kex-01), a companion the
connection relation imports. -/

/- Extension negotiation (RFC 8308), a companion the connection relation
imports. -/

/- Properties of the spec by itself: parties that read the messages of RFC
4253 §11 at any time. -/

/- The SHOULD, SHOULD NOT and RECOMMENDED rules of the SSH RFCs, stated as
the RFCs state them, apart from the MUST rules of `ConnOk` and `PartyLive`. -/

/- Properties of the spec by itself: the wire format of RFC 4251 §5 and the
message codec. -/

/- Properties of the spec by itself: one direction's wire. -/

/- Properties of the spec by itself: the do-nothing party and the MUST-respond
rules. -/

/- Properties of the spec by itself: a whole session meets `ConnOk` and
`PartyLive`. -/

/- Properties of the spec by itself: the same session, the server's end. -/

/- Properties of the spec by itself: a conforming party is never stuck. -/

/- Properties of the spec by itself: a client and a server over one
connection, under the fairness the RFCs assume. -/

/- Properties of the spec by itself: a packet has one framing (RFC 4253
§6). -/

/- Properties of the spec by itself: the decoder accepts exactly the
encodings of the messages it reads. -/

/- Properties of the spec by itself: the first key exchange of a client and
a server completes, under the RFCs' fairness. -/

/- Properties of the spec by itself: a client that trusts the server's host
key completes the first key exchange. -/

/- Properties of the spec by itself: the identification a party reads from
a prefix of its peer's bytes is the one the peer sent (RFC 4253 §4.2). -/

/- Properties of the spec by itself: the verifier's choice of Ed25519 group
equation (RFC 8032 §5.1.7), and why a signer's rule does not depend on it. -/
