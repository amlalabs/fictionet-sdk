import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require cryptoSpec from "../../core/verification/crypto-spec"

package protoSshSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib SshProtoSpec

/-- Named departures of deployed servers (`OBSERVED.md`). The protocol spec
does not import it. -/
@[default_target] lean_lib SshObserved

/-- Strict key exchange (draft-miller-sshm-strict-kex-01), a companion the
connection relation imports. -/
@[default_target] lean_lib SshStrictKex

/-- Extension negotiation (RFC 8308), a companion the connection relation
imports. -/
@[default_target] lean_lib SshExtInfo

@[default_target] lean_lib SshConnection

/-- Properties of the spec by itself: parties that read the messages of RFC
4253 §11 at any time. -/
@[default_target] lean_lib SshAnyTime

/-- The SHOULD, SHOULD NOT and RECOMMENDED rules of the SSH RFCs, stated as
the RFCs state them, apart from the MUST rules of `ConnOk` and `PartyLive`. -/
@[default_target] lean_lib SshRecommended

/-- Properties of the spec by itself: the wire format of RFC 4251 §5 and the
message codec. -/
@[default_target] lean_lib SshWire

/-- Properties of the spec by itself: one direction's wire. -/
@[default_target] lean_lib SshDirection

/-- Properties of the spec by itself: the do-nothing party and the MUST-respond
rules. -/
@[default_target] lean_lib SshDoNothing

/-- Properties of the spec by itself: a whole session meets `ConnOk` and
`PartyLive`. -/
@[default_target] lean_lib SshSatisfiable

/-- Properties of the spec by itself: the same session, the server's end. -/
@[default_target] lean_lib SshSatisfiableServer

/-- Properties of the spec by itself: a conforming party is never stuck. -/
@[default_target] lean_lib SshProgress

/-- Properties of the spec by itself: a client and a server over one
connection, under the fairness the RFCs assume. -/
@[default_target] lean_lib SshLiveness

/-- Properties of the spec by itself: a packet has one framing (RFC 4253
§6). -/
@[default_target] lean_lib SshFraming

/-- Properties of the spec by itself: the decoder accepts exactly the
encodings of the messages it reads. -/
@[default_target] lean_lib SshMessageWire

/-- Properties of the spec by itself: the first key exchange of a client and
a server completes, under the RFCs' fairness. -/
@[default_target] lean_lib SshHandshake

/-- Properties of the spec by itself: a client that trusts the server's host
key completes the first key exchange. -/
@[default_target] lean_lib SshTrustedKex

/-- Properties of the spec by itself: the identification a party reads from
a prefix of its peer's bytes is the one the peer sent (RFC 4253 §4.2). -/
@[default_target] lean_lib SshPeerIdent

/-- Properties of the spec by itself: the verifier's choice of Ed25519 group
equation (RFC 8032 §5.1.7), and why a signer's rule does not depend on it. -/
@[default_target] lean_lib SshSignerChoice
