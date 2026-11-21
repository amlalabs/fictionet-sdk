import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require serialArithmeticSpec from "../../core/verification/serial-spec"
require addressesRoutesSpec from "../../core/verification/address-spec"

package protoQuicSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib QuicProtoSpec
-- The varint definitions the shared WireVarint replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib QuicVarintEquivalence
-- Packet-number reconstruction as it was before it used the shared
-- SerialArithmetic.Quic.appendixCandidate, and its equivalence with it.
@[default_target] lean_lib QuicPnEquivalence
-- RFC 9000 section 8.2: path validation.
@[default_target] lean_lib QuicPathValidation
-- The RFC rules on packets, frames, datagrams, keys, Version Negotiation,
-- Retry and Stateless Reset, stated over the receiver and sender contexts.
@[default_target] lean_lib QuicPacketRules
-- RFC 9002: loss detection and congestion control.
@[default_target] lean_lib QuicRecovery
-- RFC 9000 7, 10, 13.2 and 18.2; RFC 9001 4: connection rules.
@[default_target] lean_lib QuicConnection
-- RFC 9000 9: connection migration.
@[default_target] lean_lib QuicMigration
-- RFC 9000 2 to 4: stream states, delivery and flow control duties.
@[default_target] lean_lib QuicStreams
-- RFC 9000 5.1, 5.2.2, 5.2.3 and 8.1: endpoint rules and tokens.
@[default_target] lean_lib QuicEndpoint
-- The state machines of the rules above: never stuck, and progress under
-- the fairness the RFCs assume.
@[default_target] lean_lib QuicMachines
-- RFC 9000 12.4, 16 and 19: frames on the wire have one meaning, and every
-- frame whose fields fit section 19 has an encoding.
@[default_target] lean_lib QuicWire
-- RFC 9000 6, 10.3, 17.2.1: a Stateless Reset and a Version Negotiation
-- exchange meet the rules, and the receiver must act on them.
@[default_target] lean_lib QuicResetVnSatisfiable
-- RFC 9002 6.2, 7.6.2, 7.7 and RFC 9000 17.4: the PTO timer, persistent
-- congestion, bursts and the spin bit can be met, and bind.
@[default_target] lean_lib QuicRecoverySatisfiable
-- RFC 9001 6, 6.6: key update and the AEAD confidentiality limit.
@[default_target] lean_lib QuicKeyUpdateSatisfiable
-- RFC 9000 10.1: the idle timeout closes an idle connection.
@[default_target] lean_lib QuicIdleLiveness
-- One connection that meets the rules above at once, and the MUST-act rules
-- that doing nothing breaks.
@[default_target] lean_lib QuicSatisfiable
-- RFC 9000 14: no fragmentation at the IP layer, on the SEND request.
@[default_target] lean_lib QuicNoFragment
-- RFC 9000 14.2.1: ICMP messages and the maximum datagram size.
@[default_target] lean_lib QuicPmtu
-- RFC 9000 14 to 14.2.1: the datagram size rules can be met and bind.
@[default_target] lean_lib QuicPmtuProofs
-- RFC 9001 5.4: removing header protection gives back what the sender
-- protected, for any header protection primitives.
@[default_target] lean_lib QuicHeaderProtection
-- RFC 9000 17: a packet header on the wire has one meaning.
@[default_target] lean_lib QuicPacketWire
-- RFC 9000 17.3.1, RFC 9001 5.3 and 5.4: the 1-RTT packet a sender protects
-- is the one packet a receiver decodes.
@[default_target] lean_lib QuicPacketRoundTrip
-- RFC 9000 9: a migration handled as the migration rules require, and
-- ignoring it breaks them.
@[default_target] lean_lib QuicMigrationSatisfiable
-- RFC 9000 17.2.2 to 17.2.4, RFC 9001 5.3 and 5.4: the Initial, 0-RTT and
-- Handshake packets a sender protects are the packets a receiver decodes.
@[default_target] lean_lib QuicLongRoundTrip
-- RFC 9368 and RFC 9369 4: compatible version negotiation with Version
-- Information met at once, and a silent client or a downgrade caught.
@[default_target] lean_lib QuicVersionInfoSatisfiable
-- RFC 9000 7.4.1, 17.2.3: 0-RTT sent against the remembered limits, accepted
-- by a server that keeps them, and the rules broken by updated or lowered values.
@[default_target] lean_lib QuicZeroRttSatisfiable
-- RFC 9000 5.1, 5.1.2, 5.2.3, 8.1: the endpoint and token rules met at once,
-- and each broken by a run that breaks it.
@[default_target] lean_lib QuicEndpointSatisfiable
-- RFC 9000 17.2, RFC 9001 5.4: a long header packet on the wire has one
-- reading.
@[default_target] lean_lib QuicLongUnique
