import Lake
open Lake DSL

require protoQuicSpec from "../../../protocols/quic/verification/spec"
require protoTlsSpec from "../../../protocols/tls/verification/spec"
require tlsSpec from "../../tls/verification"
require sharedRttSpec from "../../../core/verification/rtt-spec"
require cryptoSpec from "../../../core/verification/crypto-spec"

package quicConnectionProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib QuicConnEngineSpec
@[default_target] lean_lib QuicPathEngineSpec
@[default_target] lean_lib QuicPacketEngineSpec
@[default_target] lean_lib QuicConnProgress
@[default_target] lean_lib QuicConnMemory
@[default_target] lean_lib QuicConnProtocol

-- RFC 9001: the connection's side of the TLS interface
-- (engines/tls/verification/TlsQuicInterface.lean) and their agreement.
@[default_target] lean_lib QuicTlsFit

-- RFC 9001 section 4.1.3: runs that receive and deliver a real CRYPTO message.
@[default_target] lean_lib QuicTlsFitReceive

-- RFC 9001 section 5: packet protection as named contracts, composed with
-- packet number encoding and core's serial decoder.
@[default_target] lean_lib QuicProtection

-- RFC 9001 sections 5.1, 5.2 and 6.1: which keys the packet rules' key
-- parameters are, by the shared crypto specification's QUIC derivations.
@[default_target] lean_lib QuicKeySchedule

-- Engine refines protocol: the connection engine's rules against the packet
-- spec's state rules (integrity and confidentiality limits, the failure
-- count, Version Negotiation, one packet per level, one PATH_CHALLENGE).
@[default_target] lean_lib QuicConnPacketRules

-- RFC 9002: the sent history the timed recovery theorems build on.
@[default_target] lean_lib QuicRecoveryLiveness

-- Spec done check 6: the duties, the urgency contract over finite traces, and
-- the first timed theorems.
@[default_target] lean_lib QuicConnDuties

-- The duties on real traces: an engine that does nothing breaks `Urgent`, an
-- answering server meets it, and a client Initial datagram `Step.flush` refuses.
@[default_target] lean_lib QuicConnDutiesWitness

-- RFC 9001 sections 4.1.3 and 4.1.4: TLS has nothing for QUIC when the clock
-- moves forward (`TlsQuiet`), on TLS's full client walk.
@[default_target] lean_lib QuicTlsQuiet

-- The client handshake run over TLS's full client walk: `TlsQuiet` met up to
-- the server's Finished and broken by a held Finished; why the walk cannot
-- complete a QUIC handshake.
@[default_target] lean_lib QuicHandshakeRun

-- The packet-number decoder as it was before it used the shared
-- SerialArithmetic.Quic.appendixCandidate, its equivalence with it, and the
-- bridge to the shared checked decoder. Nothing imports it.
@[default_target] lean_lib QuicConnSerialEquivalence

-- Spec done check 1: the whole-connection memory bound.
@[default_target] lean_lib QuicConnBound

-- RFC 9002 sections 2 and 7: which sent packets get a row.
@[default_target] lean_lib QuicConnTracked

-- RFC 9002 sections 2, 6.2.4 and 7; RFC 9000 section 10.2.1: runs with a full
-- table, a close at the limit, and ACK-only packets that take no row.
@[default_target] lean_lib QuicConnTrackedWitness

-- Spec done check 5: the work bound.
@[default_target] lean_lib QuicConnWork

-- The bound admits ordinary traffic.
@[default_target] lean_lib QuicConnBoundExample

-- The RTT state, initial RTT and PTO period as they were before they used
-- the shared RttSpec.Quic, their equivalence with it, and the bridges from the
-- shared estimator update and key-discard reset to the engine's own relations.
-- Nothing imports it.
@[default_target] lean_lib QuicConnRttEquivalence

-- RFC 9002 section 2: bytes in flight are the rows of the sent table.
@[default_target] lean_lib QuicConnFlight

-- RFC 9002 sections 6.1 and 6.2: first facts about the timer state.
@[default_target] lean_lib QuicConnTimer

-- RFC 9002 Appendix A.5 and A.8; spec done check 6: the timer state in every
-- reachable state, wake times, and the timed theorems.
@[default_target] lean_lib QuicConnTimed

-- RFC 9002 sections 6.1, 6.2.1 and 6.2.4; spec done check 6: an outstanding
-- packet settles by a closed bound (`packet_settles_by`).
@[default_target] lean_lib QuicConnSettle

-- RFC 9000 sections 12.3 and 13.2.1; RFC 9002 sections 2 and 6.4: with no
-- packet from the peer, the sends and the packet numbers of a space are bounded.
@[default_target] lean_lib QuicConnQuiet

-- `Punctual` met and broken on the client of QuicConnTrackedWitness.
@[default_target] lean_lib QuicConnTimedWitness

-- RFC 9000 section 10.1; RFC 9002 sections 6.2.1 and 6.2.4: a client that hears
-- nothing closes at its idle timeout (`silentRun`, `fullRun`).
@[default_target] lean_lib QuicConnSilentWitness

-- RFC 9000 section 10.2: closing ends at the deadline the clock reaches.
@[default_target] lean_lib QuicConnRetirement

-- RFC 9002 sections 6.1.2 and 6.2.4: a loss by the time threshold after the
-- probe's acknowledgment, with `packet_settles_by` applied (`lossyRun`).
@[default_target] lean_lib QuicConnLossyWitness

-- RFC 9000 sections 12.2 and 13.1: packets counted when a flush puts them on
-- the wire, and acknowledgments counted when they arrive.
@[default_target] lean_lib QuicConnWire

-- RFC 9000 section 12.2, RFC 9002 section 6: `packet_settles_by` with the path
-- premise at the wire; a built packet leaves before the clock moves.
@[default_target] lean_lib QuicConnWireSettle

-- RFC 9000 section 13.2.1, RFC 9002 section 6.2.4: a client's owed Initial ACK at
-- the smallest table (review 1441 QUIC-H2).
@[default_target] lean_lib QuicConnInitialAck

-- RFC 9000 section 14.1: a 1200-byte Initial ACK with no PADDING (review 1441
-- QUIC-H2).
@[default_target] lean_lib QuicConnInitialAckWitness

-- RFC 9002 section 7.6.2: a loss interval before the first RTT sample and one after.
@[default_target] lean_lib QuicConnCongestionWitness

-- RFC 9001 sections 5.3 and 5.4: the seal at the protection boundary (review
-- 1441 QUIC-H1).
@[default_target] lean_lib QuicConnSeal

-- RFC 9000 sections 5.1.1, 5.1.2, 19.15 and 19.16: finite connection ID inventories.
@[default_target] lean_lib QuicConnCidInventory

-- Supervisor Decision 1: a failed seal closes the connection, once.
@[default_target] lean_lib QuicConnSealFailure

-- RFC 9002 section 6.3: an accepted Retry resets recovery and drops the
-- datagram being built; the runs from `c5` and `c6`.
@[default_target] lean_lib QuicConnRetry

-- The client handshake prefix at any table of at least two rows, and the owed
-- Initial ACK sent and flushed before the clock moves.
@[default_target] lean_lib QuicHandshakePrefix

-- RFC 9002 sections 6.2.1 and 6.3: the PTO after an accepted Retry counts from
-- the Retry, then from the first Initial sent after it.
@[default_target] lean_lib QuicConnRetryTimer

-- A smaller owed Initial acknowledgment can remain unsent past the bound.
@[default_target] lean_lib QuicConnAckStarve

-- RFC 9002 Appendix A.7 and A.10: what reads a settled row (Decision 13), and a
-- late ACK of a lost row that leaves the timer and the backoff.
@[default_target] lean_lib QuicConnFreshRow

-- Decision 12: the refusal arms (a duplicate of a processed packet, an ACK
-- packet at a receive limit).
@[default_target] lean_lib QuicConnRefusedArms
-- Two Handshake probes after the Initial space is gone: the backoff keeps
-- each increment across the Handshake sends.
@[default_target] lean_lib QuicHandshakeProbe
