import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require serialArithmeticSpec from "../../core/verification/serial-spec"
require addressesRoutesSpec from "../../core/verification/address-spec"

package protoTcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib TcpWireSpec

@[default_target] lean_lib TcpProtoSpec

-- The work of option parsing, bounded for every option area.
@[default_target] lean_lib TcpOptionWork where
  roots := #[`TcpProtoSpec.OptionWork]

-- The modular comparisons as they were before they used the shared serial
-- arithmetic, and their equivalence with it. Nothing imports it.
@[default_target] lean_lib TcpSerialEquivalence

-- The endpoint rules: timers, congestion control, the application and IP
-- interfaces, over the endpoint log.
@[default_target] lean_lib TcpEndpoint where
  roots := #[`TcpProtoSpec.Endpoint]

-- Which record an arriving segment reaches: its TCB, a record in LISTEN, or
-- CLOSED (RFC 9293 sections 3.3.1, 3.9.1.1, 3.10.7).
@[default_target] lean_lib TcpLookup where
  roots := #[`TcpProtoSpec.Lookup]

-- RFC 6582 NewReno fast recovery and RFC 5681 equation (2), with witnesses.
@[default_target] lean_lib TcpNewReno where
  roots := #[`TcpProtoSpec.NewReno]

-- RFC 6675 loss recovery from the SACK scoreboard (IsLost, SetPipe, NextSeg
-- rule 1, step C), with witnesses.
@[default_target] lean_lib TcpSackRecovery where
  roots := #[`TcpProtoSpec.SackRecovery]

-- RFC 9438 CUBIC congestion control specification and witnesses.
@[default_target] lean_lib TcpCubic where
  roots := #[`TcpProtoSpec.Cubic]

-- Properties of the spec by itself: decidability of the rules on
-- a concrete log, the wire format and its round trip, satisfiability by a working connection,
-- zero-window probing (MUST-35, MUST-36), never stuck, MUST-40 liveness, the
-- liveness of owed replies, the two-endpoint liveness of the active open, the
-- endpoint rules satisfiable by a connection with its application, SND.NXT
-- and the sequence number of every octet sent, counted from the ISS, and
-- retransmission on endless runs; the passive peer's log of the same connection;
-- the deletions of LAST-ACK and TIME-WAIT made; a passive open that the zero-window
-- allowance, a SHOULD, leaves incomplete; the passive side's endpoint rules satisfiable;
-- the application's calls carried out on endless runs.
@[default_target] lean_lib TcpProperties where
  roots := #[`TcpProtoSpec.Mathlib, `TcpProtoSpec.Decide, `TcpProtoSpec.Wire, `TcpProtoSpec.Satisfiable,
    `TcpProtoSpec.ZeroWindow, `TcpProtoSpec.Progress, `TcpProtoSpec.EndpointSatisfiable,
    `TcpProtoSpec.WireRoundTrip, `TcpProtoSpec.ResetProgress, `TcpProtoSpec.Replies,
    `TcpProtoSpec.Handshake, `TcpProtoSpec.HandshakeRun, `TcpProtoSpec.SendStream,
    `TcpProtoSpec.Retransmission, `TcpProtoSpec.PeerLog, `TcpProtoSpec.Deletion, `TcpProtoSpec.PassiveStall,
    `TcpProtoSpec.PeerEndpoint, `TcpProtoSpec.CallsInRun, `TcpProtoSpec.TcpAuditR3Witnesses,
    `TcpProtoSpec.TcpAuditClaudeWitnesses, `TcpProtoSpec.OfferedEdgeWitnesses,
    `TcpProtoSpec.R1R2TimeWaitWitnesses, `TcpProtoSpec.RetransmitEntryWitnesses,
    `TcpProtoSpec.RetransmitPartialWitnesses,
    `TcpProtoSpec.TcpSweepWitnesses]

@[default_target] lean_lib TcpSynProbeWitnesses where
  roots := #[`TcpProtoSpec.SynProbeWitnesses]

-- The 2026-11-26 congestion-control RFC sweep: positive and negative
-- witnesses for each rule it changed (RFC 9438, RFC 3168, RFC 3042, RFC 5681).
@[default_target] lean_lib TcpSweepCcWitnesses where
  roots := #[`TcpProtoSpec.TcpSweepCcWitnesses]

-- The final RFC spec fixes of the cold audit of the three sweeps: positive
-- and negative witnesses for each row (SWS, SMSS, broadcast, challenge
-- throttle, Packet Too Big retransmission, MSS option).
@[default_target] lean_lib TcpSpecFinalWitnesses where
  roots := #[`TcpProtoSpec.TcpSpecFinalWitnesses]
