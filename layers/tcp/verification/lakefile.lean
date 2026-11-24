import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-tcp`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require rfcForm from "../../../core/verification/rfc-form"
require codecProofs from "../../../codec/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceStreams from "../../../interfaces/streams/verification"
require interfaceByteStream from "../../../interfaces/byte-stream/verification"
require protoTcp from "../../../protocols/tcp/verification"
require protoTcpSpec from "../../../rfc/tcp"
require socketsSpec from "../../../rfc/sockets"

package layerTcp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetLayerTcp

-- RFC 9293 Table 6: the acceptability test against rfc/tcp.
@[default_target] lean_lib TcpLayerAcceptable

-- The user calls (OPEN, SEND, CLOSE, ABORT) against rfc/sockets and rfc/tcp.
@[default_target] lean_lib TcpLayerUser

-- The ISN the layer seats: M + F (RFC 9293 3.4.1, RFC 6528 3).
@[default_target] lean_lib TcpLayerIsn

-- RFC 9293 section 3.10.7.4, RFC 7323 section 5.3, RFC 5961: an arriving
-- segment in the synchronized states and SYN-RECEIVED against rfc/tcp.
@[default_target] lean_lib TcpLayerArrive

-- RFC 9293 sections 3.1 and 3.8.6.2.1: the segment a pull writes against rfc/tcp.
@[default_target] lean_lib TcpLayerSegmentOut

-- The host: SYNs the address rules ignore, no room while resets fill the queue, no padding.
@[default_target] lean_lib TcpLayerHost

-- The reset queue stays in its arena; every call of the host keeps it.
@[default_target] lean_lib TcpLayerQueue

-- RFC 9293 section 3.9.2.2: an ICMP error on a connection against rfc/tcp.
@[default_target] lean_lib TcpLayerIcmp

-- RFC 9293 sections 3.3.1, 3.5.2, 3.9.1.1, 3.10.7.1-2: host dispatch, CLOSED and LISTEN.
@[default_target] lean_lib TcpLayerDispatch

-- RFC 9293 section 3.10.7.3 and RFC 7323 section 2.2: SYN-SENT arrival against rfc/tcp.
@[default_target] lean_lib TcpLayerSynSent

-- RFC 5681 sections 3.1, 3.2 and 4.1: congestion control against rfc/tcp.
@[default_target] lean_lib TcpLayerCongestion

-- Host-level API, ingress dispatch, and egress reset pipeline against rfc/tcp.
@[default_target] lean_lib TcpLayerCalls

-- RFC 9438 fixed-point CUBIC congestion control against rfc/tcp/TcpProtoSpec/Cubic.
@[default_target] lean_lib TcpLayerCubic

-- RFC 6582 NewReno and RFC 5681 equation (2) against rfc/tcp/TcpProtoSpec/NewReno.
@[default_target] lean_lib TcpLayerNewReno

-- RFC 2018 / RFC 6675 SACK and RFC 3168 ECN against rfc/tcp.
@[default_target] lean_lib TcpLayerSackEcn

-- RFC 6675 section 4: the run table as the SACK scoreboard (IsLost, SetPipe, NextSeg rule 1) against rfc/tcp.
@[default_target] lean_lib TcpLayerScoreboard

-- SACK scoreboard Runs<E> invariant and preservation (clear, prune_below, add, ingest_sack).
@[default_target] lean_lib TcpLayerSackInv

-- RFC 6675 section 5: the connection's SACK loss recovery (sack_recovery, plan_lost, plan_first, plan_owed, resent) against rfc/tcp.
@[default_target] lean_lib TcpLayerSackRecovery

-- Tier-1 RFC gaps 1-6 (R1/R2, Karn RTT, TOS/TTL, upward reports/URG, host OPEN, challenge-ACK/TW reuse).
@[default_target] lean_lib TcpLayerTier1

-- Whole-layer TCP top theorems against TcpProtoSpec.HostCalls.form (MeetsRfc + PadsNothing).
@[default_target] lean_lib TcpLayerTop

-- Frozen 4-group TCP top relational invariant (RowsInv, NotBeforeInv, DueInv, CleanAt, HostWakeEq).
@[default_target] lean_lib TcpLayerTopInv

-- Base case (Tcp.new -> TcpTopRel) and Check B2 closed witness (tcp_starts_net_default).
@[default_target] lean_lib TcpLayerTopStart

-- Frozen 4-phase interfaces (Handshake, Data, Close, Timers) and top assembly (tcp_meets_rfc_of_phases).
@[default_target] lean_lib TcpLayerTopAssembly

-- RFC 9293 section 3.10.4: the FIN bit of the segment a pull writes against rfc/tcp (FinAfterCloseOk, finSeqOf).
@[default_target] lean_lib TcpLayerSegmentFin

-- RFC 9293 section 3.10.4: a CLOSE the row takes queues the FIN, and the FIN goes once the queued text is out.
@[default_target] lean_lib TcpLayerCloseFin

-- Phase 4: clearing Form 2 deferrals (Layer.unblocked keeps TcpTopRel).
@[default_target] lean_lib TcpLayerTopTimersDeferred

-- Phase 4: the host's wake, Tcp::earliest's walk over rows.
@[default_target] lean_lib TcpLayerTopTimersWake

-- Phase 4: Tcp::deferred_chosen and Tcp::earliest with nothing deferred.
@[default_target] lean_lib TcpLayerTopTimersChosen

-- Recoverability of the host log: the delete step through HostReads (shared by Phases 1-4).
@[default_target] lean_lib TcpLayerTopRecoverable

-- Invariant-independent RFC endpoint-trace and HostReads snoc preservation lemmas (shared by Phases 2-3).
@[default_target] lean_lib TcpLayerTopDataRfc

-- Pure TcpProtoSpec preservation for STATUS / setting user calls (shared by Phases 1-4).
@[default_target] lean_lib TcpLayerTopHandshakeUserTrace

-- Pure TcpProtoSpec reclaim-close & finishing lemmas (shared by Phases 1-4).
@[default_target] lean_lib TcpLayerTopHandshakeReclaim

-- Phase 1 (Handshake) per-function *_spec lemmas and no-op steppers.
@[default_target] lean_lib TcpLayerTopHandshakeSpecs

-- Phase 1 (Handshake) datagram/segment/row *_spec lemmas and PathMtu/ProbeDue arrivals.
@[default_target] lean_lib TcpLayerTopHandshakeRowSpecs

-- Phase 1 (Handshake) connection-level *_spec lemmas and refusal CallObl helpers.
@[default_target] lean_lib TcpLayerTopHandshakeConnSpecs

-- Phase 1 (Handshake) host-call refusal CallObl, unmatched ICMP ArriveObl, and non-conn HostEv stepper.
@[default_target] lean_lib TcpLayerTopHandshakeHostSpecs
@[default_target] lean_lib TcpLayerTopHandshakeConnOps
@[default_target] lean_lib TcpLayerTopHandshakeArriveBase
@[default_target] lean_lib TcpLayerTopHandshakeTrace
@[default_target] lean_lib TcpLayerTopHandshakeSynSentSpecs
@[default_target] lean_lib TcpLayerTopHandshakeHostLog
@[default_target] lean_lib TcpLayerTopHandshakeOnTime
-- Wave 2 (syncing next): StatusSet, Open, ArriveDispatch, DiscardedHelpers, ArriveDiscarded, IcmpSpecs, ArriveIcmp, ArriveIcmpEnd, ArriveListenSyn
@[default_target] lean_lib TcpLayerTopHandshakeStatusSet
@[default_target] lean_lib TcpLayerTopHandshakeOpen
lean_lib TcpLayerTopHandshakeArriveDispatch
lean_lib TcpLayerTopHandshakeDiscardedHelpers
lean_lib TcpLayerTopHandshakeArriveDiscarded
@[default_target] lean_lib TcpLayerTopHandshakeIcmpTrace
lean_lib TcpLayerTopHandshakeIcmpSpecs
lean_lib TcpLayerTopHandshakeArriveIcmp
lean_lib TcpLayerTopHandshakeArriveIcmpEnd
lean_lib TcpLayerTopHandshakeListenSynTrace
@[default_target] lean_lib TcpLayerTopHandshakeTickSpecs
lean_lib TcpLayerTopHandshakeArriveListenSyn
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvSpecs
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvTake
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvOpen
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvHostReads
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstRfc
@[default_target] lean_lib TcpLayerTopHandshakeTickTrace
@[default_target] lean_lib TcpLayerTopHandshakePreEstRxTrace
@[default_target] lean_lib TcpLayerTopHandshakeEstRxTrace
