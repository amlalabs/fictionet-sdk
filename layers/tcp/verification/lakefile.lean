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

-- Phase 3 (close): per-function *_spec lemmas for close_row, close, abort and the row reports.
@[default_target] lean_lib TcpLayerTopCloseSpec

-- Phase 3 (close): Tcp::pull_report and Takes::pull *_spec lemmas.
@[default_target] lean_lib TcpLayerTopClosePull

-- Phase 3 (close): call-log events no host reading sees (Allowed, Finished, OnTime, Kept).
@[default_target] lean_lib TcpLayerTopCloseLog

-- Phase 3 (close): TcpTopRel across a step that moves only clocks (frame).
@[default_target] lean_lib TcpLayerTopCloseFrame

-- Phase 3 (close): CLOSE and ABORT on a name that holds no connection (call_close_stale, call_abort_stale).
@[default_target] lean_lib TcpLayerTopCloseStale

-- Phase 3 (close): the row's reports as take_report and the invariant read them.
@[default_target] lean_lib TcpLayerTopCloseReports

-- Phase 3 (close): Takes.pull draining pending upward reports (pull_core).
@[default_target] lean_lib TcpLayerTopClosePullStep

-- Phase 3 (close): pure TcpProtoSpec snoc lemmas for live CLOSE and ABORT.
@[default_target] lean_lib TcpLayerTopCloseUserRfc

-- Phase 3 (close): pure TcpProtoSpec snoc lemmas for ABORT RST and early CLOSE.
@[default_target] lean_lib TcpLayerTopCloseUserRfc2

-- Phase 3 (close): RecReads pair/address consistency and IncReopens preservation across close/abort.
@[default_target] lean_lib TcpLayerTopCloseReopen

-- Phase 3 (close): shared helpers for call_close and call_abort.
@[default_target] lean_lib TcpLayerTopCloseHelpers

-- Phase 3 (close): full HostQ.Close (stale + live, early close + synchronized FIN queue).
@[default_target] lean_lib TcpLayerTopCloseCall

-- Phase 3 (close): full HostQ.Abort (stale + live, with and without ABORT RST).
@[default_target] lean_lib TcpLayerTopCloseAbort

-- Phase 3 (close): per-function *_spec lemmas for Phase 3 arrival (TIME-WAIT reopen, dup FIN, after_ack, arrive_fin).
@[default_target] lean_lib TcpLayerTopCloseArriveSpec

-- Phase 3 (close): pure TcpProtoSpec state-transition & twAnchor lemmas for Phase 3 arrival.
@[default_target] lean_lib TcpLayerTopCloseArriveRfc

-- Phase 3 (close): total 2H Aeneas *_spec lemmas for synced-row arrival helpers.
@[default_target] lean_lib TcpLayerTopCloseArriveSyncSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemmas for ACK window/SACK/RTT/ECN helpers.
@[default_target] lean_lib TcpLayerTopCloseArriveAckSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemmas for CC (NewReno/CUBIC) helpers.
@[default_target] lean_lib TcpLayerTopCloseArriveCcSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemmas for advance_una/duplicate helpers.
@[default_target] lean_lib TcpLayerTopCloseArriveUnaSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemma for arrive_ack_with on synced states.
@[default_target] lean_lib TcpLayerTopCloseArriveAckSyncSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemmas for arrive_text on open states.
@[default_target] lean_lib TcpLayerTopCloseArriveTextSpec

-- Phase 3 (close): pure TcpProtoSpec FIN-arrival RFC lemmas (isDuplicateAck_fin_false, etc.).
@[default_target] lean_lib TcpLayerTopCloseArriveOpenFinRfc

-- Phase 3 (close): arrival dispatch helpers & queue-full Arrived.Untaken.
@[default_target] lean_lib TcpLayerTopCloseArriveUntaken

-- Phase 3 (close): pure TcpProtoSpec endpoint lemmas for TIME-WAIT RFC 6191 reopen.
@[default_target] lean_lib TcpLayerTopCloseArriveReopenRfc

-- Phase 3 (close): shared arrival bridge lemmas (decode, netSwap, below, TIME-WAIT clean send & tick/heard).
@[default_target] lean_lib TcpLayerTopCloseArriveCommon

-- Phase 3 (close): RFC 6191 §2 TIME-WAIT reopen arrival (arrive_phase3_reopen).
@[default_target] lean_lib TcpLayerTopCloseArriveReopen

-- Phase 3 (close): pure TcpProtoSpec endpoint & HostReads lemmas for non-reopen TIME-WAIT arrivals.
@[default_target] lean_lib TcpLayerTopCloseArriveTwRfc

-- Phase 3 (close): pure RFC helpers & total Aeneas *_spec lemmas for non-reopen TIME-WAIT arrivals.
@[default_target] lean_lib TcpLayerTopCloseArriveTwSpec

-- Phase 3 (close): non-reopen TIME-WAIT execution & branch classification.
@[default_target] lean_lib TcpLayerTopCloseArriveTwClassify

-- Phase 3 (close): non-reopen TIME-WAIT arrival (arrive_phase3_timeWait).
@[default_target] lean_lib TcpLayerTopCloseArriveTimeWait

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
