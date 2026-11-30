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

-- CUBIC avoidance state against the log (rowCubicSync): native bounds, cubicCaBounds steps.
@[default_target] lean_lib TcpLayerTopCubicSync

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

-- Loss-recovery row facts carried next to RowMatchesInc (NewReno recover, Limited Transmit, RTO origin).
@[default_target] lean_lib TcpLayerTopRowRecovery

-- The ACK-stage arms of RowRecovery for a processed open row (advancing ACK outside recovery).
@[default_target] lean_lib TcpLayerTopRowRecoveryAck

-- Whole-step facts of a processed open row past the ACK stage (Agreed kept, four-tuple, match, records).
@[default_target] lean_lib TcpLayerTopOpenGoFacts

-- SCAFFOLD (rebuild/scaffold-open-go-row-records only): OpenGoRowRecords top-down.
@[default_target] lean_lib TcpLayerTopOpenGoRowRecords

-- The receive tail of a processed open row past the ACK stage (ESTABLISHED / FIN-WAIT, CLOSE-WAIT / CLOSING / LAST-ACK).
@[default_target] lean_lib TcpLayerTopOpenGoTail

-- Row reads of a processed open row past the ACK stage (what the step keeps; the fields that read only that).
@[default_target] lean_lib TcpLayerTopOpenGoReads

-- The deferred first-handoff record across received segments and closes.
@[default_target] lean_lib TcpLayerTopRowDeferredOriginRx

-- SYN and zero-window readbacks of an idle row (synAcked, zeroWindowRegime).
@[default_target] lean_lib TcpLayerTopRowDeferredOriginNative

-- Path row facts carried next to RowMatchesInc (path_sync, mss_path, path floor; SMSS <= smssCap).
@[default_target] lean_lib TcpLayerTopRowPath
@[default_target] lean_lib TcpLayerTopRowPathNative
-- Merged SACK intervals, octet counts and sequence offsets for the SACK history clause.
@[default_target] lean_lib TcpLayerTopRowSackMerge
@[default_target] lean_lib TcpLayerTopRowSack
@[default_target] lean_lib TcpLayerTopRowSackNative

-- RowsInv with the row records carried next to RowMatchesInc (RowsInvPlus, TcpTopInvPlus).
@[default_target] lean_lib TcpLayerTopRowsInvPlus
-- Kits for the row records of a changed row (field-keeping steps, SEND/RECEIVE, clock steps, the reopen).
@[default_target] lean_lib TcpLayerTopRowsInvPlusKit
@[default_target] lean_lib TcpLayerTopRowsInvPlusArrive
-- The TIME-WAIT stay, reset and reopen row records, below the TIME-WAIT finishers.
@[default_target] lean_lib TcpLayerTopRowsInvPlusTwRecords
@[default_target] lean_lib TcpLayerTopRowsInvPlusClose
-- The unsent SYN-RECEIVED reads where a row becomes SYN-RECEIVED (accept_syn, the TIME-WAIT reopen, SYN-SENT).
@[default_target] lean_lib TcpLayerTopRowsInvPlusAccept
-- SynSentFresh across the segment a SYN-SENT row sends (its SYN, first or again).
@[default_target] lean_lib TcpLayerTopRowsInvPlusSynEmit
-- SynSentFresh across the retransmission timeout of a SYN-SENT row.
@[default_target] lean_lib TcpLayerTopRowsInvPlusSynRto
-- The carried untaken and backpressure arrivals (dispatch, LISTEN, SYN-SENT and SYN-RECEIVED folds).
@[default_target] lean_lib TcpLayerTopRowsInvPlusFolds
@[default_target] lean_lib TcpLayerTopRowsInvPlusProc
-- RowsInvPlus over the steps with an explicit record witness (SynRecv close/endNext, slot frames, calm tick).
@[default_target] lean_lib TcpLayerTopRowsInvPlusSteps
-- RowsInvPlus over the timer steps that leave the slot CLOSED or LISTEN.
@[default_target] lean_lib TcpLayerTopRowsInvPlusTimers
-- RowsInvPlus over the R2 return to TIME-WAIT, its ECN release and the reincarnating slot frame.
@[default_target] lean_lib TcpLayerTopRowsInvPlusReturns
-- RowsInvPlus over the 9 non-data host & lifecycle transitions (unblocked, release, refused, pull, deferred, status, set, open_passive, open_active).
@[default_target] lean_lib TcpLayerTopRowsInvPlusHost
@[default_target] lean_lib TcpLayerTopChallengeCount
@[default_target] lean_lib TcpLayerTopRowReads
-- Producers and frames for the awaited crossing row reads.
@[default_target] lean_lib TcpLayerTopRowReadsAwaited
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvKeepsAwaited
-- Producers and frames for the SYN-RECEIVED SND.MAX <= ISS + 1 row read.
@[default_target] lean_lib TcpLayerTopRowReadsSynRecvMax

-- Base case (Tcp.new -> TcpTopRel) and Check B2 closed witness (tcp_starts_net_default).
@[default_target] lean_lib TcpLayerTopStart

-- Frozen 4-phase interfaces (Handshake, Data, Close, Timers) and top assembly (tcp_meets_rfc_of_phases).
@[default_target] lean_lib TcpLayerTopAssembly
@[default_target] lean_lib TcpLayerTopArriveOver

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

-- Phase 3 (close): *_spec lemmas for ack_of_syn and the head of arrive_ack_with.
@[default_target] lean_lib TcpLayerTopCloseArriveAckOfSynSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemmas for CC (NewReno/CUBIC) helpers.
@[default_target] lean_lib TcpLayerTopCloseArriveCcSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemmas for advance_una/duplicate helpers.
@[default_target] lean_lib TcpLayerTopCloseArriveUnaSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemma for arrive_ack_with on synced states.
@[default_target] lean_lib TcpLayerTopCloseArriveAckSyncSpec

-- Phase 3 (close): total 2H Aeneas *_spec lemmas for arrive_text on open states.
@[default_target] lean_lib TcpLayerTopCloseArriveTextSpec
@[default_target] lean_lib TcpLayerTopCloseArriveTotal
@[default_target] lean_lib TcpLayerTopCloseArriveWalk
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvTotal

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
@[default_target] lean_lib TcpLayerTopCloseReceiveState
@[default_target] lean_lib TcpLayerTopCloseArriveTwSpec

-- Phase 3 (close): non-reopen TIME-WAIT execution & branch classification.
@[default_target] lean_lib TcpLayerTopCloseArriveTwClassify

-- Phase 3 (close): non-reopen TIME-WAIT arrival (arrive_phase3_timeWait).
@[default_target] lean_lib TcpLayerTopCloseArriveDue
@[default_target] lean_lib TcpLayerTopCloseArriveTimeWait
@[default_target] lean_lib TcpLayerTopCloseArrivalRoute
@[default_target] lean_lib TcpLayerTopCloseArrivalInputs
@[default_target] lean_lib TcpLayerTopCloseTwStay
@[default_target] lean_lib TcpLayerTopCloseArriveTwLeaves
@[default_target] lean_lib TcpLayerTopCloseArriveTwNoRoom
@[default_target] lean_lib TcpLayerTopCloseArriveTwAccept
@[default_target] lean_lib TcpLayerTopCloseArriveTwListener

-- Phase 3 (close): host-log and endpoint steps of the LAST-ACK -> CLOSED arrival.
@[default_target] lean_lib TcpLayerTopCloseArriveLastAckLog

-- Phase 3 (close): the closed row and call-layer burst of the LAST-ACK -> CLOSED arrival.
@[default_target] lean_lib TcpLayerTopCloseArriveLastAckBurst

-- Phase 3 (close): LAST-ACK -> CLOSED on the ACK of our FIN, the host step (lastAck_close_step).
@[default_target] lean_lib TcpLayerTopCloseArriveLastAckFinish

-- Phase 3 (close): CLOSING -> TIME-WAIT on the ACK of our FIN (closing_ack_timeWait).
@[default_target] lean_lib TcpLayerTopCloseArriveClosingTw

-- Phase 3 (close): CLOSING -> TIME-WAIT through the actual take path (closing_take_general_timeWait).
@[default_target] lean_lib TcpLayerTopCloseArriveClosingHost

-- Phase 3 (close): CLOSING and LAST-ACK arrivals from the selected row (closing, last_ack of CloseArrivalInputs).
@[default_target] lean_lib TcpLayerTopCloseArriveClosingLastAck
@[default_target] lean_lib TcpLayerTopCloseArriveLastAckFinLog

-- Phase 3 (close): CLOSING arrivals past the ACK check on the ticked row, and the host step.
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGo

-- Phase 3 (close): the arms of a CLOSING or LAST-ACK arrival (the native run returns, the RST and non-Go arms).
@[default_target] lean_lib TcpLayerTopCloseArriveClosingArms
@[default_target] lean_lib TcpLayerTopCloseArriveClosingDueClose

-- Phase 3 (close): the due tick of a CLOSING or LAST-ACK row, and the arrival after it.
@[default_target] lean_lib TcpLayerTopCloseArriveClosingDue
@[default_target] lean_lib TcpLayerTopCloseArriveClosingTick

-- Phase 3 (close): an open data row whose due tick at the arrival closes it.
@[default_target] lean_lib TcpLayerTopCloseArriveOpenDueClose

-- Phase 3 (close): a peer FIN arrival on an open data row with a timer due.
@[default_target] lean_lib TcpLayerTopCloseArrivePeerFinDue

-- Phase 3 (close): the host fields of the processed row of a peer FIN past the ACK check (PeerFinGoInputs, row half).
@[default_target] lean_lib TcpLayerTopCloseArrivePeerFinGoRow

-- Phase 3 (close): the processed row of a CLOSING or LAST-ACK arrival past the ACK check (the CloseGoStep producer).
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoStep
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoTail
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoRow
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoTimers
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoTailAny
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoFields
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoMatch
@[default_target] lean_lib TcpLayerTopRowPeerFinSynAcked
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoRest
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoReplies
@[default_target] lean_lib TcpLayerTopCloseArriveLastSend
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoTiming
@[default_target] lean_lib TcpLayerTopRowSynUnacked
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoSyn
-- Phase 2 (data): other_go's arm where the text reaches a retained FIN on an advancing ACK (otherGoKeptJoinAdv).
@[default_target] lean_lib TcpLayerTopDataArriveOtherGoKeptFin
-- Phase 2 (data): the same text on a quiet ACK or with URG; all such arms (otherGoKeptJoinStep_holds).
@[default_target] lean_lib TcpLayerTopDataArriveOtherGoKeptQuiet
-- Phase 3 (close): the ACK classes of a CLOSE-WAIT / CLOSING / LAST-ACK row past the ACK check.
@[default_target] lean_lib TcpLayerTopCloseArriveClosingGoClasses
-- Phase 2 (data): other_go's CLOSE-WAIT arm by ACK class (otherGoCloseWaitStep_holds).
@[default_target] lean_lib TcpLayerTopDataArriveOtherGoCloseWait

-- Phase 3 (close): the LAST-ACK row the ACK of our FIN closes (lastAck_close_row).
@[default_target] lean_lib TcpLayerTopCloseArriveLastAckRow

-- Phase 3 (close): our FIN on a LAST-ACK row and the ACK that acknowledges it.
@[default_target] lean_lib TcpLayerTopCloseArriveFinAckRfc

-- Phase 3 (close): the peer's FIN in the receive log (RCV.NXT over the FIN, peerFinSeq, needsAck).
@[default_target] lean_lib TcpLayerTopCloseArriveFinLog

-- Phase 3 (close): arrive_fin per state against the log (TIME-WAIT, CLOSE-WAIT, CLOSING, stay).
@[default_target] lean_lib TcpLayerTopCloseArriveFinStep

-- Phase 3 (close): the take path of a FIN segment to arrive_fin (decode, take_general, arrive_open, arrive_text).
@[default_target] lean_lib TcpLayerTopCloseArriveFinTake

-- The receive queue of an accepted FIN segment on a row before the peer's FIN.
@[default_target] lean_lib TcpLayerTopDataGeneralGoTextFin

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
@[default_target] lean_lib TcpLayerTopHandshakeStatusSet
@[default_target] lean_lib TcpLayerTopHandshakeRecovery
@[default_target] lean_lib TcpLayerTopHandshakeOpenListen
@[default_target] lean_lib TcpLayerTopHandshakeOpen
@[default_target] lean_lib TcpLayerTopHandshakeArriveDispatch
@[default_target] lean_lib TcpLayerTopHandshakeDiscardedHelpers
@[default_target] lean_lib TcpLayerTopHandshakeArriveDiscarded
@[default_target] lean_lib TcpLayerTopHandshakeIcmpTrace
@[default_target] lean_lib TcpLayerTopHandshakeIcmpSpecs
@[default_target] lean_lib TcpLayerTopHandshakeArriveIcmp
@[default_target] lean_lib TcpLayerTopHandshakeIcmpNoMatch
@[default_target] lean_lib TcpLayerTopHandshakeArriveIcmpEnd
@[default_target] lean_lib TcpLayerTopHandshakeListenSynTrace
@[default_target] lean_lib TcpLayerTopHandshakeTickSpecs
@[default_target] lean_lib TcpLayerTopHandshakeArriveListenSyn
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvSpecs
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvTake
-- Phase 1: take_general for a LISTEN or SYN-SENT row (no settling).
@[default_target] lean_lib TcpLayerTopHandshakeTakeRow
-- Phase 1: the record's logs after a bad ACK and its reset (connRstOwe).
@[default_target] lean_lib TcpLayerTopHandshakeConnRstLog
@[default_target] lean_lib TcpLayerTopHandshakeConnRstHost
@[default_target] lean_lib TcpLayerTopHandshakeConnRstStep
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstMatch
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstArm
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvSettle
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvListenRules
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvBoundLocal
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCloseHost
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCloseBlocked
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCloseDefs
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCloseRows
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCloseStep
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvClose
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvFront
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvFrontStep
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvFrontNow
@[default_target] lean_lib TcpLayerTopHandshakeTickTrace
@[default_target] lean_lib TcpLayerTopHandshakePreEstRxTrace
@[default_target] lean_lib TcpLayerTopHandshakeEstRxTrace
-- Phase 1 SYN-SENT arrival (Claude worker tcp-pw-synsent): host-step *_spec lemmas.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentTake
-- Phase 2 Data: per-function ring buffer specs.
@[default_target] lean_lib TcpLayerTopDataRing

-- Phase 2 Data: per-function user send/receive & host_send/host_receive specs.
@[default_target] lean_lib TcpLayerTopDataUser

-- Phase 2 Data: totality + RunsInv specs for assemble.Runs.
@[default_target] lean_lib TcpLayerTopDataRuns

-- Phase 2 Data: per-function synchronized RX helper specs.
@[default_target] lean_lib TcpLayerTopDataArriveCore

-- Phase 2 Data: per-function synchronized RX text assembly & reset specs.
@[default_target] lean_lib TcpLayerTopDataArriveText

-- Phase 2 Data: per-function synchronized ACK, RTT, idle & PAWS helper specs.
@[default_target] lean_lib TcpLayerTopDataArriveAck

-- Phase 2 Data: per-function congestion timeout, idle_due, retransmit_timeout, tick & row_would_owe_reset specs.
@[default_target] lean_lib TcpLayerTopDataTick

-- Phase 2 Data: per-function SACK ingest, scoreboard queries, sack_recovery, unsent & be32 specs.
@[default_target] lean_lib TcpLayerTopDataFast

-- Phase 2 Data: frozen RFC trace snoc preservation lemmas for incoming .received x m.
@[default_target] lean_lib TcpLayerTopDataRfcRx

-- Phase 2 Data: frozen RecReads & HostReads snoc preservation for incoming .received x m.
@[default_target] lean_lib TcpLayerTopDataRfcHostRx

-- Phase 2 Data: frozen RFC trace & host-log snoc preservation for non-wire reaction entries.
@[default_target] lean_lib TcpLayerTopDataRfcReact

-- Phase 2 Data: frozen EndpointTraceUntimed snoc preservation for non-wire reaction entries.
@[default_target] lean_lib TcpLayerTopDataRfcReactTrace

-- Phase 2 Data: frozen RFC trace snoc preservation for .lossDetected and .wire (.cwndReduced).
@[default_target] lean_lib TcpLayerTopDataRfcLoss

-- Phase 2 Data: frozen RecReads/HostReads/EndpointTraceUntimed snoc lemmas for .lossDetected and .wire (.cwndReduced).
@[default_target] lean_lib TcpLayerTopDataRfcLossHost

-- Phase 2 Data: frozen Kept, At, NonDecreasing, owedQueue, and hostRefused OnTime helpers.
@[default_target] lean_lib TcpLayerTopDataKept

-- Phase 2 Data: frozen protocol-level reclaim/abort reset & close lemmas.
@[default_target] lean_lib TcpLayerTopDataReclaimCore

-- Phase 2 Data: frozen endpoint-level reclaim/abort step & NoPendingEndpointObligations lemmas.
@[default_target] lean_lib TcpLayerTopDataReclaim

-- Phase 2 Data: universal EndpointFinished reclaim/abort suffix theorem.
@[default_target] lean_lib TcpLayerTopDataEndpointFinish

-- Phase 2 Data: Agreed-independence of sndState core, sentAcks, receiveState & AckDeadlinesOkCalls.
@[default_target] lean_lib TcpLayerTopDataAgreedIndep

-- Phase 2 Data: prefix protocol alignment and Recoverable ACK-deadline extraction.
@[default_target] lean_lib TcpLayerTopDataAlign

-- Phase 2 Data: universal OnTime / Recoverable host-finish constructor.
@[default_target] lean_lib TcpLayerTopDataOnTime

-- Phase 2 Data: relational TcpTopInv -> OnTime / Recoverable bridge.
@[default_target] lean_lib TcpLayerTopDataRelOnTime

-- No connection log carries a source route (the reading's arrivals and OPEN calls).
@[default_target] lean_lib TcpLayerTopRouteFree

-- Phase 2 Data: shared sentBefore, stream, ring, and host-step helpers for call_send / call_receive.
@[default_target] lean_lib TcpLayerTopDataUserHelpers

-- Phase 2 Data: Phase2Data.call_send (Tcp.host_call on Send).
@[default_target] lean_lib TcpLayerTopDataSend

-- Phase 2 Data: Phase2Data.call_receive (Tcp.host_call on Receive).
@[default_target] lean_lib TcpLayerTopDataRecv
@[default_target] lean_lib TcpLayerTopDataPhase

-- Phase 2 Data: per-function congestion control, handle_ece, advance_una, recovery & duplicate specs.
@[default_target] lean_lib TcpLayerTopDataCong

-- Phase 2 Data: per-function arrive_ack, arrive_open*, arrive_row_with, and Tcp.take* specs (Phase 2).
@[default_target] lean_lib TcpLayerTopDataTake

-- Phase 2 Data: arrival preparation (datagram/reading bridge, dispatch, fast checksum, clock step, controlOnly).
@[default_target] lean_lib TcpLayerTopDataArrivePrep

-- Phase 2 Data: RFC-to-row preservation core for synchronized non-FIN arrivals.
@[default_target] lean_lib TcpLayerTopDataArriveRfcCore

-- Phase 2 Data: accepted in-order RST closing an open data row.
@[default_target] lean_lib TcpLayerTopDataArriveRst

-- Phase 2 Data: exact board-membership (`inBoard`) and ring-storage byte specs for RX assembly.
@[default_target] lean_lib TcpLayerTopDataRunsMem
@[default_target] lean_lib TcpLayerTopDataEarlyAbove

-- Phase 2 Data: open-row no-FIN `.process` serial arithmetic & position specs.
@[default_target] lean_lib TcpLayerTopDataProcPos

-- Phase 2 Data: open-row no-FIN `.process` RFC RX/urgent bridge.
@[default_target] lean_lib TcpLayerTopDataProcRfc

-- A FIN offered to the receive state on an open row (ReceiveQueueOk).
@[default_target] lean_lib TcpLayerTopDataProcRfcFin

-- Phase 2 Data: byte-exact `arrive.Conn.arrive_text` specs for open rows.
@[default_target] lean_lib TcpLayerTopDataProcText

-- Phase 2 Data: open-row `.process` RFC send-side, state-flag, ECN, and observer steps.
@[default_target] lean_lib TcpLayerTopDataProcSnd

-- Phase 2 Data: frozen RFC trace & host-log snoc preservation for `.timerExpired` and `.negativeAdvice`.
@[default_target] lean_lib TcpLayerTopDataRfcTick

-- Phase 2 Data: frozen RFC trace & host-log snoc preservation for `.wire (.closed t .timeout)` + report.
@[default_target] lean_lib TcpLayerTopDataRfcTickClose

-- Phase 2 Data: composable NoPendingEndpointObligations restoration for .process, .lossDetected, and non-closing .timerExpired bursts.
@[default_target] lean_lib TcpLayerTopDataProcNoPend

-- Phase 2 Data: pure TcpProtoSpec RecvOk, PAWS/TS, and ValidTraceUntimed bridge for synchronized open-row arrivals.
@[default_target] lean_lib TcpLayerTopDataProcRecvOk

-- Phase 2 Data: pure TcpProtoSpec observer snoc lemmas for reaction, loss, and ECN burst entries.
@[default_target] lean_lib TcpLayerTopDataProcBurstObs

-- Phase 2 Data: pure TcpProtoSpec burst-tail, lastTrigger, and CongestionStepOk helpers.
@[default_target] lean_lib TcpLayerTopDataProcTail

-- Phase 2 Data: pure TcpProtoSpec retransmission, timer, and probe observer snoc lemmas.
@[default_target] lean_lib TcpLayerTopDataProcRetransObs

-- Phase 2 Data: pure TcpProtoSpec multi-event tick-burst theorems (RTO non-close, R2 close, idle close).
@[default_target] lean_lib TcpLayerTopDataTickBurst

-- Phase 2 Data: pure TcpProtoSpec multi-event .lossDetected and .process reaction-burst theorems.
@[default_target] lean_lib TcpLayerTopDataProcBurst

-- Phase 2 Data: pure HostForm/HostCalls multi-event burst lifting (HostReads, Kept, queues, reports).
@[default_target] lean_lib TcpLayerTopDataHostBurst

-- Phase 2 Data: pure algebraic header/flags/TSopt lemmas for the speculative fused RX fast path.
@[default_target] lean_lib TcpLayerTopDataFastAlg

-- Phase 2 Data: closed-port arrival helpers (HostReads, Owed encoding/RstFormOk, HostQueueInv, find_for = none).
@[default_target] lean_lib TcpLayerTopDataArriveClosedPort
-- Phase 1 SYN-SENT arrival (Claude worker tcp-pw-synsent): before the peer SYN only resets are owed.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentOwed
-- Phase 1 SYN-SENT arrival (Claude worker tcp-pw-synsent): what a dropped segment leaves unchanged.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentDropSpec
-- Phase 1 SYN-SENT arrival (Claude worker tcp-pw-synsent): RowMatchesInc after a dropped segment.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentDropRow
@[default_target] lean_lib TcpLayerTopHandshakeSynSentConnRstRow
-- Phase 1 SYN-SENT (Claude worker tcp-pw-synsent): Agreed independence before any processed segment.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedBase
-- Phase 1 SYN-SENT (Claude worker tcp-pw-agreed-a3): the congestion functions under NoProc.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedCongFns
-- Phase 1 SYN-SENT (Claude worker tcp-pw-agreed-a3): congestion, ECN and loss rules under NoProc.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedCongRules
-- Phase 1 SYN-SENT (Claude worker tcp-pw-synsent, A1): derived log state before any processed segment.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedEventCommon
-- Phase 1 SYN-SENT (Claude worker tcp-pw-synsent, A1): EventOk / ValidTraceUntimed under any Agreed.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedEventTrace
-- Phase 4: row planning totality, ACK non-emptiness, and Takes.pull facts.
@[default_target] lean_lib TcpLayerTopTimersPlan
-- Text planned into a zero send window: the one-octet persist probe.
@[default_target] lean_lib TcpLayerTopTimersPlanZeroWindow
-- Phase 4: Tcp::earliest_deferred walk and wake_step.
@[default_target] lean_lib TcpLayerTopTimersWakeStep
-- Phase 4: progress rank and Clauses 1–4 of Phase4Timers.progress_step.
@[default_target] lean_lib TcpLayerTopTimersProgress
-- Phase 4: 6-level burst metric and Clauses 5–6 foundations.
@[default_target] lean_lib TcpLayerTopTimersBurst
-- Phase 4: row-level burst monotonicity and strict decrease (tick, plan_row, sent).
@[default_target] lean_lib TcpLayerTopTimersBurstRows
-- Phase 4: PlanFacts, sent_burst_lt, and Clauses 5–6 (prepare + emit / unsent).
@[default_target] lean_lib TcpLayerTopTimersBurstSent
-- Phase 4: step_clock, deferred, offer_reset, and Prepared.Reset emit/unsent.
@[default_target] lean_lib TcpLayerTopTimersReset
-- Phase 4: timerRowDeferred discharge (prepare selects Prepared.Row at_ -> Layer.deferred).
@[default_target] lean_lib TcpLayerTopTimersRowDeferred
-- Phase 4: BurstHost — choose_len / prepare_emit / prepare_unsent strict burst decrease.
@[default_target] lean_lib TcpLayerTopTimersBurstHost
-- Phase 4: Quietness after prepare = ok (none, s'), Clause 4 advance, and o = none OnTime / not Due.
@[default_target] lean_lib TcpLayerTopTimersQuiet
-- Phase 4: progress_step 6-clause wrapper and owes_prepare_of_owed_pos.
@[default_target] lean_lib TcpLayerTopTimersProgressWrap
-- Phase 4: prepare_none_finished (wake = U64.max -> Finished).
@[default_target] lean_lib TcpLayerTopTimersFinished
-- Phase 4: isolated user-timeout RFC lemmas (userTimeoutExpiredAt, UserTimeoutOk, TimeoutCloseOk).
@[default_target] lean_lib TcpLayerTopTimersUserTimeout
-- Phase 4: pure-RFC timer-close burst preservation (time_wait_due, idle_due, R2 timeout).
@[default_target] lean_lib TcpLayerTopTimersCloseRfc
-- Phase 4: pure-RFC .sent step equations, AckCountOk credit invariant, TsClockOk, ValidTraceUntimed snoc.
@[default_target] lean_lib TcpLayerTopTimersSendRfc
-- Phase 4: pure-RFC EndpointTraceUntimed + NoPendingEndpointObligations snoc for .sent x m.
@[default_target] lean_lib TcpLayerTopTimersSendEndpoint
-- Phase 4: pure-RFC single-step snoc for timerExpired / negativeAdvice / reportR1 / congestion / cwndReduced.
@[default_target] lean_lib TcpLayerTopTimersAuxRfc
-- Phase 4: row-level timer helpers (settle, refresh_cold_mask, close_row, time_wait_due, arm_idle, idle_due, check_retrans_r1_r2).
@[default_target] lean_lib TcpLayerTopTimersTickRow
-- Phase 4: unsent, listen_again/restore_time_wait, congestion timeouts, and RTO expiry.
@[default_target] lean_lib TcpLayerTopTimersRtoSpecs
-- Phase 4: output.Conn.retransmit_timeout (all four branches).
@[default_target] lean_lib TcpLayerTopTimersRetransmit
-- Phase 4: output.Conn.tick and tick_if_not_deferred.
@[default_target] lean_lib TcpLayerTopTimersTickRto
-- Phase 4: row-level emission helpers (isn_hash_total, seat_syn_iss, arm_persist, hold).
@[default_target] lean_lib TcpLayerTopTimersEmitRow
-- Phase 4: output.Conn.sent sub-helper specs (resent, idle_sent, after_fin_sent, sent_karn, sent_cold, sent_idle_restart, offered).
@[default_target] lean_lib TcpLayerTopTimersEmitSent
-- Phase 4: RowMatchesInc preservation across Conn::tick sub-steps.
@[default_target] lean_lib TcpLayerTopTimersTickRfc
-- The effective send width: the lifted interval where the 32-bit form is exact.
@[default_target] lean_lib TcpLayerTopAdoptedWidth
-- Phase 4: RTO R2-close & 1-5 step backoff-burst RFC proofs.
@[default_target] lean_lib TcpLayerTopTimersRtoRfc
-- Phase 1 SYN-SENT (Claude worker tcp-pw-agreed-a2): Agreed independence of the RTT, RTO and retransmission rules.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedRttFns
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedRttRules
-- Phase 1 SYN-SENT (Claude worker tcp-pw-agreed-a4): values of the log read the same for any Agreed before any processed segment.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedUserCommon
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedUserTimers
-- Phase 1 SYN-SENT (Claude worker tcp-pw-agreed-a4): user-call, data and report rules and NoPendingEndpointObligations read the same for any Agreed before any processed segment.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedUserRules
-- SYN-SENT: the Agreed values are free until the peer SYN is processed (all rule groups).
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreed
-- SYN-SENT: AgreedOk at the processed peer SYN.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentAgreedOk
-- SYN-SENT: the endpoint log after a crossing SYN, under the Agreed it fixes.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentSynTrace
-- SYN-SENT: RecvOk of a segment that is not processed, before the peer SYN.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentRecv
-- SYN-SENT: the RFC 9293 3.10.7.3 branch a row with its SYN sent takes.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentClassify
-- SYN-SENT: the step for a segment the row drops.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentDropStep
-- The selected-row transport arrival, the step given the unicast fact.
@[default_target] lean_lib TcpLayerTopDataPhaseSelect
-- The same over the carried relation: the step gets the row records of its witness.
@[default_target] lean_lib TcpLayerTopDataPhaseSelectPlus
-- SYN-SENT: every quiet arrival that processes no SYN, and the remainder.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentFolded
-- SYN-SENT: the native host steps for a SYN to process and the zero-MSS resets.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentProcessStep
-- SYN-SENT: the native steps of a SYN,ACK with an acceptable ACK to ESTABLISHED.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstRow
-- SYN-SENT: a crossing SYN (simultaneous open), the native row.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingRow
-- SYN-SENT: the option offers after a crossing SYN (the crossing_offers row clause).
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingOffers
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingStep
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingRecv
-- SYN-SENT: the receive decision on a SYN,ACK that acknowledges our SYN.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstRecv
-- SYN-SENT: no acknowledgment sent before a processed arrival.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstNoProc
-- SYN-SENT: the SYN,ACK decision from the row's send variables.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstRecvRow
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingArrive
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingRowOk
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingFields
-- SYN-SENT: the resets for a SYN or SYN,ACK that leaves no send room.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentZeroMss
-- SYN-SENT: the abort close after the reset for a SYN,ACK that leaves no send room, the record's log.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentZeroMssTrace
-- SYN-SENT: a SYN,ACK that leaves no send room, its reset and abort as an arrival step.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentZeroMssAbort
-- SYN-SENT: the text stage of a SYN,ACK with URG, text or FIN.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstText
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstFacts
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstMatch
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstKept
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstLog
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstFields
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstHost
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstBare
-- SYN-SENT: the bare SYN,ACK row from the native run.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstBareRun
-- SYN-SENT: the ProcOut of a SYN,ACK.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstOut
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTen
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstProcRow
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTextRecv
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTextNative
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTextRow
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTextRun
-- SYN-SENT: the log facts the SYN,ACK step reads.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstPreLog
-- SYN-SENT: what a SYN,ACK agrees and moves on the log.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstBurst
-- SYN-SENT: the bare SYN,ACK arrival (ArriveObl).
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstArrive
-- SYN-SENT: the arrival of a SYN,ACK carrying text (ArriveObl).
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTextArrive
-- SYN-SENT: the peer SYN split (ACK x send MSS), the zero-MSS full-ring leaf, case e and SynSentRemainder.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentProcess
-- SYN-SENT: SynAckTextArriveOk from the arrival of each URG/text/FIN leaf.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTextCompose
-- SYN-SENT: the SYN,ACK arrival with URG (the urgent report), by leaf.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTextUrg
-- SYN-SENT: the per-slot clauses (ProcRowOk) of the row a SYN,ACK with URG, text or FIN leaves.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstTextProcRow
-- SYN-SENT: the SYN,ACK arrival's SYN-SENT row facts from the row records.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstReact
-- SYN-SENT: the records of the ESTABLISHED row a bare SYN,ACK leaves.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstRecords
-- SYN-SENT: the bare SYN,ACK arrival with its records step (one path for ArriveObl and ArriveOblPlus).
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstArriveRecords
-- Host reads with a record's live log read under another Agreed (SYN-SENT handshakes).
@[default_target] lean_lib TcpLayerTopHandshakeHostReadsSwap
-- SYN-SENT: the timestamp, ECN, keep-alive, Karn and retransmission fields of that row.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingSync
-- SYN-SENT: the row clauses of the row a crossing SYN leaves (CrossingRowOk).
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingCompose
-- SYN-SENT: the per-slot clauses (ProcRowOk) of the SYN-RECEIVED row a crossing SYN leaves.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCrossingProcRow
-- SYN-SENT: the step for a reset with an acceptable ACK.
@[default_target] lean_lib TcpLayerTopHandshakeSynSentResetStep
-- Phase 2 Data: GeneralTake route and TcpObsEq (rows read the same) with TcpTopRel transfer.
@[default_target] lean_lib TcpLayerTopDataGeneralDefs
-- Phase 2 Data: arrive_open_general_with branch spec (general path).
@[default_target] lean_lib TcpLayerTopDataGeneralOpenBranch
-- Phase 2 Data: ProcRowOk, the per-slot invariant clauses of a processed row.
@[default_target] lean_lib TcpLayerTopDataGeneralProcRow
-- Phase 2 Data: the receiver decision on an open row (openRx, rxVerd) against rfc/tcp.
@[default_target] lean_lib TcpLayerTopDataGeneralRx
-- Phase 2 Data: ActionOk / SyncedActionOk on an open synchronized row, by outcome.
@[default_target] lean_lib TcpLayerTopDataGeneralRxAction
-- Phase 2 Data: the Rust arrival checks against the open-row decision.
@[default_target] lean_lib TcpLayerTopDataGeneralRxBridge
-- Phase 2 Data: RecvOk of the open-row decision.
@[default_target] lean_lib TcpLayerTopDataGeneralRxRecv
-- Phase 2 Data: the open-row classifier (outcomes of arrive_open_general_with with their decision).
@[default_target] lean_lib TcpLayerTopDataGeneralClassify
-- Phase 2 Data: classify_general_with, the outcome of an open-row arrive_open_general_with run.
@[default_target] lean_lib TcpLayerTopDataGeneralClassifyRun
-- Phase 2 Data: OpenEnv of an open row from RowsInv / RowMatchesInc and its log trace facts.
@[default_target] lean_lib TcpLayerTopDataGeneralEnv
-- Phase 2 Data: burst facts of a .process arrival.
@[default_target] lean_lib TcpLayerTopDataGeneralProcEvs
-- Phase 2 Data: the .process arrival step, host side.
@[default_target] lean_lib TcpLayerTopDataGeneralProcHost

-- Phase 2 Data: the processed row of an open-row arrival (ProcOut, GoStep statement).
@[default_target] lean_lib TcpLayerTopDataGeneralGo

-- Phase 2 Data: the same-ACK slice of GoStep from the host take call.
@[default_target] lean_lib TcpLayerTopDataGeneralGoHost
-- Phase 2 Data: the same-ACK slice with retrans_timer_ge_lastSend proved and the other open fields named.
@[default_target] lean_lib TcpLayerTopDataGeneralGoSameAck
-- Phase 2 Data: the same-ACK slice's processed arrival with its reaction entries after the receive.
@[default_target] lean_lib TcpLayerTopDataGeneralGoReact
-- Phase 2 Data: a congestion record (and cwndReduced) as the reaction after the same-ACK receive.
@[default_target] lean_lib TcpLayerTopDataGeneralGoReactCong
-- Phase 2 Data: cong_sync of the processed row on the same-ACK slice.
@[default_target] lean_lib TcpLayerTopDataGeneralGoSameAckCong
-- Phase 2 Data: the same-ACK slice with its reaction entries after the receive.
@[default_target] lean_lib TcpLayerTopDataGeneralGoSameAckReact
-- Phase 2 Data: the ECN, owed, keep-alive and stall fields of the processed row on the same-ACK slice.
@[default_target] lean_lib TcpLayerTopDataGeneralGoSameAckFields

-- Phase 2 Data: the advancing-ACK slice of GoStep (the receive tail and the processed row).
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvTail
-- The advancing ACK's RTT sample against rto_sync and the retransmission timer.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvRtt
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvRow
-- Phase 2 Data: the advancing-ACK slice's processed arrival with the receive's own reactions.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvReact
-- Phase 2 Data: the congestion state, its record and cong_sync after an advancing ACK.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvCong
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvCongCc
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvCongRecovery
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvCongEntry
-- The advancing ACK's ECN state and ecn_sync, ECN on or off, ECN-Echo taken or not.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvEcnRow
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvEcn
@[default_target] lean_lib TcpLayerTopDataGeneralGoProcAlive
@[default_target] lean_lib TcpLayerTopDataGeneralGoProcProbe
@[default_target] lean_lib TcpLayerTopDataGeneralGoAdvTailFields
-- The kept FIN and the owed replies of the advancing ACK's processed row.
@[default_target] lean_lib TcpLayerTopDataGeneralGoProcFields
-- The native ACK stage's zero-window probe answer on a processed arrival's row.
@[default_target] lean_lib TcpLayerTopDataGeneralGoProcAnswer

-- The receive reactions the Go inputs name.
@[default_target] lean_lib TcpLayerTopDataGeneralGoReactInputs

-- Phase 1 SYN-RECEIVED arrival (Claude worker tcp-pw-synrecv), merged for its reset lemmas.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextArrive
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextCases
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextDefs
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextHost
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextListen
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextListenSlot
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextRel
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextRestoreSlot
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextResumed
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEndNextRows
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvHostReads
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvOpen
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvResumed
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstEndpoint
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstObs
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstObsEnd
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstRfc
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstRx
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvRstTrace
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvToListen
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvClassifyAck
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvBeforeSend
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvClassifyRfc
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvClassifyEnv
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvClassify
@[default_target] lean_lib TcpLayerTopHandshakeListenBackpressure
@[default_target] lean_lib TcpLayerTopHandshakeArrivalRoute
-- Phase 2 Data: the log-only clauses of a processed row (go_log).
@[default_target] lean_lib TcpLayerTopDataGeneralGoLog
@[default_target] lean_lib TcpLayerTopDataGeneralGoAckInputs

-- Phase 2 Data: TcpLayerTopDataGeneralEnvTraceSyn.
@[default_target] lean_lib TcpLayerTopDataGeneralEnvTraceSyn

-- Phase 2 Data: TcpLayerTopDataGeneralRowWith.
@[default_target] lean_lib TcpLayerTopDataGeneralRowWith

-- Phase 2 Data: TcpLayerTopDataGeneralUrgentReport.
@[default_target] lean_lib TcpLayerTopDataGeneralUrgentReport


-- Phase 2 Data: TcpLayerTopDataGeneralGoAckSeq.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAckSeq

-- Phase 2 Data: TcpLayerTopDataGeneralGoAckCa.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAckCa

-- Phase 2 Data: TcpLayerTopDataGeneralGoAckObs.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAckObs

-- Phase 2 Data: TcpLayerTopDataGeneralGoAckSnd.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAckSnd

-- Phase 2 Data: TcpLayerTopDataGeneralGoAckSndRow.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAckSndRow

-- Phase 2 Data: TcpLayerTopDataGeneralGoAckBuf.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAckBuf

-- Phase 2 Data: TcpLayerTopDataGeneralGoReadsAppend.
@[default_target] lean_lib TcpLayerTopDataGeneralGoReadsAppend

-- Phase 2 Data: TcpLayerTopDataGeneralGoReadsReopens.
@[default_target] lean_lib TcpLayerTopDataGeneralGoReadsReopens

-- Phase 2 Data: TcpLayerTopDataGeneralGoReads.
@[default_target] lean_lib TcpLayerTopDataGeneralGoReads

-- Phase 2 Data: TcpLayerTopDataGeneralGoSyns.
@[default_target] lean_lib TcpLayerTopDataGeneralGoSyns
-- Phase 4: shared infrastructure for tick_row_rel_step (Own lists, upsertReport, HostReads snoc/reincarnate, R2/idle/ECN bridges).
@[default_target] lean_lib TcpLayerTopTimersTickShared

-- Phase 4: HostReads step for an R2 timeout in SYN-RECEIVED while another record listens (no return to LISTEN).
@[default_target] lean_lib TcpLayerTopTimersTickListen

-- Phase 4: pure-RFC bridges for tick_row_rel_step (R1/R2 prefix, idleUtAtFar, ECN hold clear).
@[default_target] lean_lib TcpLayerTopTimersTickBridges

-- Phase 4: the invariant facts of one row slot (SlotInv), read off TcpTopInv.
@[default_target] lean_lib TcpLayerTopTimersTickSlot

-- Phase 4: one row slot changed with nothing logged keeps TcpTopRel.
@[default_target] lean_lib TcpLayerTopTimersTickFrame

-- Phase 4: the row clock moves forward (slot facts across row.now := max row.now now).
@[default_target] lean_lib TcpLayerTopTimersTickNow

-- Phase 4: Tcp.tick_row_for_take on v2.2 (clock step, tick, settle_listen, flags).
@[default_target] lean_lib TcpLayerTopTimersTickTake

-- Phase 4: one record's log grows (other rows, ended logs and recoverability carry over).
@[default_target] lean_lib TcpLayerTopTimersTickLogParts

-- Phase 4: one slot changed and one record's log grown keeps TcpTopRel (Frame B).
@[default_target] lean_lib TcpLayerTopTimersTickFrameLog

-- Phase 4: a SYN-RECEIVED row starts its record's next log (Frame D).
@[default_target] lean_lib TcpLayerTopTimersTickFrameRe
-- Phase 4: list facts for appending several events of one record (extendMany, listener and state reads).
@[default_target] lean_lib TcpLayerTopTimersTickReadsLists

-- Phase 4: HostReads step appending several events of one record at once (a timer tick's entries).
@[default_target] lean_lib TcpLayerTopTimersTickReads

-- Phase 4: HostReads step for the quiet entries of a timer tick (toHostLog tags; IncReopens kept).
@[default_target] lean_lib TcpLayerTopTimersTickReadsEntries

-- Phase 4: the host around a row tick (write-back, flags, the quiet arrival tick).
@[default_target] lean_lib TcpLayerTopTimersTickHost
-- Phase 4: refresh_cold_mask returns a row whose cold mask is sound (ColdMaskSound).
@[default_target] lean_lib TcpLayerTopTimersTickCalmMask

-- Phase 4: tick that logs nothing, first steps (owes := true, idle_due not closing).
@[default_target] lean_lib TcpLayerTopTimersTickCalmIdle

-- Phase 4: tick that logs nothing, end (ECN timer-hold release, ACK/persist/wake tail).
@[default_target] lean_lib TcpLayerTopTimersTickCalmTail

-- Phase 4: a row tick that logs nothing keeps the slot facts (slotInv_tick_calm).
@[default_target] lean_lib TcpLayerTopTimersTickCalm

-- Phase 4: a row tick that logs nothing keeps TcpTopRel (tick_row_calm_rel).
@[default_target] lean_lib TcpLayerTopTimersTickCalmRel

-- Phase 4: protocol-log functions read by RowMatchesInc are unchanged by an RTO backoff (.cwndReduced).
@[default_target] lean_lib TcpLayerTopTimersTickRtoRmiQuiet

-- Phase 4: endpoint-log functions read by RowMatchesInc after the entries of an RTO backoff.
@[default_target] lean_lib TcpLayerTopTimersTickRtoRmiLog

-- Phase 4: congestion.timeout and cubic_timeout keep round_end and repair.
@[default_target] lean_lib TcpLayerTopTimersTickRtoRmiCc

-- Phase 4: the expiry an ECN timer-hold release logs meets the RFC timer rules.
@[default_target] lean_lib TcpLayerTopTimersTickEcnRfc

-- Phase 4: the slot facts after an ECN timer-hold release (with or without a logged expiry).
@[default_target] lean_lib TcpLayerTopTimersTickEcnSlot

-- Phase 4: the run of an ECN timer-hold release (TickEcnRelease) and its bridge statements.
@[default_target] lean_lib TcpLayerTopTimersTickEcnShape

-- Phase 4: an ECN timer-hold release keeps TcpTopRel (tick_row_ecn_release_rel).
@[default_target] lean_lib TcpLayerTopTimersTickEcnRel

-- Phase 4: what a closing tick logs (close entries as call events, queued reports).
@[default_target] lean_lib TcpLayerTopTimersTickCloseLog

-- Phase 4: the slot facts of a row closed by a tick.
@[default_target] lean_lib TcpLayerTopTimersTickCloseSlot

-- Phase 4: the record's last log after a closing tick (host reading, Inc.Ok, ClosedIncOk).
@[default_target] lean_lib TcpLayerTopTimersTickCloseInc

-- Phase 4: a tick that closes a live row keeps TcpTopRel (tick_close_rel, the shared close step).
@[default_target] lean_lib TcpLayerTopTimersTickCloseRel

-- Phase 4: row facts shared by the closing ticks (tick premises, cold mask, cleared buffers).
@[default_target] lean_lib TcpLayerTopTimersTickCloseRow

-- Phase 4: the TIME-WAIT close of a row tick keeps TcpTopRel (tick_row_tw_rel).
@[default_target] lean_lib TcpLayerTopTimersTickCloseTw

-- Phase 4: the user-timeout close of a row tick keeps TcpTopRel (tick_row_idle_rel).
@[default_target] lean_lib TcpLayerTopTimersTickCloseIdle

-- Phase 4: Conn::tick when nothing is due only moves the row clock (output_tick_early_spec).
@[default_target] lean_lib TcpLayerTopTimersTickEarly

-- Phase 4: what a row tick promises (TickFrame, TickRowOut) and the tick with nothing due.
@[default_target] lean_lib TcpLayerTopTimersTickRelOut

-- Phase 4: a due row tick that logs nothing gives TickRowOut (tick_row_out_calm).
@[default_target] lean_lib TcpLayerTopTimersTickRelCalm

-- Phase 4: negative advice alone before the R2 close keeps the trace and the close condition.
@[default_target] lean_lib TcpLayerTopTimersTickCloseR2Rfc

-- Phase 4: row facts of the R2 abort tick (idle kept, R1 cold mask, reached monotone, closed tail).
@[default_target] lean_lib TcpLayerTopTimersTickCloseR2Row

-- Phase 4: the R2 abort of a row tick keeps TcpTopRel (tick_row_r2_rel).
@[default_target] lean_lib TcpLayerTopTimersTickCloseR2

-- Phase 4: the run of an RTO backoff (tick_rto_shape).
@[default_target] lean_lib TcpLayerTopTimersTickRtoShape

-- Phase 4: the RFC conditions of an RTO backoff (rto_te_cond, rto_r1_cond, timeout_step_ok).
@[default_target] lean_lib TcpLayerTopTimersTickRtoCond

-- Phase 4: the connection log with an RTO backoff is correct (rto_backoff_ok).
@[default_target] lean_lib TcpLayerTopTimersTickRtoOk

@[default_target] lean_lib TcpLayerTopHandshakeConnRstRows

@[default_target] lean_lib TcpLayerTopHandshakeConnRstSlots







@[default_target] lean_lib TcpLayerTopTimersTickReturnEnded

@[default_target] lean_lib TcpLayerTopTimersTickReturnEvents

@[default_target] lean_lib TcpLayerTopTimersTickReturnListenClose

@[default_target] lean_lib TcpLayerTopTimersTickReturnListenLog

@[default_target] lean_lib TcpLayerTopTimersTickReturnListenRel

@[default_target] lean_lib TcpLayerTopTimersTickReturnListenSlot

@[default_target] lean_lib TcpLayerTopTimersTickReturnListenStep

@[default_target] lean_lib TcpLayerTopTimersTickReturnReads

@[default_target] lean_lib TcpLayerTopTimersTickReturnRfc

@[default_target] lean_lib TcpLayerTopTimersTickReturnRows

@[default_target] lean_lib TcpLayerTopTimersTickReturnRun

@[default_target] lean_lib TcpLayerTopTimersTickReturnTwClose

@[default_target] lean_lib TcpLayerTopTimersTickReturnTwLog

@[default_target] lean_lib TcpLayerTopTimersTickReturnTwRel

@[default_target] lean_lib TcpLayerTopTimersTickReturnTwSlot

@[default_target] lean_lib TcpLayerTopTimersTickReturnTwStep

@[default_target] lean_lib TcpLayerTopTimersTickReturnOut

-- Phase 2 Data: TcpLayerTopDataGeneralEnvTrace.
@[default_target] lean_lib TcpLayerTopDataGeneralEnvTrace
-- Phase 2 Data: TcpLayerTopDataGeneralGoAckBounds.
@[default_target] lean_lib TcpLayerTopDataGeneralGoAckBounds
-- Phase 2 Data, B2 receive side: the text stage of a processed segment (RFC 9293 3.10.7.4 sixth and seventh checks).
@[default_target] lean_lib TcpLayerTopDataGeneralGoTextSpec
@[default_target] lean_lib TcpLayerTopDataGeneralGoTextOpen
@[default_target] lean_lib TcpLayerTopDataGeneralGoTextStay
@[default_target] lean_lib TcpLayerTopDataGeneralGoTextUrg
@[default_target] lean_lib TcpLayerTopDataGeneralGoTextRecv
@[default_target] lean_lib TcpLayerTopDataGeneralGoTextBounds
@[default_target] lean_lib TcpLayerTopDataGeneralGoTextZero
-- The states that take segment text (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2) and their facts by state.
@[default_target] lean_lib TcpLayerTopDataGeneralGoTakesText

-- The frame of the TCP invariant: RowMatchesInc field by field, what each reads.
@[default_target] lean_lib TcpLayerTopFrameFields
@[default_target] lean_lib TcpLayerTopFrameReads
@[default_target] lean_lib TcpLayerTopFrame
@[default_target] lean_lib TcpLayerTopRowReadsFrame
@[default_target] lean_lib TcpLayerTopHandshakeSynSentEstStep
@[default_target] lean_lib TcpLayerTopFrameEvents
-- The frame of the TCP invariant across a host step that changes one row slot.
@[default_target] lean_lib TcpLayerTopFrameHost
@[default_target] lean_lib TcpLayerTopFrameHostDue
@[default_target] lean_lib TcpLayerTopFrameHostDueClauses
-- The per-row clauses of SlotInv and RowsInv, kept by a step that keeps what they read.
@[default_target] lean_lib TcpLayerTopSlotRowFrame
-- The per-slot clauses of HostQueueInv, split into row reads and host reads.
@[default_target] lean_lib TcpLayerTopHostQueueFrame

-- Phase 2 Data: Conn::arrive_open's header-predicted branches (in-order data at SND.UNA,
-- and a pure ACK that advances SND.UNA) answer the reply and row of the general path.
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedSpec
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedOpen
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedRxw
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedRxwKeeps
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedWindow
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedAck
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedGeneral
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedOpenAck
@[default_target] lean_lib TcpLayerTopDataGeneralPredicted
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedFall
@[default_target] lean_lib TcpLayerTopDataGeneralPredictedStep

-- Phase 1 Handshake: the SYN-RECEIVED arrival obligation from the actual take, one arm per classifier outcome.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmListenBase
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmListen
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmListenTimes
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmListenRestore
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmOtherRx
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmOtherNonProc
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmOtherReset
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmOtherUntaken
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmRstItem
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmRstRoom
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvArmRst
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvDispatchProc
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvDispatchOutcome
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvEnv
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvAwaited
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvAwaitedAgree
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvDispatch
-- Two Agreed values that read a log the same (Same): every endpoint rule reads the same under both.
@[default_target] lean_lib TcpLayerTopAgreedSameBase
@[default_target] lean_lib TcpLayerTopAgreedSameEventCommon
@[default_target] lean_lib TcpLayerTopAgreedSameEventTrace
@[default_target] lean_lib TcpLayerTopAgreedSameUserCommon
@[default_target] lean_lib TcpLayerTopAgreedSameUserTimers
@[default_target] lean_lib TcpLayerTopAgreedSameUserRules
@[default_target] lean_lib TcpLayerTopAgreedSameRttFns
@[default_target] lean_lib TcpLayerTopAgreedSameRttRules
@[default_target] lean_lib TcpLayerTopAgreedSameCongFns
@[default_target] lean_lib TcpLayerTopAgreedSameCongRules
@[default_target] lean_lib TcpLayerTopAgreedSame
@[default_target] lean_lib TcpLayerTopAgreedSameOk
-- HostReads of a record whose last log is read under an Agreed that reads it the same.
@[default_target] lean_lib TcpLayerTopHandshakeHostReadsSwapSame
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingArm
-- SYN-RECEIVED: the host reads the crossing SYN,ACK under the Agreed it completes.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingLog
-- SYN-RECEIVED: the Agreed the crossing SYN,ACK completes, and the arrival's rules under it.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingAgreed
-- SYN-RECEIVED: the log after the crossing SYN,ACK, under the Agreed it completes.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingRowLog
-- SYN-RECEIVED: what crossing_syn_ack takes on a row marked Arrived.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingRowNative
-- SYN-RECEIVED: the match of the row the crossing SYN,ACK leaves.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingRowFields
-- SYN-RECEIVED: ProcRowOk of the row the crossing SYN,ACK leaves.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingRow
-- SYN-RECEIVED: ProcRowOk of the crossing arm's final row from the arm's premises.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingRowStep
-- SYN-RECEIVED: the crossing SYN,ACK keeps the ECN-Echo bit; ProcRowOk from the run.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingRowEce
-- SYN-RECEIVED: ProcRowOk of the crossing arm's final row with the ECN, Window Scale and awaited-row inputs read.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingRowArm
-- SYN-RECEIVED: SynRecvCrossingStepOk from the log and row halves and their named inputs.
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvCrossingStep
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvConnected
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvDue
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvProcGo
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoStep
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoTail
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoRow
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoTimers
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoFields
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoMatch
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoRtt
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvSynCheck
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoSyn
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoOpen
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoHost
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvGoRecords
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvUnsentRun
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvUnsentRfc
@[default_target] lean_lib TcpLayerTopDataGeneralGoRttInputs
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvUnsentEnv
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvUnsentClassify
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvUnsentArms
@[default_target] lean_lib TcpLayerTopHandshakeSynRecvUnsentRoute

-- Tcp::take's fused receive copy and checksum (lib.rs) against the general path.
@[default_target] lean_lib TcpLayerTopDataTakeFastRing
@[default_target] lean_lib TcpLayerTopDataTakeFastDecode
@[default_target] lean_lib TcpLayerTopDataTakeFastRow
@[default_target] lean_lib TcpLayerTopDataTakeFastHost
@[default_target] lean_lib TcpLayerTopDataTakeFast

-- The four phase instances and the intermediate assembly of tcp_meets_rfc.
@[default_target] lean_lib TcpLayerTopCloseTwFacts
@[default_target] lean_lib TcpLayerTopCloseArriveClosingDueSurvive
-- The crossing SYN offers of a CLOSING or FIN-WAIT-1 row with SND.UNA = ISS (unaIssCrossingOffers).
@[default_target] lean_lib TcpLayerTopCloseArriveUnaIssOffers
@[default_target] lean_lib TcpLayerTopCloseArriveDeferredControl
@[default_target] lean_lib TcpLayerTopCloseArrivePeerFin
@[default_target] lean_lib TcpLayerTopDataArriveDue
@[default_target] lean_lib TcpLayerTopDataArriveDueClose
@[default_target] lean_lib TcpLayerTopDataArriveDueKeep
@[default_target] lean_lib TcpLayerTopDataArriveStillDue
@[default_target] lean_lib TcpLayerTopTimersColdReset
@[default_target] lean_lib TcpLayerTopTimersOfferRow
@[default_target] lean_lib TcpLayerTopTimersOfferRowInputs
@[default_target] lean_lib TcpLayerTopHandshakeSynSentDue
@[default_target] lean_lib TcpLayerTopHandshakeSynSentCompose
@[default_target] lean_lib TcpLayerTopTimersRowEmit
@[default_target] lean_lib TcpLayerTopTimersRowEmitInputs
@[default_target] lean_lib TcpLayerTopPhases
@[default_target] lean_lib TcpLayerTopAssemblyDischarges
@[default_target] lean_lib TcpLayerTopChallengeWire

@[default_target]
lean_lib TcpLayerTopTimersTickRecordInputs

@[default_target] lean_lib TcpLayerTopTimersTickDeferredReceipt

@[default_target]
lean_lib TcpLayerTopDataArriveQuiet

@[default_target]
lean_lib TcpLayerTopDataArriveQuietInputs

@[default_target]
lean_lib TcpLayerTopTimersPrepareCompose

@[default_target] lean_lib TcpLayerTopTimersRowUnsent
@[default_target] lean_lib TcpLayerTopTimersTickResidual
@[default_target] lean_lib TcpLayerTopTimersIdleRestart

@[default_target] lean_lib TcpLayerTopDataCloseDueCompose

@[default_target]
lean_lib TcpLayerTopHandshakeArriveIcmpNoReduce

@[default_target]
lean_lib TcpLayerTopTimersTickHeldFuture

@[default_target]
lean_lib TcpLayerTopHandshakeSynSentDuePlus

-- The SYN-SENT arrival over the carried relation, the due tick's continuations the split's own.
@[default_target]
lean_lib TcpLayerTopHandshakeSynSentPlusJoin


@[default_target]
lean_lib TcpLayerTopCloseArrivePeerFinInputs

@[default_target]
lean_lib TcpLayerTopTimersRowUnsentCond


@[default_target]
lean_lib TcpLayerTopRowsInvPlusPrepare

@[default_target]
lean_lib TcpLayerTopTimersRowEmitResidual

@[default_target]
lean_lib TcpLayerTopCloseArriveDuePlus

@[default_target]
lean_lib TcpLayerTopDataArriveQuietResidual

-- The SACK entry on a same ACK: `cong_sync` of the processed row.
@[default_target] lean_lib TcpLayerTopDataGeneralGoSameAckEntry



-- The receive queue of a peer FIN segment on an open row (other_fin, ReceiveQueueOk).
@[default_target]
lean_lib TcpLayerTopCloseArrivePeerFinQueue

@[default_target]
lean_lib TcpLayerTopCloseArrivePeerFinResidual

@[default_target]
lean_lib TcpLayerTopDataGeneralGoAdvSackStep

@[default_target]
lean_lib TcpLayerTopHandshakeSynRecvDuePlus

@[default_target]
lean_lib TcpLayerTopTimersRowEmitActive

@[default_target]
lean_lib TcpLayerTopHandshakeSynRecvGoCong

@[default_target]
lean_lib TcpLayerTopHandshakeSynRecvGoReact

@[default_target]
lean_lib TcpLayerTopDataArriveDuePlus

@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveOpenData

@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveClosing

@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynSentSteps

@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynSent

@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecv

-- The carried arms of the matched SYN-RECEIVED arrival.
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvArms

-- Route 4 (unsent, due, R2) of the carried SYN-RECEIVED arrival.
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2

-- The carried unsent SYN-RECEIVED arrival (routes 5 and 7 of the Join module).
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet

-- Route 8 of the carried SYN-RECEIVED arrival (idle / user-timeout close).
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvDueIdle

-- The carried SYN-RECEIVED arrival after an R2 give-up tick.
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvDueR2

-- Route 10 of the carried SYN-RECEIVED arrival (R2, passive return to LISTEN).
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvDueR2Listen

-- Route 14 of the carried SYN-RECEIVED arrival (SYN,ACK sent, quiet).
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet

-- SCAFFOLD (rebuild/scaffold-synrecv-records only): the carried SYN-RECEIVED arrival.
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff

-- Route 15 of the carried SYN-RECEIVED arrival (crossing SYN,ACK), part 1: the row records.
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvSentCrossing

-- The processed SYN-RECEIVED row's records (route 1).
@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvRowRecords

@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveSynRecvJoin

@[default_target]
lean_lib TcpLayerTopRowsInvPlusArriveMatched
