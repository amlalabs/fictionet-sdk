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

-- Phase 4: row planning totality, ACK non-emptiness, and Takes.pull facts.
@[default_target] lean_lib TcpLayerTopTimersPlan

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

-- Phase 4: RTO R2-close & 1-5 step backoff-burst RFC proofs.
@[default_target] lean_lib TcpLayerTopTimersRtoRfc

-- Phase 4: shared infrastructure for tick_row_rel_step (Own lists, upsertReport, HostReads snoc/reincarnate, R2/idle/ECN bridges).
@[default_target] lean_lib TcpLayerTopTimersTickShared

-- Phase 4: HostReads step for an R2 timeout in SYN-RECEIVED while another record listens (no return to LISTEN).
@[default_target] lean_lib TcpLayerTopTimersTickListen

-- Phase 4: pure-RFC bridges for tick_row_rel_step (R1/R2 prefix, idleUtAtFar, ECN hold clear).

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
