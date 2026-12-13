import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase TcpLayerTopDataHostBurst
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reaction_reactEntry)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest tailEs burstEs_append
  reactions_at toHostLog_advRest validTraceUntimed_snoc_process_open_compatible procOut_of_adv
  CrossingAckCompatible)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataProcBurst (optEntry optCwnd)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Reads

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # The processed row of a SYN-RECEIVED arrival past the ACK check (`TcpLayerTopHandshakeSynRecvGoStep`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing with
the variables below set to: SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ, SND.WL2 <-
SEG.ACK". The processing continues as for ESTABLISHED: the rest of the ACK
check (`accept_ack` on the row `synAckedRow` makes, which answers `Go`,
`TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go`), the URG, text and
FIN checks.

The log step is read on the SYN-RECEIVED log: the record's log `p` with the
received segment appended, its own reactions (RTT sample, urgent report,
congestion step, window cut) and the reactions after them. The ESTABLISHED
machinery is stated for any open row, and the parts of it that read the row
read only that the log is past its start and not in TIME-WAIT, which
SYN-RECEIVED has (`SynRecvEnv.phase`, `SynRecvEnv.time_wait`):

* `go_trace_synRecv`, `go_reads_synRecv`:
  `TcpLayerTopDataGeneralGoAdvReact.go_slice_trace_open` and
  `go_slice_reads_open` on the SYN-RECEIVED log.
* A segment without <SYN>: a `handle_ece` cut comes in a window not yet
  reduced (RFC 3168 section 6.1.2), with SND.UNA = ISS
  (`TcpLayerTopReducedWindowCut.cut_not_reduced_of_una_iss`).
  The receive's own reactions are as the run makes them (no reaction after
  them: `rs = []`): its RTT sample, the first congestion record (the processed
  row's congestion state) and `cwndReduced` exactly on a cut; the processed
  row's `ProcRowOk` is
  `TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_procRowOk`, its open fields
  `TcpLayerTopHandshakeSynRecvGoOpen.synRecv_go_open_fields` (the CE bit the
  run honors is the segment's when ECN is on:
  `TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_run`). The decision queues the positions the
  processed row holds and the FIN it keeps, whose `ReceiveQueueOk` is
  `TcpLayerTopHandshakeSynRecvGoHost.synRecv_go_queue`; its RTT sample is the
  run's, `sampOf`, whose witness is
  `TcpLayerTopDataGeneralGoRttInputs.synRecv_rtt_inputs`; its urgent report is
  the run's, `urgentReport`.
  The ACK deadlines of the old log are
  `TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines`; the host-step clauses
  (generation, ends, not CLOSED or LISTEN, clock, deferred bit, negative
  advice) and the processed row's report clauses are
  `TcpLayerTopHandshakeSynRecvGoHost.synRecv_go_host`, and the urgent report
  against the log is `TcpLayerTopDataGeneralGo.go_urgent_report_log` (the ACK
  acknowledges our SYN, so the log with the arrival is established:
  `TcpLayerTopDataGeneralGoRttInputs.advancing_post_una`), for any segment past
  the ACK check, with or without <FIN>.
* `SynRecvGoStepSyn`: the case of a segment with <SYN> (an old SYN below
  RCV.NXT whose text is in the window, which RFC 9293 section 3.10.7.4 fourth
  check leaves to the ACK processing when it is not in the window), named.
* `synRecvGoStep_of`: `SynRecvGoStep` from `SynRecvGoStepSyn`. `RecvOk` of the decision
  is proved (`TcpLayerTopHandshakeSynRecvDispatchProc.recvOk_go_sr`), the
  host reads the log step (`go_reads_synRecv`), and `ProcOut` follows by the
  state-generic `TcpLayerTopDataGeneralGoAdvReact.procOut_of_adv` on the row
  after its clock step. The receive's own reactions meet `AdvReactionOk`
  (`TcpLayerTopHandshakeSynRecvGoReact.synRecv_adv_reaction`, with the ACK
  stage's congestion state `TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native`).
-/

/-! ## The log step on the SYN-RECEIVED log -/

/-- `go_slice_trace_open` on the SYN-RECEIVED log (`SynRecvEnv`): the received
segment and the receive's own reactions meet the endpoint rules and leave no
pending obligation. -/
theorem go_trace_synRecv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    (env : SynRecvEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb deviceMtu key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hreact : AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) x m optRtt
      optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt)) :
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  have hV := validTraceUntimed_snoc_process_open_compatible htr.2.2.2.2.1
    hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hla env.time_wait hports rfl
    (fun last hl => TcpLayerTopHandshakeReclaim.entry_time_le_of_proj htime last
      (List.mem_of_getLast? hl)) hsyn hcompat hrecv
  obtain ⟨hca_rx, hloss5, hrtt_ok, hcong_ok, hcwnd_ok, hrep_new, hrtt_new⟩ := hreact
  have hburst := TcpLayerTopDataProcBurst.proc_rx_react_burst_ok (optRtt := optRtt)
    (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
    htr hm.no_pending_obl hact hsyn (fun waiting => by
      have h : timeWait inc.agreed inc.proto = true := waiting
      rw [env.time_wait] at h
      cases h) hchallenge hm.not_ended htime hV hlocal hret hm.no_abort_call
    (fun h => by
      have h2 : phase inc.agreed inc.proto = .start := h
      rw [env.phase] at h2; cases h2)
    hca_rx hloss5 hrtt_ok hurg_ok hcong_ok hcwnd_ok hurg_new hrep_new hrtt_new
  simpa only [burstEs, List.append_assoc] using hburst

#print axioms go_trace_synRecv

/-- `go_slice_reads_open` on the SYN-RECEIVED log: the host reads the receive,
its own reactions, the urgent report and the reactions `rs`. -/
theorem go_reads_synRecv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (env : SynRecvEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb deviceMtu key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hreact : AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) x m optRtt
      optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep deviceMtu rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
      rs) :
    HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs nm
        (init ++ [procInc inc (Entry.received x m :: (burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs))])) (tcpCookieTags cookieKey) := by
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem
  have htr' := go_trace_synRecv rb key net lwB lwE env hm hcompat hla htr hrecv hact hsyn hchallenge
    hurg_ok hurg_new hports htime hlocal hret hreact
  obtain ⟨hT, -⟩ := hstep htr'.1 htr'.2
  have hsplit : entries inc.log ++ Entry.received x m ::
      (burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs) =
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed) ++
        rs := by simp
  rw [← hsplit] at hT
  have hreacts := reactions_at x.t optRtt optCong emitCwndRed rs hrs
  have hes : ∀ e ∈ burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs,
      TcpLayerTopDataGeneralGoReads.ReactEntry e ∧ e.time = x.t := by
    intro e he
    rw [burstEs_append] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · have h := hreacts e (List.mem_append_left _ he)
        exact ⟨reaction_reactEntry h.1, h.2⟩
      · cases optUrg with
        | none => simp [optEntry] at he
        | some n =>
          simp only [optEntry, List.mem_singleton] at he
          subst e
          exact ⟨Or.inr (Or.inl ⟨x.t, .urgent n, rfl⟩), rfl⟩
    · have h := hreacts e (List.mem_append_right _ he)
      exact ⟨reaction_reactEntry h.1, h.2⟩
  exact TcpLayerTopDataGeneralGoReads.hostReads_proc_burst
    (rest := advRest nm x.t optRtt optUrg optCong emitCwndRed rs)
    (es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs) hR
    hm.in_names hcs hm.not_ended (by rw [env.phase]; intro hh; cases hh) htimeH hact
    hes (toHostLog_advRest nm x.t optRtt optUrg optCong emitCwndRed rs) hfits hdispatch complete
    (fun n hn => by rw [hnet] at hn; obtain rfl := Option.some.inj hn; exact hT)

#print axioms go_reads_synRecv

/-- No endpoint obligation is pending after the processed SYN-RECEIVED arrival, its
own reactions and the reactions `rs` after them: `go_trace_synRecv`, then the
reactions' `ReactionStep`. This is the `hnpo` premise of
`TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_procRowOk` (`no_pending_obl`). -/
theorem go_no_pending_synRecv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (env : SynRecvEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb deviceMtu key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hreact : AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) x m optRtt
      optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt))
    (hstep : ReactionStep deviceMtu rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
      rs) :
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m ::
        (burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs)) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  have htr' := go_trace_synRecv rb key net lwB lwE env hm hcompat hla htr hrecv hact hsyn hchallenge
    hurg_ok hurg_new hports htime hlocal hret hreact
  obtain ⟨-, hN⟩ := hstep htr'.1 htr'.2
  have hsplit : entries inc.log ++ Entry.received x m ::
      (burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs) =
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed) ++
        rs := by simp
  rw [hsplit]
  exact hN

#print axioms go_no_pending_synRecv

end Reads

/-- `SynRecvGoStep` for a segment with <SYN> (see the module comment). -/
def SynRecvGoStepSyn (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' twOffers : Bool},
    SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    NotBeforeInv deviceMtu mem laws s cs l →
    DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    segIn.facts.ce = ce →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false) →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce twOffers =
        ok (reply, c') →
    -- The run as the classifier read it: `arrive_open_general_with` with the decoded SACK
    -- blocks and the CE bit it honors (`arrive_open_with_synReceived_spec`).
    (ce' = true → ce = true) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c') →
    -- `Outcome.process` on the row after its clock step.
    (rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs) →
    (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    (∀ ceHon q samp,
      ActionOk (netSwap (netOf net)) (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp)) →
    (∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = sg.window.val * 2 ^ row.agreed.send_shift.val ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      step = .Go) →
    reply = .None →
    seg.header.flags.syn = true →
    ∃ (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (rest : List (CallsEv Msg))
      (inc' : Inc Msg) (urg : Option Nat),
      ProcOut mem laws config key cookieKey deviceMtu
        ({ ({ s2 with rows := back2 (some c') } : Tcp M Bf Rn Rw Ow) with
          reports_owed := c'.reports.pending || s2.reports_owed })
        cs l ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ row c' init inc
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp) segIn.ip rest inc' urg

end TcpLayerTopHandshakeSynRecvGoStep
