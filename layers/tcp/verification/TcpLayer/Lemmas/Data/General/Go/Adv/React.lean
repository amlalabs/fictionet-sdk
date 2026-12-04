import TcpLayer.Lemmas.Data.General.Go.React
import TcpLayer.Lemmas.Data.General.Go.Adv.Row
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.ValidTrace
import TcpLayer.Lemmas.Data.General.Go.Host.Take
/-! # The advancing ACK's processed arrival with its reaction entries (`TcpLayerTopDataGeneralGoAdvReact`)

`TcpLayerTopDataGeneralGoReact.goStep_slice_react` gives `GoStep`'s
conclusion on the ESTABLISHED, accepted, pre-FIN slice whose SEG.ACK is
SND.UNA (`hak`): there the arrival acknowledges nothing new, so the receive
owes no RTT sample, no congestion step and no loss reaction, and its log
step is proved without them (`go_slice_trace_urgent`).

This module states the same step for an ACK that may advance SND.UNA. An
advancing ACK owes the RFC reactions of the receive itself: an RTT sample
for a once-sent segment it newly acknowledges (RFC 6298 section 3), the
congestion step of the new ACK (RFC 5681 section 3.1, RFC 6582, RFC 8312),
and a `cwndReduced` when it cuts the window (RFC 3168 section 6.1.2). The
record's new last log is

  `procInc inc (.received x m :: es)`,
  `es = rtt? ++ urgent? ++ congestion? ++ cwndReduced? ++ rs`

in the order `TcpLayerTopDataProcBurst.proc_rx_react_burst_ok` checks them,
with `rs` any further reactions justified after them (`ReactionStep`). The
host's events after `procEv` are one `reactCall` per reaction and the urgent
report's `queueReport`, in the same order.

* `AdvReactionOk`: the RFC justifications of the receive's own reactions,
  each as `proc_rx_react_burst_ok` states it (the congestion avoidance and
  post-repair growth budgets of the newly acknowledged sends, the RTT witness, the
  congestion step, the window cut, and the obligations the new ACK opens:
  repair, RTT sample).
* `go_slice_trace_adv`: the endpoint rules and no pending obligation after
  the receive and those reactions, from the slice's row (as
  `go_slice_trace_urgent`, without `hak`).
* `go_slice_reads_adv`, `goStep_adv_react_reads`, `goStep_adv_react`: the
  host reads the receive and every reaction, and `ProcOut` holds given the
  processed row's `ProcRowOk`.
* `goStep_adv`: `goStep_adv_react` joined with
  `TcpLayerTopDataGeneralGoAdvRow.goStep_adv_procRowOk`. The record's log step
  gives `no_pending_obl` and `pending_report_pullable`; the receive's RTT
  sample is the run's own (`w_rtt_native`), which gives `karn_sync`,
  `rto_sync`, `retrans_timer_ge_lastSend` and the estimator containment
  after the step. What stays open is named there: `w_rto_hold`,
  `w_karn_covered`, `w_rtt_contained`, `hrs_rtt`, and the fields of the processed row's match
  that `goStep_adv_procRowOk` does not prove.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvReact

open TcpLayerTopDataGeneralGo TcpLayerTopDataGeneralGoReact
open TcpLayerTopDataGeneralGoReads (reactTag)

/-! ## The receive's own reactions -/

/-- The reaction entries of the receive itself, in the order
`proc_rx_react_burst_ok` appends them: the RTT sample, the urgent report, the
congestion step and the window cut. -/
def burstEs (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) : List (Entry Msg) :=
  optEntry optRtt (Entry.rtt t) ++ optEntry optUrg (fun n => Entry.report t (.urgent n)) ++
    optEntry optCong (Entry.congestion t) ++ optCwnd emitCwndRed t

/-- The RFC justifications of the reactions a processed arrival `x` owes after
the log `tr`, exactly as `proc_rx_react_burst_ok` takes them: the
congestion-avoidance and post-repair growth budgets of each send the ACK newly
acknowledges, the RTT witness, the congestion step, the window cut, and the
obligations the ACK opens (a repair's congestion step, and for a once-sent
segment an RTT sample since its send or in this reaction). -/
def AdvReactionOk {Message : Type} (lcfg : LocalConfig) (net : Network) (a : Agreed)
    (tr : List (Entry Message))
    (x : Rx) (m : RecvMore)
    (optRtt optUrg : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool) : Prop :=
  (∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1)) ∧
  (∀ i s n rx0 m0, i < tr.length → tr[i]? = some (.received rx0 m0) →
    repairs a (tr.take i) rx0 = true →
    ∀ i', i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
    streamSend a (proj (tr.take i')) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range tr.length).filter (fun k => decide (i' < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc => if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i' (tr.length - 1)) ∧
  (∀ r, optRtt = some r → ReceiveRttWitness a tr x r) ∧
  (∀ c, optCong = some c →
    let tr3 : List (Entry Message) := tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
    CongestionRecordOk lcfg net a tr3 c ∧
    (∀ i j s n x0 m0, i < j → j < tr3.length → tr3[i]? = some (.sent s n) →
      tr3[j]? = some (.received x0 m0) →
      reactionEnd tr3 j = tr3.length →
      streamSend a (proj (tr3.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
      (((List.range (tr3.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr3.length))).map fun k =>
        match (tr3 ++ [Entry.congestion x.t c])[k]?,
          congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧
             caGrowth a ((tr3 ++ [Entry.congestion x.t c]).take k) = true then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i tr3.length) ∧
    (∀ i x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) →
      repairs a (tr3.take i) x0 = true →
      reactionEnd tr3 i < tr3.length →
      cubicOn tr3 = false →
      (∀ j, i < j → j < tr3.length → ∀ e', tr3[j]? = some e' →
        (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True)) →
      ∀ pc, congestionNow tr3 = some pc → c.cwnd ≤ pc.cwnd + c.smss) ∧
    (∀ i j s n x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) →
      repairs a (tr3.take i) x0 = true →
      ∀ i', i < i' → i' < j → j < tr3.length → tr3[i']? = some (.sent s n) →
      streamSend a (proj (tr3.take i')) s.seg = true →
      ∀ x' m', tr3[j]? = some (.received x' m') →
      reactionEnd tr3 j = tr3.length →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
      (∀ k, i < k → k < tr3.length → ∀ e', tr3[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd tr3 i ≤ k →
             ∀ pc', congestionNow (tr3.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range (tr3.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr3.length))).map fun k =>
        match (tr3 ++ [Entry.congestion x.t c])[k]?,
          congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i' tr3.length)) ∧
  (emitCwndRed = true →
    let p1 := proj tr ++ [Event.received x]
    ended p1 = false ∧ awaitingRstClose p1 = false ∧ pendingAbort a p1 = false ∧
    (lastAck a p1 = true → ourFinAcked a p1 = false) ∧
    ((∃ c pc, optCong = some c ∧ congestionNow tr = some pc ∧ c.cwnd < pc.cwnd ∧
        isRecoveryDeflation a (tr ++ Entry.received x m ::
          (optEntry optRtt (Entry.rtt x.t) ++
            optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) = false) ∨
     (x.seg.header.flags.ece = true ∧ ecnMayMark (proj tr) = true ∧
       reducedThisWindow a tr = false))) ∧
  (repairs a tr x = true → ∃ c, optCong = some c ∧ c.cwnd ≤ c.ssthresh) ∧
  (∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
    (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨ ∃ r, optRtt = some r)

section SliceTrace

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem entry_time_le_proj {tr : List (Entry Msg)} {t : Nat}
    (ht : ∀ e ∈ tr, e.time ≤ t) : ∀ ev ∈ proj tr, ev.time ≤ t :=
  TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht


/-- The log step of a processed arrival on an open row: the record's log
`p` with the received segment appended stays a valid trace when the
connection has not ended, is not awaiting an RST close or an abort, is not
in TIME-WAIT, and is in LAST-ACK only before our FIN is acknowledged (RFC
9293 §3.10.7.4, LAST-ACK STATE: once "our FIN is now acknowledged" the next
event is the close). `TcpLayerTopDataProcRecvOk.validTraceUntimed_snoc_process_open`
is the case `lastAck a p = false`. -/
theorem validTraceUntimed_snoc_process_open_lastAck {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hla : lastAck a p = true → ourFinAcked a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hno_syn : x.seg.header.flags.syn = false)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) :=
  validTraceUntimed_snoc_process_open_compatible hvalid hend hnar hnpa hla hntw hports hcap_none
    htime hno_syn (crossingAckCompatible_of_settled hsettled) hrecv

#print axioms validTraceUntimed_snoc_process_open_lastAck

/-- The log step of a processed arrival with its reactions, from what it
reads of the old log: not in TIME-WAIT, past the start, the next ACK
compatible with crossed SYN negotiation, in LAST-ACK only before our FIN is
acknowledged (`hla`). Any state that processes the segment's ACK takes it:
ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING, LAST-ACK and
SYN-RECEIVED (RFC 9293 §3.10.7.4). -/
theorem go_slice_trace_proc (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    (hntw : timeWait inc.agreed inc.proto = false)
    (hnstart : phase inc.agreed inc.proto ≠ .start)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed) :
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened := by
  have hV := validTraceUntimed_snoc_process_open_compatible htr.2.2.2.2.1
    hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hla hntw hports rfl
    (fun last hl => entry_time_le_proj htime last (List.mem_of_getLast? hl)) hsyn hcompat hrecv
  obtain ⟨hca_rx, hloss5, hrtt_ok, hcong_ok, hcwnd_ok, hrep_new, hrtt_new⟩ := hreact
  have hburst := TcpLayerTopDataProcBurst.proc_rx_react_burst_ok (optRtt := optRtt)
    (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
    htr hm.no_pending_obl hact hsyn (fun waiting => by
      have h : timeWait inc.agreed inc.proto = true := waiting
      rw [hntw] at h
      cases h) hchallenge hm.not_ended htime hV hlocal hret hm.no_abort_call
    (fun h => absurd (show phase inc.agreed inc.proto = .start from h) hnstart)
    hca_rx hloss5 hrtt_ok hurg_ok hcong_ok hcwnd_ok hurg_new hrep_new hrtt_new
  simpa only [burstEs, List.append_assoc] using hburst

#print axioms go_slice_trace_proc

/-- `go_slice_trace_adv` on any open row (`OpenEnv`) whose next ACK is compatible with crossed SYN negotiation and which
is in LAST-ACK only before our FIN is acknowledged (`hla`): ESTABLISHED,
FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING and LAST-ACK alike (RFC 9293
§3.10.7.4: "In addition to the processing for the ESTABLISHED state"). -/
theorem go_slice_trace_open_compatible (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed) :
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened :=
  go_slice_trace_proc rb key net lwB lwE (x := x) (m := m)
    (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
    env.time_wait (by rw [env.phase]; intro h; cases h) hm hcompat hla htr hrecv hact hsyn hchallenge
    hurg_ok hurg_new hports htime hlocal hret hreact

#print axioms go_slice_trace_open_compatible

/-- The open-row trace proof when any crossing options have already settled. -/
abbrev go_slice_trace_open (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) :=
  go_slice_trace_open_compatible rb key net lwB lwE (x := x) (m := m)
    (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
    env hm (crossingAckCompatible_of_settled hsettled)

#print axioms go_slice_trace_open

/-- `go_slice_trace_urgent` for an ACK that may advance SND.UNA: the actual
receive, the optional urgent report and the receive's own reactions meet the
endpoint rules and leave no pending obligation, given the reactions' RFC
justifications (`AdvReactionOk`). The receive's own rules (the rest of
`proc_rx_react_burst_ok`'s premises) come from the slice's row. -/
theorem go_slice_trace_adv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed) :
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro hh; cases hh
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true :=
    (hm.agreed_sync hft hnss).2.2.2.2.2 hestL
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hm.state_sync hft).2.2.1
    rw [hest] at h; exact h
  exact go_slice_trace_open rb key net lwB lwE env hm hsettled
    (fun h => by rw [hnla] at h; cases h) htr hrecv hact hsyn hchallenge hurg_ok hurg_new hports
    htime hlocal hret hreact

#print axioms go_slice_trace_adv

end SliceTrace

/-! ## The host's reading of the receive and its reactions -/

section SliceReads

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoLog (procInc)

/-- The reactions of the receive after its urgent report: the congestion step,
the window cut and the further reactions `rs`. -/
def tailEs (t : Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (rs : List (Entry Msg)) : List (Entry Msg) :=
  optEntry optCong (Entry.congestion t) ++ optCwnd emitCwndRed t ++ rs

/-- The host events after `procEv` of the receive's reactions and the urgent
report, in the log's order. -/
def advRest (nm t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) : List (CallsEv Msg) :=
  (optEntry optRtt (Entry.rtt t)).map (reactCall nm) ++
    (match optUrg with
     | none => []
     | some n => [.queueReport nm t (.urgent n)]) ++
    (tailEs t optCong emitCwndRed rs).map (reactCall nm)

/-- The burst of an advancing arrival after its segment, and its reactions:
reaction entries. -/
theorem burstEs_reactEntry (t : Nat) (optRtt optUrg : Option Nat)
    (optCong : Option CongestionVars) (emitCwndRed : Bool) {rs : List (Entry Msg)}
    (h : ∀ e ∈ rs, Reaction e) :
    ∀ e ∈ burstEs t optRtt optUrg optCong emitCwndRed ++ rs,
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  simp only [burstEs, List.mem_append] at he
  rcases he with (((he | he) | he) | he) | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r => exact Or.inl ⟨t, r, List.mem_singleton.mp he⟩
  · exact TcpLayerTopDataGeneralGo.reactEntry_optUrgent optUrg t e he
  · cases optCong with
    | none => simp [optEntry] at he
    | some cg => exact Or.inr (Or.inr (Or.inl ⟨t, cg, List.mem_singleton.mp he⟩))
  · cases emitCwndRed with
    | false => simp [optCwnd] at he
    | true => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, List.mem_singleton.mp he⟩)))
  · exact reaction_ackObs (h e he)

theorem burstEs_append (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) :
    burstEs t optRtt optUrg optCong emitCwndRed ++ rs =
      optEntry optRtt (Entry.rtt t) ++ optEntry optUrg (fun n => Entry.report t (.urgent n)) ++
        tailEs t optCong emitCwndRed rs := by
  simp [burstEs, tailEs, List.append_assoc]

/-- The RTT sample, the congestion step, the window cut and the reactions `rs`
are reactions at `t`. -/
theorem reactions_at (t : Nat) (optRtt : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = t) :
    ∀ e ∈ optEntry optRtt (Entry.rtt t) ++ tailEs t optCong emitCwndRed rs,
      Reaction e ∧ e.time = t := by
  intro e he
  simp only [tailEs, List.mem_append] at he
  rcases he with he | (he | he) | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r =>
      simp only [optEntry, List.mem_singleton] at he
      subst he
      exact ⟨Or.inl ⟨t, r, rfl⟩, rfl⟩
  · cases optCong with
    | none => simp [optEntry] at he
    | some cv =>
      simp only [optEntry, List.mem_singleton] at he
      subst he
      exact ⟨Or.inr (Or.inl ⟨t, cv, rfl⟩), rfl⟩
  · cases emitCwndRed with
    | false => simp [optCwnd] at he
    | true =>
      simp only [optCwnd, ite_true, List.mem_singleton] at he
      subst he
      exact ⟨Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)), rfl⟩
  · exact hrs e he

/-- The protocol events of the receive's reactions and the urgent report are
those of the reactions. -/
theorem proj_adv (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) :
    proj (burstEs t optRtt optUrg optCong emitCwndRed ++ rs) =
      proj (optEntry optRtt (Entry.rtt t) ++ tailEs t optCong emitCwndRed rs) := by
  rw [burstEs_append, TcpProtoSpec.SendStream.proj_append, TcpProtoSpec.SendStream.proj_append,
    urgent_proj, TcpProtoSpec.SendStream.proj_append]
  simp

/-- The host events of `advRest` are the record events of the reaction entries. -/
theorem toHostLog_advRest (nm t : Nat) (optRtt optUrg : Option Nat)
    (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)) :
    toHostLog (advRest nm t optRtt optUrg optCong emitCwndRed rs) =
      (burstEs t optRtt optUrg optCong emitCwndRed ++ rs).map
        fun e => HostEv.conn nm (reactTag e) := by
  unfold advRest
  rw [burstEs_append, toHostLog_append, toHostLog_append, toHostLog_reactCalls,
    toHostLog_reactCalls, List.map_append, List.map_append]
  congr 2
  cases optUrg <;> simp [optEntry, toHostLog, reactTag]

/-- The host's reading of a processed arrival with its reactions, from what
it reads of the old log (not in TIME-WAIT, past the start; see
`go_slice_trace_proc`): any state that processes the segment's ACK takes it. -/
theorem go_slice_reads_proc (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (hntw : timeWait inc.agreed inc.proto = false)
    (hnstart : phase inc.agreed inc.proto ≠ .start)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
      rs) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened := by
  dsimp only
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem
  have htr' := go_slice_trace_proc rb key net lwB lwE hntw hnstart hm hcompat hla htr hrecv hact hsyn hchallenge
    hurg_ok hurg_new hports htime hlocal hret hreact
  obtain ⟨hT, hN⟩ := hstep htr'.1 htr'.2
  have hsplit : entries inc.log ++ Entry.received x m ::
      (burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs) =
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed) ++
        rs := by simp
  rw [← hsplit] at hT hN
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
  have hrest := toHostLog_advRest nm x.t optRtt optUrg optCong emitCwndRed rs
  have h := TcpLayerTopDataGeneralGoReads.hostReads_proc_burst
    (rest := advRest nm x.t optRtt optUrg optCong emitCwndRed rs)
    (es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs) hR
    hm.in_names hcs hm.not_ended hnstart htimeH hact
    hes hrest hfits hdispatch
    (fun n hn => by rw [hnet] at hn; obtain rfl := Option.some.inj hn; exact hT)
  exact ⟨h, hN⟩

#print axioms go_slice_reads_proc

/-- `go_slice_reads_adv` on any open row with crossing ACK compatibility. -/
theorem go_slice_reads_open_compatible (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
      rs) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened :=
  go_slice_reads_proc rb key net lwB lwE (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg)
    (optCong := optCong) (emitCwndRed := emitCwndRed) (rs := rs)
    hR hcs env.time_wait (by rw [env.phase]; intro hh; cases hh) hm hcompat hla hnet hrecv hact
    hsyn hchallenge hurg_ok hurg_new hports htimeH hlocal hret hfits hdispatch hreact hrs hstep

#print axioms go_slice_reads_open_compatible

/-- Host readback when any crossing options have already settled. -/
abbrev go_slice_reads_open (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) :=
  go_slice_reads_open_compatible rb key net lwB lwE (x := x) (m := m) (rs := rs)
    (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
    hR hcs env hm (crossingAckCompatible_of_settled hsettled)

#print axioms go_slice_reads_open

/-- `go_slice_reads_react` for an ACK that may advance SND.UNA: the host reads
the receive, its own reactions, the urgent report and the reactions `rs`, the
record's last log becoming
`procInc inc (.received x m :: (burstEs .. ++ rs))`, given the RFC
justifications of the receive's reactions (`hreact`) and that `rs` is
justified after them (`hstep`). -/
theorem go_slice_reads_adv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established ∨ c.state = .FinWait1) (hiu : c.send.iss.val < c.send.una.val)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
      rs) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened := by
  have hft : HasFourTuple c.state := by rcases hest with h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hest with h | h <;> rw [h] <;> intro hh <;> cases hh
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hm.state_sync hft).2.2.1
    rcases hest with he | he <;> rw [he] at h <;> exact h
  exact go_slice_reads_open rb key net lwB lwE hR hcs env hm
    ((hm.agreed_sync hft hnss).2.2.2.2.2 hestL) (fun h => by rw [hnla] at h; cases h) hnet hrecv
    hact hsyn hchallenge hurg_ok hurg_new hports htimeH hlocal hret hfits hdispatch hreact hrs hstep

#print axioms go_slice_reads_adv

end SliceReads

section SliceOut

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- `goStep_slice_react_reads` for an ACK that may advance SND.UNA (no
`hak`): the record's new last log is
`procInc inc (.received x m :: (burstEs .. ++ rs))` and the host's events
after `procEv` are `advRest`. `hreact`: the RFC justifications of the
receive's own reactions (`optRtt`, `optCong`, `emitCwndRed`); `hrs`: each
entry of `rs` is a reaction at the call's clock; `hstep`: `rs` is justified
after the receive's own reactions. -/
theorem goStep_adv_react_reads {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    -- the receive's own reactions and their RFC justifications
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m optRtt optUrg optCong
        emitCwndRed)
    -- further reactions after them
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs)
    -- the row's `ShiftOff` (`RowReads.shift_off`): settles a crossed handshake at SND.UNA = ISS
    (hoff : TcpLayerTopRowReads.ShiftOff c) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs;
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs;
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l') (Function.update cs (slotRecordId at_ c) (init ++ [inc'])) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (optUrg = none → c'.reports = c.reports ∧
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c c' n) ∧
      RxUrgentAt c' inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) ∧
      TcpLayerTopDataGeneralGo.TextStageFrame (bufLaw laws) (runsLaw laws) c5 c6 ∧
      c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hnss : c.state ≠ .SynSent := hest.ne_synSent
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun
      hest.takesText hest.kept
      hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  have hframe := TcpLayerTopDataGeneralGo.tail_any_frame hcl hncl
  have hearly : c'.early = c6.early := by rw [hframe]
  have hkept : keptPeerFin c' = keptPeerFin c6 := by rw [hframe]; rfl
  refine ⟨c5, c6, h6, hk, hearly, hkept, ?_⟩
  intro x optUrg es rest inc' l'
  let t := (tcpHostForm config.receive_bytes key).clock l now
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  obtain ⟨hurg_ok, hurg_new, hnone, hsome, hur, hlo, hsignal⟩ :=
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) env hmatch0 hest.takesText hrfin hk
      hx.2.2.2.2.2.2.1 hseg hurgp rfl (TcpLayerTopDataGeneralGoTextOpen.phase_after_of_takesText hmatch0 hest.takesText env.peer_syn x) rfl (fun _ => hframe)
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  -- the crossed handshake's options: settled on an established log; at SND.UNA = ISS read off
  -- the row (`crossing_settlement_options`)
  have hcompat : CrossingAckCompatible inc.agreed inc.proto x := by
    intro hcross hunset _
    by_cases hiu : c.send.iss.val < c.send.una.val
    · have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
      have hset := (hmatch0.agreed_sync hft hnss).2.2.2.2.2 hestL hcross
      rw [hset] at hunset; cases hunset
    · exact crossing_settlement_options hRows hslot hft hnss hmatch0 (hmatch0.crossing_offers hft)
        (hoff hft hnss) hcross hunset
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hmatch0.state_sync hft).2.2.1
    rcases hest.1 with he | he <;> rw [he] at h <;> exact h
  obtain ⟨hreads, hnp⟩ := go_slice_reads_open_compatible config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hcs_nm env hmatch0 hcompat
    (fun h => by rw [hnla] at h; cases h)
    hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new (hports _) htimeH hlocal hret hfits hdispatch
    (hreact _ optUrg) hrs (hstep _ optUrg)
  refine ⟨hrecvx, hreads, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2.2.2, hframe⟩
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact hnp

#print axioms goStep_adv_react_reads

/-- **An advancing ACK's settle** (RFC 6298 section 3, `sample_karn`): with Timestamps off,
an active marker the run clears was covered by the ACK (`w_karn_covered`), so the run took
Karn's sample, the receive's own RTT entry (`w_rtt_native`); the timed send is in the old log
(`karn_sync`), so it was sent no later than the row's clock. -/
theorem adv_settle {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {ack : U64} {optRtt : Option Nat}
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hstamps : c'.agreed.stamps = c.agreed.stamps)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (w_karn_covered : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    (w_rtt_native : ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val) :
    c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      ∃ r, optRtt = some r := by
  intro hoff hcl hact_k
  have hcov := w_karn_covered hoff hcl hact_k
  have hoffc : c.agreed.stamps = .Off := by rw [← hstamps]; exact hoff
  obtain ⟨-, -, i, s0, n0, -, hent, hst, -⟩ := (hmatch0.karn_sync hft).1 hact_k
  have hsent : c.karn.sent_at.val ≤ c.now.val := by
    rw [← hst]; exact htime _ (List.mem_of_getElem? hent)
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  have hsome := w_rtt_native tv htv
  simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hact_k, hcov, hsent, and_self,
    ↓reduceIte, Option.map_some] at hsome
  exact ⟨_, hsome⟩

/-- The host-step clauses of `ProcOut` for a processed arrival `x` at the row's
clock with the receive's own reactions and the reactions `rs` (the record's
new last log `procInc inc (.received x m :: (burstEs .. ++ rs))`, the host's
events `procEv :: advRest ..`), whatever the row's state: the host reads the
extended log (`hreads`), and the processed row `c'` keeps the generation, the
ends, the clock, the deferred bit and the negative advice, is neither CLOSED
nor LISTEN, and changes its reports only by the urgent report. Then `c'`
meets `ProcOut` given its `ProcRowOk`. -/
theorem procOut_of_adv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hxt : x.t = c.now.val) (hsyn : x.seg.header.flags.syn = false)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs (slotRecordId at_ c)
        (init ++ [procInc inc (Entry.received x m :: (burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs))])))
    (gen : c'.generation = c.generation) (ends : c'.ends = c.ends)
    (not_closed : c'.state ≠ .Closed) (not_listen : c'.state ≠ .Listen)
    (clk : c'.now = c.now)
    (defbit : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (adv : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed)
    (hnone : optUrg = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c)
    (hsome : ∀ n, optUrg = some n → UrgentSet c c' n)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.send.una.val < c'.send.una.val → c.karn.seq.val ≤ c'.send.una.val →
      (∃ r, optRtt = some r) ∨
        ∃ e ∈ rs, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y))
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) :
    let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    let rest : List (CallsEv Msg) :=
      advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' optUrg := by
  intro es rest inc' l' hok est
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  let rr := optEntry optRtt (Entry.rtt x.t) ++ tailEs x.t optCong emitCwndRed rs
  have hrsx : ∀ e ∈ rr, Reaction e ∧ e.time = x.t :=
    reactions_at x.t optRtt optCong emitCwndRed rs (by rw [hxt]; exact hrs)
  have proto : inc'.proto = inc.proto ++ Event.received x :: proj rr := by
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto, proj_adv]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  have hurRest : ∀ e ∈ (match optUrg with
      | none => []
      | some n => [CallsEv.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)),
      ∃ n, optUrg = some n ∧ e = .queueReport (slotRecordId at_ c) x.t (.urgent n) := by
    intro e he
    cases hopt : optUrg with
    | none => rw [hopt] at he; cases he
    | some n =>
      rw [hopt] at he
      rw [List.mem_singleton] at he
      exact ⟨n, rfl, he⟩
  have hmapRest : ∀ e, (e ∈ (optEntry optRtt (Entry.rtt x.t)).map (reactCall (slotRecordId at_ c)) ∨
      e ∈ (tailEs x.t optCong emitCwndRed rs).map (reactCall (slotRecordId at_ c))) →
      ∃ en, Reaction en ∧ en.time = x.t ∧ e = reactCall (slotRecordId at_ c) en := by
    intro e he
    rcases he with he | he
    · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
      have h := hrsx en (List.mem_append_left _ hen)
      exact ⟨en, h.1, h.2, rfl⟩
    · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
      have h := hrsx en (List.mem_append_right _ hen)
      exact ⟨en, h.1, h.2, rfl⟩
  have hrestMem : ∀ e ∈ rest,
      (∃ en, Reaction en ∧ en.time = x.t ∧ e = reactCall (slotRecordId at_ c) en) ∨
      (∃ n, optUrg = some n ∧ e = .queueReport (slotRecordId at_ c) x.t (.urgent n)) := by
    intro e he
    simp only [rest, advRest, List.mem_append] at he
    rcases he with (he | he) | he
    · exact Or.inl (hmapRest e (Or.inl he))
    · exact Or.inr (hurRest e he)
    · exact Or.inl (hmapRest e (Or.inr he))
  have hacks := go_slice_acks_react (x := x) (m := m) (optUrg := optUrg) (rs := rr) rest hrsx
    hrel hR hRows hcs_nm hmatch0 (hxt.trans hnow) hfresh
  have hp2 : (procInc inc (Entry.received x m ::
      (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rr))).proto = inc'.proto := by
    rw [proto, TcpLayerTopDataGeneralGoTextRecv.procInc_proto, TcpProtoSpec.SendStream.proj_append,
      TcpProtoSpec.SendStream.proj_append, urgent_proj]
    simp
  refine
    { time := hxt.trans hnow
      rest_internal := ?_
      rest_reports := ?_
      rest_urgent := ?_
      reads := hreads
      carried := rfl
      syns := ?_
      acks := ?_
      gen := gen
      ends := ends
      not_closed := not_closed
      not_listen := not_listen
      now_le := by rw [clk]; exact Nat.le_of_eq hnow
      deferred := defbit
      reports_none := hnone
      reports_some := hsome
      advice := adv
      ok := hok
      agreed := fun _ => rfl
      burst := TcpLayerTopDataGeneralGo.burst_of_procInc inc x m
        (burstEs_reactEntry x.t optRtt optUrg optCong emitCwndRed fun e he => (hrs e he).1)
      rto_est := est
      karn_settle := fun off cleared act adv cov => TcpLayerTopDataGeneralGo.karn_settle_of_procInc (by
        rcases hsettle off cleared act adv cov with ⟨r, hr⟩ | ⟨e, he, hsettled⟩
        · refine ⟨.rtt x.t r, ?_, Or.inl ⟨_, _, rfl⟩⟩
          show Entry.rtt x.t r ∈ burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
          rw [hr]
          simp [burstEs, optEntry]
        · exact ⟨e, List.mem_append_right _ he, hsettled⟩)
      loss_una := TcpLayerTopDataGeneralGo.loss_una_of_procInc (fun t y h => by
        rcases List.mem_append.mp h with h | h
        · exfalso
          cases optRtt <;> cases optUrg <;> cases optCong <;> cases emitCwndRed <;>
            simp [burstEs, optEntry, optCwnd] at h
        · exact hloss t y h) }
  · intro e he
    rcases hrestMem e he with ⟨en, hen, ht, rfl⟩ | ⟨n, -, rfl⟩
    · exact reactCall_internal hen ht
    · exact Or.inr (Or.inl ⟨.urgent n, rfl⟩)
  · intro e he r hr
    rcases hrestMem e he with ⟨en, -, -, rfl⟩ | ⟨n, hn, rfl⟩
    · exact absurd hr reactCall_not_report
    · cases hr
      exact ⟨n, hn, rfl⟩
  · intro n hn
    have hmapf : ∀ L : List (Entry Msg), (L.map (reactCall (slotRecordId at_ c))).filter
        (fun e => match e with | .queueReport .. => true | _ => false) = [] := by
      intro L
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨en, -, rfl⟩ := List.mem_map.mp he
      simp [reactCall]
    simp only [rest, advRest, List.filter_append, hmapf, List.nil_append, List.append_nil]
    cases hopt : optUrg with
    | none => rw [hopt] at hn; cases hn
    | some k =>
      rw [hopt] at hn
      obtain rfl := Option.some.inj hn
      simp [reactCall, List.filter_map, Function.comp_def]
  · rw [proto]
    exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩
        · obtain ⟨⟨t', rfl⟩, -⟩ := proj_reactions hrsx e he
          exact ⟨rfl, fun r hr => by cases hr⟩)
      (hRows.all_syns_ws _ hmatch0.in_names inc hmem)
  · intro hrec
    have h := hacks hrec
    rw [hp2] at h
    exact h

#print axioms procOut_of_adv

/-- `goStep_slice_react` for an ACK that may advance SND.UNA: the run's row
`c'` with the record's new last log
`procInc inc (.received x m :: (burstEs .. ++ rs))` and the host events
`procEv :: advRest ..` meets every clause of `ProcOut` given the row's
`ProcRowOk`. `hreact`, `hrs` and `hstep` as in `goStep_adv_react_reads`. -/
theorem goStep_adv_react {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the receive's own reactions and their RFC justifications
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m optRtt optUrg optCong
        emitCwndRed)
    -- further reactions after them
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs)
    -- the row's `ShiftOff` (`RowReads.shift_off`): settles a crossed handshake at SND.UNA = ISS
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.send.una.val < c'.send.una.val → c.karn.seq.val ≤ c'.send.una.val →
      ∃ r, optRtt = some r)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs;
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs;
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  obtain ⟨c5, c6, h6, hk, hearly, hkept, hread⟩ := goStep_adv_react_reads
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hgeometry history hfin hverd hurgp hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch optRtt optCong emitCwndRed hreact rs hrs hstep hoff
  refine ⟨c5, c6, h6, hk, hearly, hkept, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hreads, hnp, hnone, hsome, _, _, _, hpost, hfinal⟩ := hread
  have hst6 : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [hpost.1]; exact hk.2.2.2.1
  have gen : c'.generation = c.generation := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.1
  have ends : c'.ends = c.ends := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.1
  have state : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c'.state := hst6.trans_eq (by rw [hfinal])
  have clk : c'.now = c.now := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.1
  have adv : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
    rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.2.2.2.1
  have defbit : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have postmask := hpost.2.1
    rw [hfinal]
    exact postmask.trans hk.2.2.2.2.2.2.2.2.2.1
  refine ⟨hrecvx, hnp, fun hok est => ?_⟩
  exact procOut_of_adv (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
    hreads gen ends (by rcases state.takesText hest.takesText with e | e | e <;> rw [e] <;> intro h <;> cases h)
    (by rcases state.takesText hest.takesText with e | e | e <;> rw [e] <;> intro h <;> cases h) clk defbit
    adv (fun hn => (hnone hn).2) hsome (hsettle := fun off cl act adv cov => Or.inl (hsettle off cl act adv cov))
    (hloss := hloss) hok est

#print axioms goStep_adv_react

end SliceOut

/-! ## The advancing ACK's step with its processed row -/

section SliceStep

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopFrame (Fld)

/-- The receive's reaction entries are reaction entries of the processed row
(`TcpLayerTopDataGeneralGoAckObs.ReactEntry`). -/
theorem adv_reactEntry (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = t) :
    ∀ e ∈ burstEs t optRtt optUrg optCong emitCwndRed ++ rs,
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  rw [burstEs_append] at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · exact reaction_ackObs (reactions_at t optRtt optCong emitCwndRed rs hrs e
        (List.mem_append_left _ he)).1
    · cases optUrg with
      | none => simp [optEntry] at he
      | some n =>
        simp only [optEntry, List.mem_singleton] at he
        subst e
        exact Or.inr (Or.inl ⟨t, n, rfl⟩)
  · exact reaction_ackObs (reactions_at t optRtt optCong emitCwndRed rs hrs e
      (List.mem_append_right _ he)).1

/-- After the run's own RTT sample, no reaction entry is a sample: the urgent
report, the congestion step, the window cut, and the further reactions `rs`
when none of them is. -/
theorem tail_noRtt (t : Nat) (optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, e.isRtt = false) :
    ∀ e ∈ optEntry optUrg (fun n => Entry.report (Message := Msg) t (.urgent n)) ++
      tailEs t optCong emitCwndRed rs, e.isRtt = false := by
  intro e he
  simp only [tailEs, List.mem_append] at he
  rcases he with hu | (hc | hw) | hr
  · cases optUrg with
    | none => simp [optEntry] at hu
    | some n => simp only [optEntry, List.mem_singleton] at hu; rw [hu]; rfl
  · cases optCong with
    | none => simp [optEntry] at hc
    | some c => simp only [optEntry, List.mem_singleton] at hc; rw [hc]; rfl
  · cases emitCwndRed with
    | false => simp [TcpLayerTopDataProcBurst.optCwnd] at hw
    | true => simp [TcpLayerTopDataProcBurst.optCwnd] at hw; rw [hw]; rfl
  · exact hrs e hr

#print axioms tail_noRtt

/-- The advancing ACK's slice step with its processed row: `goStep_adv_react`
(the host reads the receive and its reactions, and `ProcOut` holds given the
row's `ProcRowOk`) and `TcpLayerTopDataGeneralGoAdvRow.goStep_adv_procRowOk`
(the row's `ProcRowOk`), joined. The record's own log step gives
`no_pending_obl` and `pending_report_pullable` (no endpoint obligation is
pending after the receive and its reactions). The receive's RTT sample is
the run's own (`w_rtt_native`), so the sample `sample_karn` takes for a
covered Karn marker is the first reaction entry (`karn_sync`), and
`rto_sync`, `retrans_timer_ge_lastSend` and the estimator containment of the
processed row follow (`TcpLayerTopDataGeneralGoAdvRtt`). -/
theorem goStep_adv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    -- the ACK `arrive_ack_with` selects advances SND.UNA
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the receive's own reactions and their RFC justifications
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m optRtt optUrg optCong
        emitCwndRed)
    -- further reactions after them
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs)
    -- the RFC 3168 hold timer a full ACK without ECN-Echo keeps (`AdvanceUnaTimers`)
    (w_rto_hold : ack = c.send.max → c.ecn.timer_hold = true →
      c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val)
    -- the run clears an active Karn marker with timestamps off only when this ACK covers it
    (w_karn_covered : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    -- the receive's RTT sample is the run's own (`ackRttSample`: the echoed timestamp, or
    -- Karn's timed segment), none when the run takes none, and no further reaction is a sample
    (w_rtt_native : ∀ tv : U32, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (hrs_rtt : ∀ e ∈ rs, e.isRtt = false)
    -- the native estimate contains the RFC 6298 estimate after the old log
    (w_rtt_contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    -- the host clock after the call
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- the row's `ShiftOff` (`RowReads.shift_off`)
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs;
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs;
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      ((∀ f : Fld, f ≠ .snd_sync → f ≠ .written_eq → f ≠ .send_buf_bytes →
        f ≠ .karn_sync → f ≠ .in_names → f ≠ .pair_eq → f ≠ .early_above_next →
        f ≠ .receive_mss_ok → f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
        f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
        f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
        f ≠ .tw_una_max → f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack →
        f ≠ .syn_probe_unanswered →
        f ≠ .sent_le_now → f ≠ .fin_sent_iff → f ≠ .no_abort_call → f ≠ .fin_called_iff →
        f ≠ .settings_sync → f ≠ .path_room → f ≠ .our_syns_ws → f ≠ .rx_ack_window_sync →
        f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_owed_rst →
        f ≠ .listening_eq → f ≠ .phase_eq →
        f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync →
        f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor → f ≠ .state_sync →
        f ≠ .live_sync → f ≠ .agreed_sync → f ≠ .ts_sync → f ≠ .ack_timer_unacked →
        f ≠ .no_pending_obl → f ≠ .ack_allowance_sync → f ≠ .sent_before →
        f ≠ .rto_sync → f ≠ .retrans_timer_ge_lastSend → f ≠ .retrans_sync → f ≠ .urgent_sync →
        f ≠ .last_send_rto → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
        f ≠ .early_last_newest →
        f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc') →
        (TcpLayerTopDataGeneralGoTakesText.IssAdv c sg →
          TcpLayerTopDataGeneralGoAdvRow.IssAdvRow (bufLaw laws) (runsLaw laws) l'
            (slotRecordId at_ c') c c' inc inc' x) →
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now)
          at_ c c' init inc x m rest inc' optUrg ∧
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hstamps : c'.agreed.stamps = c.agreed.stamps := by
    obtain ⟨-, -, t_agr, -⟩ := TcpLayerTopDataGeneralGoHost.go_slice_tail_owes_general
      (config := config) (key := key) hRows hslot hmatch0 env hrecv hseg
      hdisc hce hrst hsyn hack hgo hrun hest.takesText
      hest.kept hrfin hgeometry history
      hfin hverd hce_back hbytes hdata samp hsamp
    rw [t_agr]
  have htime0 : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hsettle := adv_settle hmatch0 hest.hasFourTuple hstamps htime0 w_karn_covered
    w_rtt_native
  obtain ⟨c5, c6, h6, hk, hearly, hkept, hread⟩ := goStep_adv_react (s' := s') hrel hR hRows hslot
    hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd
    hurgp hce_back hbytes hdata hnet m hlocal hret samp hsamp hports hfits hdispatch hfresh
    optRtt optCong emitCwndRed hreact rs hrs hstep hoff (fun off cl act _ _ => hsettle off cl act)
    hloss
  refine ⟨c5, c6, h6, hk, hearly, hkept, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hnp, himp⟩ := hread
  refine ⟨hrecvx, fun hfields hissRow => ?_⟩
  have hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) samp := by
    show _ = openRx c c.now.val bts arv .process (ce && ecnOn c) _ samp
    rw [hearly, hkept]
  have hxt : x.t = c.now.val := rfl
  have hrsx : ∀ e ∈ rs, Reaction e ∧ e.time = x.t := hrs
  -- The old log's entries are no later than the row's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hes_split : es = optEntry optRtt (Entry.rtt c.now.val) ++
      (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
        tailEs x.t optCong emitCwndRed rs) := by
    show burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs = _
    rw [burstEs_append, List.append_assoc]
    rfl
  refine (TcpLayerTopDataGeneralGoAdvRow.goStep_adv_procRowOk (s' := s') (x := x) (inc' := inc')
    (l' := l') (es := es) (rest := rest)
    hR hRows hNB hDue (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
    hslot hcs_nm hmatch0 env hrecv hdec hsg hbts hrep hdisc hce hrst hsyn hack
    hgo hrun hest hrfin hgeometry history hfin hverd hlift hadv hce_back samp hsamp m hx
    (adv_reactEntry x.t optRtt optUrg optCong emitCwndRed rs hrsx) rfl rfl
    (toHostLog_advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs)
    w_rto_hold w_karn_covered optRtt _ hes_split
    (tail_noRtt x.t optUrg optCong emitCwndRed rs hrs_rtt) w_rtt_native htime w_rtt_contained
    ?_ (fun hn => absurd hnp hn) hclk hnow' hissRow).elim
    fun hrow hcont => ⟨himp hrow (fun _ => hcont), hcont⟩
  · intro f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h16s h16a h16t h16e h17 h18 h19 h20 h21 h22 h23
      h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h39s repairField h40 h41 h42 h43 h44 h45 h46
      h47 h48 h49 h50 h51 h52 h53 h54 h55 h56
    by_cases hnpo : f = .no_pending_obl
    · subst hnpo
      exact hnp
    · exact hfields f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h16s h16a h16t h16e h17 h18 h19 h20 h21
        h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h39s repairField h40 h41 h42 h43
        h44 h45 h46 hnpo h47 h48 h49 h50 h51 h52 h53 h54 h55 h56

#print axioms goStep_adv

/-- The native quiet take writes the pending FIN back to the selected slot.
The processed receive then extends the host relation and the timed log. -/
theorem take_general_go_pending_fin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {below : Bl} {at_ : Usize} {c final : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc logged : Inc Msg} {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (relation : TcpTopRel mem laws config key s l h)
    (hostReads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l) (notBefore : NotBeforeInv mem laws s cs l)
    (due : DueInv mem laws s cs l) (slot : SlotSome mem s at_ c)
    (record : cs (slotRecordId at_ c) = init ++ [inc])
    (rowMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (established : c.state = .Established)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (synGate : syn_ignored sg.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (effectiveClock : c.now.val = max (callTime now) s.clock.val)
    (quiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (far : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    (rowRun : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce c.now = ok (.None, final))
    (pending : TcpLayerArrive.KeptFin final)
    (read : tcpReading.below (downs h) (.record below) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m))) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := procEv (slotRecordId at_ c) inc.pair x m :: rest
    ∃ s', Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s') ∧
      SlotSome mem s' at_ final ∧ TcpLayerArrive.KeptFin final ∧ s.clock.val ≤ s'.clock.val ∧
      (ProcOut mem laws config key s' cs l t at_ c final init inc x m rest logged none →
        TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below below]) ∧
        r.At t es ∧ OnTime r l es t t) := by
  intro r t es
  obtain ⟨rows', take, count, selected, other⟩ :=
    TcpLayerTopDataGeneralGoHost.take_general_write_open_row mem laws s net bytes sy ce now
      decode segment synGate find slot established effectiveClock quiet far rowRun
  let s' : Tcp M Bf Rn Rw Ow := { s with
    clock := c.now, rows := rows',
    reports_owed := s.reports_owed || c.reports.pending || final.reports.pending,
    advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
  have selectedSlot : SlotSome mem s' at_ final := by
    obtain ⟨n, beforeCount, index, _⟩ := slot
    exact ⟨n, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows' = ok n
                 rw [count]; exact beforeCount, index, selected⟩
  have advice : s'.advice_owed = s.advice_owed := by
    change (s.advice_owed || c.retrans.negative_advice_owed) = s.advice_owed
    cases queued : s.advice_owed
    · rw [relation.host_queue.advice_owed_sound queued at_ c slot]; rfl
    · rfl
  refine ⟨s', take, selectedSlot, pending, ?_, ?_⟩
  · change s.clock.val ≤ c.now.val
    rw [effectiveClock]
    exact Nat.le_max_right _ _
  · intro processed
    exact arrive_process_step_rel_of_out (s' := s')
      (hss := Or.inl (by rw [established]; intro h0; cases h0)) relation hostReads rows notBefore due slot
      (by rw [established]; trivial) record rowMatch read processed effectiveClock
      rfl rfl rfl rfl rfl rfl advice rfl rfl count other selected

#print axioms take_general_go_pending_fin

end SliceStep

end TcpLayerTopDataGeneralGoAdvReact
